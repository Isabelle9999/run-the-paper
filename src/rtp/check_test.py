import hashlib
import http.client
import importlib.metadata
import io
import json
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import tarfile
import time
import tomllib
import urllib.request
import zipfile
from fractions import Fraction
from pathlib import Path
from typing import Any, cast

import pytest

from rtp import check, cli, hash
from rtp.capture import graph
from rtp.contract import Vectors, Verdict
from rtp.gates import provenance, store
from rtp.run import record


def test_run_returns_code_and_output() -> None:
    code, out = check.run([sys.executable, "-c", "print('hi')"])
    assert code == 0
    assert "hi" in out


def test_run_gives_children_utf8_and_survives_bad_bytes(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("PYTHONUTF8", raising=False)
    assert check.run([sys.executable, "-c", "import sys; print(sys.flags.utf8_mode)"])[1] == "1\n"
    code, out = check.run([sys.executable, "-c", "import sys; sys.stdout.buffer.write(b'\\xff')"])
    assert code == 0
    assert out == "\ufffd"


def test_run_reports_a_missing_program() -> None:
    assert check.run(["rtp-no-such-program"]) == (127, "")


def gates(calls: list[str], failing: str = "") -> list[tuple[str, object]]:
    def gate(name: str) -> object:
        def g() -> bool:
            calls.append(name)
            return name != failing

        return g

    return [(name, gate(name)) for name in ("a", "b", "c")]


def test_main_stops_at_first_failing_gate(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    calls: list[str] = []
    monkeypatch.setattr(check, "GATES", gates(calls, failing="b"))
    assert check.main([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert calls == ["a", "b"]
    assert out[-3:] == ["PASS a", "FAIL b", "VERDICT FAIL"]


def test_main_passes_when_every_gate_passes(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "GATES", [("a", lambda: True)])
    assert check.main([]) == 0
    assert capsys.readouterr().out.splitlines()[-1] == "VERDICT PASS"


def test_main_survives_a_console_that_cannot_encode_the_output(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    console = io.TextIOWrapper(io.BytesIO(), encoding="ascii")
    monkeypatch.setattr(sys, "stdout", console)
    monkeypatch.setattr(check, "GATES", [("a", lambda: print("\U0001f308 done") is None)])
    assert check.main([]) == 0
    console.flush()
    assert console.buffer.getvalue().decode("ascii").startswith("? done")
    plain = io.StringIO()
    monkeypatch.setattr(sys, "stdout", plain)
    assert check.main([]) == 0
    assert plain.getvalue().startswith("\U0001f308 done")


def test_main_runs_the_named_gates_or_skips_them(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    calls: list[str] = []
    monkeypatch.setattr(check, "GATES", gates(calls))
    assert check.main(["c", "a"]) == 0
    assert calls == ["a", "c"]
    calls.clear()
    assert check.main(["--skip", "b"]) == 0
    assert calls == ["a", "c"]
    calls.clear()
    assert check.main(["nope"]) == check.USAGE_EXIT
    assert calls == []
    assert "usage: uv run check [--skip] [a|b|c]" in capsys.readouterr().out


ROW = re.compile(r"^ +- \{(.+)\}$", re.MULTILINE)  # one matrix row, not a commented one
LEAN_GATES = {"lean-build", "lean-check", "lean-axioms", "lean-usage", "lean-lint", "export"}


def matrix() -> list[dict[str, str]]:
    text = (check.ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    rows: list[dict[str, str]] = []
    for body in ROW.findall(text):
        row: dict[str, str] = {}
        for field in body.split(","):
            k, _, v = field.partition(":")
            row[k.strip()] = v.strip()
        rows.append(row)
    return rows


def test_the_ci_matrix_runs_every_gate_that_is_not_opt_in() -> None:
    want = {name for name, _ in check.GATES} - check.OPT_IN
    ran: dict[str, set[str]] = {}
    for row in matrix():
        names = row["gates"].split()
        got = want - set(names[1:]) if names[:1] == ["--skip"] else set(names)
        ran.setdefault(row["os"], set()).update(got)
    linux, windows = ran.get("ubuntu-latest", set()), ran.get("windows-latest", set())
    shards = {f"mutation-{k}" for k in range(1, check.MUTATION_SHARDS + 1)}
    if shards <= linux:  # every shard together is the mutation gate
        linux = linux - shards | {"mutation"}
    assert linux == want, f"linux: missing {sorted(want - linux)}, extra {sorted(linux - want)}"
    assert windows == want - LEAN_GATES - {"mutation"}, f"windows runs {sorted(windows)}"


def test_only_the_workflows_check_is_given_the_token() -> None:
    token = [row["name"] for row in matrix() if row.get("token") == "true"]
    assert token == ["workflows"], f"GH_TOKEN goes to {token}"


def test_command_gates_follow_the_exit_code(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)  # no trace of this machine's build
    simple = [
        check.lock,
        check.lint,
        check.types,
        check.tests,
        check.spelling,
        check.lean_axioms,
        check.lean_lint,
    ]
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, ""))
    assert all(gate() for gate in simple)
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, ""))
    assert not any(gate() for gate in simple)


def test_bench_runs_rtp_bench_with_torch(monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[list[str]] = []

    def run(cmd: list[str], code: int) -> tuple[int, str]:
        seen.append(cmd)
        return code, ""

    for code in (0, 1):
        monkeypatch.setattr(check, "run", lambda cmd, _cwd=None, c=code: run(cmd, c))
        assert check.bench() is (code == 0)
    uv = ["uv", "run", "--locked", "--group", "capture", "rtp", "bench"]
    assert seen == [uv, uv]
    order = [n for n, _ in check.GATES if not n.startswith("mutation-")]  # groups run when named
    assert order[-4:] == ["gates", "bench", "nanoda", "mutation"]
    assert "bench" not in check.OPT_IN


def test_tests_measure_branch_coverage(monkeypatch: pytest.MonkeyPatch) -> None:
    commands: list[list[str]] = []

    def record(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        commands.append(cmd)
        return 0, ""

    monkeypatch.setattr(check, "run", record)
    assert check.tests() is True
    assert {"--cov", "--cov-branch"} <= set(commands[0])


def release(member: str, zipped: bool) -> bytes:
    """A release archive holding one binary."""
    buf = io.BytesIO()
    if zipped:
        with zipfile.ZipFile(buf, "w") as z:
            z.writestr(member, "binary")
    else:
        with tarfile.open(fileobj=buf, mode="w:gz") as t:
            info = tarfile.TarInfo(member)
            info.size = len(b"binary")
            t.addfile(info, io.BytesIO(b"binary"))
    return buf.getvalue()


def test_tool_fetches_a_pinned_archive_once_and_refuses_any_other(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    for name in ("gitleaks", "actionlint"):
        assert {(name, "linux", "x86_64"), (name, "win32", "AMD64")} <= set(check.TOOLS)
    monkeypatch.setattr(check, "ROOT", tmp_path)
    files = {
        "z.zip": release("z.exe", zipped=True),
        "t.tgz": release("t", zipped=False),
        "f.zip": release("f", zipped=True),
    }
    fetched: list[tuple[str, int]] = []

    def urlopen(url: str, timeout: int) -> io.BytesIO:
        fetched.append((url, timeout))
        if url.endswith("down.zip"):
            raise OSError("offline")
        if url.endswith("cut.zip"):
            raise http.client.IncompleteRead(b"")
        return io.BytesIO(files[url.rsplit("/", 1)[1]])

    monkeypatch.setattr(urllib.request, "urlopen", urlopen)
    pin = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    tools = {
        "z": ("https://x/z.zip", pin["z.zip"], "z.exe"),
        "t": ("https://x/t.tgz", pin["t.tgz"], "t"),
        "forged": ("https://x/t.tgz", pin["z.zip"], "t"),
        "down": ("https://x/down.zip", pin["z.zip"], "d"),
        "cut": ("https://x/cut.zip", pin["z.zip"], "c"),
        "fresh": ("https://x/f.zip", pin["z.zip"], "f"),
    }
    here = (sys.platform, platform.machine())
    monkeypatch.setattr(check, "TOOLS", {(k, *here): v for k, v in tools.items()})
    for name, member in [("z", "z.exe"), ("t", "t")]:
        exe = check.tool(name)
        assert exe == tmp_path / ".tools" / name / member
        assert exe.read_bytes() == b"binary"
    assert fetched == [("https://x/z.zip", 60), ("https://x/t.tgz", 60)]
    exe = tmp_path / ".tools" / "z" / "z.exe"
    os.utime(exe, (0, 0))
    assert check.tool("z") == exe
    assert len(fetched) == 2
    assert exe.stat().st_mtime == 0
    exe.write_bytes(b"swapped")
    assert check.tool("z") == exe
    assert exe.read_bytes() == b"binary"
    assert os.access(exe, os.X_OK)
    exe.write_bytes(b"swapped")

    def busy(_self: Path, _target: Path) -> Path:
        raise OSError("busy")

    with monkeypatch.context() as m:
        m.setattr(Path, "replace", busy)
        assert check.tool("z") is None
    assert exe.read_bytes() == b"swapped"
    assert check.tool("forged") is None
    assert check.tool("down") is None
    assert check.tool("cut") is None
    assert check.tool("fresh") is None
    assert not (tmp_path / ".tools" / "f.zip").exists()
    (tmp_path / ".tools" / "z.zip").write_bytes(b"tampered")
    assert check.tool("z") is None
    assert check.tool("missing") is None
    out = capsys.readouterr().out
    assert "forged: t.tgz does not match its pinned sha-256" in out
    assert "down: cannot fetch https://x/down.zip: offline" in out
    assert "cut: cannot fetch https://x/cut.zip" in out
    assert "z: cannot write" in out
    assert "fresh: f.zip does not match its pinned sha-256" in out
    assert "z: z.zip does not match its pinned sha-256" in out
    assert f"missing: no pinned build for {sys.platform} {platform.machine()}" in out


def test_audit_and_workflows_run_their_tools(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    commands: list[list[str]] = []
    codes: list[int] = []

    def record(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        commands.append(cmd)
        if cmd[1] == "export":
            Path(cmd[-1]).write_text("pydantic==2.14.1\n", encoding="utf-8")
        return (codes.pop(0) if codes else 0), ""

    monkeypatch.setattr(check, "run", record)
    monkeypatch.setattr(check, "tool", Path)
    monkeypatch.setattr(shutil, "which", lambda _name: "sc")
    monkeypatch.delenv("GH_TOKEN", raising=False)
    assert check.audit() is True
    assert check.workflows() is True
    export, pip_audit = commands[0], commands[1]
    assert export[:6] == ["uv", "export", "-q", "--locked", "--all-groups", "--no-emit-project"]
    assert pip_audit == ["uv", "run", "pip-audit", "--strict", "--disable-pip", "-r", export[-1]]
    assert commands[2:] == [
        ["actionlint", "-shellcheck=sc"],
        ["uv", "run", "zizmor", "--offline", ".github"],
    ]
    assert "offline audits only" in capsys.readouterr().out
    commands.clear()
    monkeypatch.setenv("GH_TOKEN", "")  # as ci sets it without the token
    assert check.workflows() is True
    assert commands[-1] == ["uv", "run", "zizmor", "--offline", ".github"]
    assert "GH_TOKEN" not in os.environ
    commands.clear()
    monkeypatch.setenv("GH_TOKEN", "t")
    assert check.workflows() is True
    assert commands[-1] == ["uv", "run", "zizmor", ".github"]
    commands.clear()
    codes[:] = [1]
    assert check.workflows() is False
    assert commands == [["actionlint", "-shellcheck=sc"]]
    monkeypatch.setattr(shutil, "which", lambda _name: None)
    commands.clear()
    assert check.workflows() is False
    assert commands == []
    assert "shellcheck not found" in capsys.readouterr().out
    monkeypatch.setattr(shutil, "which", lambda _name: "sc")
    monkeypatch.setattr(check, "tool", lambda _name: None)
    assert check.workflows() is False
    assert commands == []


def test_audit_reads_a_local_build_as_its_public_version(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    exported = (
        'torch==2.14.1+cpu ; sys_platform == "linux" \\\n'
        "    --hash=sha256:00\n"
        "torchvision==0.29.1+cpu.cxx11 \\\n"
        "    --hash=sha256:01\n"
        "pydantic==2.14.1 \\\n"
        "    --hash=sha256:11\n"
        "    # via rtp+extra\n"
    )
    audited: list[str] = []
    codes: list[int] = []

    def fake(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        if cmd[1] == "export":
            Path(cmd[-1]).write_text(exported, encoding="utf-8")
        else:
            audited.append(Path(cmd[-1]).read_text(encoding="utf-8"))
        return (codes.pop(0) if codes else 0), ""

    monkeypatch.setattr(check, "run", fake)
    assert check.audit() is True
    assert audited == [
        exported.replace("2.14.1+cpu", "2.14.1").replace("0.29.1+cpu.cxx11", "0.29.1")
    ]
    out = capsys.readouterr().out
    assert "torch==2.14.1: a local build, audited as this public version" in out
    assert "torchvision==0.29.1: a local build" in out
    assert "pydantic" not in out
    codes[:] = [0, 1]
    assert check.audit() is False
    audited.clear()
    codes[:] = [1]
    assert check.audit() is False
    assert audited == []


def test_secrets_scans_the_history_then_the_files_git_would_commit(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    monkeypatch.setattr(check, "ROOT", repo)
    start(repo)
    (repo / ".gitattributes").unlink()
    (repo / ".gitignore").write_bytes(b"private/\n")
    for rel in ("private/key.txt", "docs/new.md"):
        (repo / rel).parent.mkdir()
        (repo / rel).write_bytes(b"text\n")
    commands: list[list[str]] = []
    scanned: list[set[str]] = []
    codes: list[int] = []

    def record(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        commands.append(cmd)
        if cmd[1] == "dir":
            top = Path(cmd[-1])
            scanned.append({f.relative_to(top).as_posix() for f in top.rglob("*") if f.is_file()})
        return (codes.pop(0) if codes else 0), ""

    monkeypatch.setattr(check, "run", record)
    monkeypatch.setattr(check, "tool", Path)
    flags = ["--no-banner", "--no-color", "--redact"]
    assert check.secrets() is True
    assert commands[0] == ["gitleaks", "git", *flags, "."]
    assert commands[1][:5] == ["gitleaks", "dir", *flags]
    assert scanned == [{".gitignore", "docs/new.md", "pyproject.toml"}]
    for failing, calls in [([1], 1), ([0, 1], 2)]:
        commands.clear()
        codes[:] = failing
        assert check.secrets() is False
        assert len(commands) == calls
    commands.clear()
    monkeypatch.setattr(check, "ROOT", tmp_path)
    assert check.secrets() is False
    assert len(commands) == 1
    monkeypatch.setattr(check, "tool", lambda _name: None)
    assert check.secrets() is False


def test_schema_current_detects_a_stale_file(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    assert check.schema_current() is False
    cli.schema(tmp_path / "schema")
    assert check.schema_current() is True
    (tmp_path / "schema" / "spec.schema.json").write_text("{}", encoding="utf-8")
    assert check.schema_current() is False


def git(root: Path, *args: str) -> None:
    who = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
    subprocess.run(["git", *who, *args], cwd=root, check=True)


PYPROJECT = '[project]\ndependencies = ["{dep}"]\n\n[dependency-groups]\ndev = ["ruff==1.0"]\n'


def start(root: Path, branch: str = "main", dep: str = "x==1") -> None:
    """A repository the policy accepts: lf attribute, pinned dependencies, one commit."""
    git(root, "init", "-q", "-b", branch)
    (root / ".gitattributes").write_bytes(b"* text=auto eol=lf\n")
    (root / "pyproject.toml").write_bytes(PYPROJECT.format(dep=dep).encode())
    git(root, "add", "-A")
    git(root, "commit", "-q", "-m", "scaffold: start")


def test_policy_names_each_problem(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.delenv("GITHUB_BASE_REF", raising=False)
    start(tmp_path)
    assert check.policy() is True
    git(tmp_path, "switch", "-q", "-c", "work")
    git(tmp_path, "commit", "-q", "--allow-empty", "-m", "Bad subject")
    git(tmp_path, "commit", "-q", "--allow-empty", "-m", "docs: fine\n\nbut a body")
    git(tmp_path, "switch", "-q", "main")
    git(tmp_path, "commit", "-q", "--allow-empty", "-m", "docs: on main")
    git(tmp_path, "switch", "-q", "work")
    git(tmp_path, "merge", "-q", "--no-ff", "-m", "Merge without a subject", "main")
    files = {
        "a.md": "#Title\n```\n#guard_msgs in code\n```\n",
        "b.txt": "x \n",
        "c.txt": "no newline",
        "d.txt": "windows line ends are stored as lf\r\n",
        "e.txt": "<<<<<<< HEAD\n",
        "f.py": f"# {'ODOT'[::-1]} later\n",
        "private/g.txt": "secret\n",
        "n\u00e9.md": "#Quoted path\n",
    }
    for rel, text in files.items():
        (tmp_path / rel).parent.mkdir(exist_ok=True)
        (tmp_path / rel).write_bytes(text.encode())
    (tmp_path / "big.bin").write_bytes(b"\0" * 600_000)
    (tmp_path / "pyproject.toml").write_bytes(PYPROJECT.format(dep="x>=1").encode())
    (tmp_path / ".gitattributes").write_bytes(b"")
    git(tmp_path, "add", "-f", "private/g.txt")
    assert check.policy() is False
    out = capsys.readouterr().out
    for problem in [
        "a.md:1: headings are '## Title'",
        "b.txt:1: trailing whitespace",
        "c.txt: must end with exactly one newline",
        "e.txt:1: merge conflict marker",
        "f.py:1: open question left in the tree",
        "private/g.txt: nothing under private/ is committed",
        "big.bin: larger than 500 kB",
        "n\u00e9.md:1: headings are '## Title'",
        "x>=1 is not pinned with ==",
        ".gitattributes: needs '* text=auto eol=lf'",
        "'Bad subject' is not one line",
        "'docs: fine' is not one line",
    ]:
        assert problem in out
    assert "a.md:3" not in out
    assert "d.txt" not in out
    assert "Merge without" not in out


def test_pins_name_one_exact_version(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    for dep in ["x==1", "x[a,b]==1.0rc1", "x==2!1.0+cpu"]:
        (tmp_path / "pyproject.toml").write_text(PYPROJECT.format(dep=dep), encoding="utf-8")
        assert check.pins() == []
    for dep in ["x==1.*", "x>=1", "x==1,<2", "x==1; os_name=='nt'", "x===1", "x"]:
        (tmp_path / "pyproject.toml").write_text(PYPROJECT.format(dep=dep), encoding="utf-8")
        assert check.pins() == [f"pyproject.toml: {dep} is not pinned with =="]


def test_policy_spares_bots_deleted_files_and_branches_without_a_base(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.setenv("GITHUB_BASE_REF", "nope")
    start(tmp_path, branch="trunk")
    (tmp_path / "gone.txt").write_bytes(b"x\n")
    git(tmp_path, "add", "-A")
    git(tmp_path, "commit", "-q", "-m", "Not checked without a base")
    (tmp_path / "gone.txt").unlink()
    assert check.base() is None
    assert check.policy() is True
    assert "no base branch" in capsys.readouterr().out
    git(tmp_path, "branch", "main")
    git(tmp_path, "switch", "-q", "-c", "work")
    bot = ["-c", "user.name=dependabot[bot]", "commit", "-q", "--allow-empty"]
    git(tmp_path, *bot, "-m", "Bump x\n\nfrom 1 to 2")
    assert check.policy() is True
    git(tmp_path, "commit", "-q", "--allow-empty", "-m", "Bump y")
    assert check.policy() is False
    assert "'Bump y' is not one line" in capsys.readouterr().out


def test_base_prefers_the_pull_request_base_then_main(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    start(tmp_path)
    monkeypatch.setenv("GITHUB_BASE_REF", "main")
    assert check.base() == "main"
    git(tmp_path, "update-ref", "refs/remotes/origin/main", "HEAD")
    assert check.base() == "origin/main"


def test_policy_fails_outside_a_git_checkout(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "pyproject.toml").write_bytes(PYPROJECT.format(dep="x==1").encode())
    (tmp_path / "a.txt").write_bytes(b"<<<<<<< HEAD\n")
    assert check.policy() is False
    assert "git could not list the files" in capsys.readouterr().out


def test_git_reports_a_missing_program(monkeypatch: pytest.MonkeyPatch) -> None:
    def missing(*_args: object, **_kwargs: object) -> object:
        raise FileNotFoundError("git")

    monkeypatch.setattr(subprocess, "run", missing)
    assert check.git("status") == (127, "")


def test_licenses_need_an_allowed_spdx_expression(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    declared = {"good": "MIT OR Apache-2.0", "copyleft": "GPL-3.0-only", "silent": None}

    def metadata(name: str) -> dict[str, str | None]:
        if name not in declared:
            raise importlib.metadata.PackageNotFoundError(name)
        return {"License-Expression": declared[name]}

    monkeypatch.setattr(importlib.metadata, "metadata", metadata)
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "good==1\n# via x\nsilent==2\n"))
    assert check.licenses() is False
    assert "silent: license none declared" in capsys.readouterr().out
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "good==1\ncopyleft==3\n"))
    assert check.licenses() is False
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "Resolved 1\nabsent==4\n"))
    assert check.licenses() is False
    assert "absent: license unknown: not installed" in capsys.readouterr().out
    other = "good==1\nabsent==4 ; sys_platform == 'win32'\n"
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, other))
    assert check.licenses() is True
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, "good==1\n"))
    assert check.licenses() is False


def test_lean_imports_finds_a_module_the_root_never_reaches(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.setattr(check, "LEAN", tmp_path / "lean")
    lib = tmp_path / "lean" / "RunThePaper"
    lib.mkdir(parents=True)
    root = "/- header\n-/\nimport RunThePaper.A -- why\n/-\nimport RunThePaper.C\n-/\n"
    (tmp_path / "lean" / "RunThePaper.lean").write_text(root + "def x := 1\n", encoding="utf-8")
    a = "module\n/- one line -/\npublic import Lean\nimport RunThePaper.B\ndef y := 2\n"
    (lib / "A.lean").write_text(a + "import RunThePaper.C\n", encoding="utf-8")
    (lib / "B.lean").write_text("", encoding="utf-8")
    (lib / "C.lean").write_text("", encoding="utf-8")
    assert check.lean_imports() is False
    assert "lean/RunThePaper/C.lean: not imported" in capsys.readouterr().out
    (lib / "C.lean").unlink()
    assert check.lean_imports() is True


def test_header_imports_follows_lean_comments_across_lines() -> None:
    text = (
        "/- outer /- inner -/ import Hidden -/\n"
        "module -- a line comment, /- not a block\n"
        "public meta import all A import B/- c -/import C\n"
        "/- a -- b -/ import D\n"
        "def x := 1\n"
        "import E\n"
    )
    assert check.header_imports(text) == ["A", "B", "C", "D"]
    assert check.header_imports("prelude\nimport Init.Core -- last") == ["Init.Core"]
    assert check.header_imports("/- never closed\nimport A\n") == []


def test_lean_build_drops_outputs_of_removed_modules_and_executables(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    (tmp_path / "RunThePaper").mkdir()
    (tmp_path / "RunThePaper.lean").write_text("", encoding="utf-8")
    (tmp_path / "RunThePaper" / "Kept.lean").write_text("", encoding="utf-8")
    build = tmp_path / ".lake" / "build"
    kept = [
        "lib/lean/RunThePaper.olean",
        "lib/lean/RunThePaper/Kept.olean",
        "ir/RunThePaper/Kept.c.o.export.trace",
        "bin/rtp_export",
        "bin/rtp_export.trace",
        "lib/libx.a",
    ]
    gone = [
        "lib/lean/RunThePaper/Gone.olean",
        "lib/lean/RunThePaper/Gone.ilean.hash",
        "lib/lean/Gone.trace",
        "ir/RunThePaper/Gone.c",
        "ir/RunThePaper/Gone.c.o.export.trace",
        "bin/old",
        "bin/old.trace",
    ]
    for rel in kept + gone:
        (build / rel).parent.mkdir(parents=True, exist_ok=True)
        (build / rel).write_text("{}", encoding="utf-8")
    trace(build / "lib/lean/Gone.trace", ("warning", "Gone.lean:1:0: old"))
    trace(build / "bin/old.trace", ("info", "stderr:\nld: old"))
    monkeypatch.setattr(check, "run", lake((0, ""), []))
    assert check.lean_build() is True
    assert [rel for rel in kept + gone if (build / rel).exists()] == kept
    out = capsys.readouterr().out
    assert "removed .lake/build/bin/old.trace: its module or executable is gone" in out


def test_lean_build_stops_when_an_old_output_is_locked(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    built = tmp_path / ".lake" / "build" / "lib" / "lean"
    built.mkdir(parents=True)
    (built / "Gone.olean").write_bytes(b"stale")
    seen: list[list[str]] = []

    def locked(_self: Path, _missing_ok: bool = False) -> None:
        raise PermissionError("in use")

    monkeypatch.setattr(Path, "unlink", locked)
    monkeypatch.setattr(check, "run", lake((0, ""), seen))
    assert check.lean_build() is False
    assert "cannot remove old output .lake/build/lib/lean/Gone.olean" in capsys.readouterr().out
    assert seen == []


def test_lean_check_replays_every_root_after_the_build(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    seen: list[list[str]] = []
    monkeypatch.setattr(check, "run", lake((0, ""), seen))
    assert check.lean_check() is True
    assert seen[-1] == ["lake", "env", "leanchecker", *check.ROOTS]
    seen.clear()
    monkeypatch.setattr(check, "run", lake((1, ""), seen))
    assert check.lean_check() is False
    assert not any("leanchecker" in cmd for cmd in seen)


@pytest.mark.parametrize("was", [None, "8"])
def test_lean_check_replays_one_module_at_a_time(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, was: str | None
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    if was is None:
        monkeypatch.delenv("LEAN_NUM_THREADS", raising=False)
    else:
        monkeypatch.setenv("LEAN_NUM_THREADS", was)
    threads: list[str | None] = []

    def run(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        if "leanchecker" in cmd:
            threads.append(os.environ.get("LEAN_NUM_THREADS"))
        return 0, ""

    monkeypatch.setattr(check, "run", run)
    assert check.lean_check() is True
    assert threads == ["1"]
    assert os.environ.get("LEAN_NUM_THREADS") == was


def test_lean_build_rejects_warnings(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "x.lean:1:0: warning: unused\n"))
    assert check.lean_build() is False


def test_lean_build_fails_on_a_nonzero_exit(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, "error: build failed\n"))
    assert check.lean_build() is False


def test_lean_build_passes_a_clean_log(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    monkeypatch.setattr(
        check, "run", lambda _cmd, _cwd=None: (0, "Build completed successfully.\n")
    )
    assert check.lean_build() is True


def trace(path: Path, *log: tuple[str, str]) -> None:
    """A job's trace file, as lake writes it: the command at trace level, then what it logged."""
    path.parent.mkdir(parents=True, exist_ok=True)
    entries = [{"message": "cc -c x.c", "level": "trace"}]
    entries += [{"message": message, "level": level} for level, message in log]
    path.write_text(json.dumps({"log": entries}), encoding="utf-8")


def dependency(lean: Path, *log: tuple[str, str]) -> None:
    """A dependency's job log, next to a stub trace and traces without a log."""
    build = lean / ".lake" / "packages" / "dep" / ".lake" / "build" / "ir"
    trace(build / "dep.o.trace", *log)
    (build / "stub.trace").write_text("17", encoding="utf-8")  # a hash alone
    (build / "quiet.trace").write_text('{"depHash": "17"}', encoding="utf-8")
    (build / "null.trace").write_text('{"depHash": "17", "log": null}', encoding="utf-8")


OURS = Path(".lake") / "build" / "bin" / "rtp_export.trace"
C_WARNING = "stderr:\ndep.c: In function 'f':\ndep.c:3:9: warning: discards 'const' qualifier"
LINKED = "info: stderr:\ndep.c: In function 'f':\ndep.c:3:9: warning: discards 'const' qualifier\n"


def lake(result: tuple[int, str], seen: list[list[str]]) -> object:
    def run(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        seen.append(cmd)
        return result

    return run


def test_lean_build_shows_a_dependency_log_without_judging_it(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    trace(tmp_path / OURS)
    dependency(tmp_path, ("info", C_WARNING), ("info", "Dep.lean:1:0: a note"))
    seen: list[list[str]] = []
    out = LINKED + "info: Dep.lean:1:0: a note\nBuild completed successfully.\n"
    monkeypatch.setattr(check, "run", lake((0, out), seen))
    assert check.lean_build() is True
    assert seen == [["lake", "build", "--wfail"]]
    out = capsys.readouterr().out
    where = ".lake/packages/dep/.lake/build/ir/dep.o.trace"
    assert f"shown, not judged: {where}: info: {C_WARNING}\n" in out
    assert f"shown, not judged: {where}: info: Dep.lean:1:0: a note\n" in out


@pytest.mark.parametrize(
    "result",
    [
        (1, LINKED + "error: Dep.lean:1:0: unknown\n"),
        (0, LINKED + "PANIC at Rtp.lean:1:0\n"),
        (0, LINKED + "Rtp.c:1:1: warning: ours\n"),
        (0, LINKED + "warning: manifest out of date\n"),
        (0, LINKED + "info: PANIC at dep.c:3:9\n"),
    ],
    ids=[
        "the build fails",
        "a panic",
        "a line no job logged warns",
        "lake warns",
        "a dependency panics",
    ],
)
def test_lean_build_judges_every_line_but_a_dependency_s_job_log(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, result: tuple[int, str]
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    dependency(tmp_path, ("info", C_WARNING), ("info", "PANIC at dep.c:3:9"))
    seen: list[list[str]] = []
    monkeypatch.setattr(check, "run", lake(result, seen))
    assert check.lean_build() is False
    assert seen == [["lake", "build", "--wfail"]]


@pytest.mark.parametrize(
    ("job", "level", "message"),
    [
        (OURS, "info", "stderr:\n/usr/bin/ld: skipping incompatible libx.so"),
        (Path(".lake/build/lib/lean/RunThePaper.trace"), "warning", "RunThePaper.lean:2:0: old"),
        (Path(".lake/build/ir/RunThePaper.c.o.export.trace"), "error", "cc failed"),
    ],
    ids=["link output", "module warning", "object error"],
)
@pytest.mark.parametrize("twin", [False, True], ids=["alone", "a dependency logged it too"])
def test_lean_build_fails_on_anything_a_job_of_this_package_logged(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    job: Path,
    level: str,
    message: str,
    twin: bool,
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    (tmp_path / "RunThePaper.lean").write_text("", encoding="utf-8")
    trace(tmp_path / job, (level, message))
    if twin:
        dependency(tmp_path, (level, message))
    first = message.partition("\n")[0]
    monkeypatch.setattr(check, "run", lake((0, f"{level}: {first}\n"), []))
    assert check.lean_build() is False
    out = capsys.readouterr().out
    assert f"forbidden: {job.as_posix()}: {level}: {message}\n" in out
    assert out.count("forbidden: ") == 1


@pytest.mark.parametrize("where", [OURS, Path(".lake/packages/dep/.lake/build/dep.o.trace")])
def test_lean_build_fails_on_an_unreadable_trace(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    where: Path,
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    (tmp_path / where).parent.mkdir(parents=True)
    (tmp_path / where).write_text('{"log": [', encoding="utf-8")  # cut short
    monkeypatch.setattr(check, "run", lake((0, ""), []))
    assert check.lean_build() is False
    assert f"{where.as_posix()}: unreadable trace: " in capsys.readouterr().out


def test_lean_build_shows_every_dependency_s_log(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    for name in ("one", "two"):
        build = tmp_path / ".lake" / "packages" / name / ".lake" / "build"
        trace(build / "c.o.trace", ("info", C_WARNING))
    monkeypatch.setattr(check, "run", lake((0, LINKED + LINKED), []))
    assert check.lean_build() is True
    out = capsys.readouterr().out
    for name in ("one", "two"):
        where = f".lake/packages/{name}/.lake/build/c.o.trace"
        assert f"shown, not judged: {where}: info: {C_WARNING}\n" in out


@pytest.mark.parametrize(
    "content",
    [
        "[]",
        '"17"',
        "true",
        "-1",
        "18446744073709551616",
        '{"log": [{"message": "x"}]}',
        '{"log": [{"level": "loud", "message": "x"}]}',
        '{"log": [{"level": "info", "message": 17}]}',
        '{"log": false}',
        '{"log": [17]}',
        None,
    ],
    ids=[
        "a list",
        "a string",
        "a boolean",
        "a negative stub",
        "a stub of 2**64",
        "no level",
        "an unknown level",
        "a number message",
        "a false log",
        "an entry that is not an object",
        "a folder",
    ],
)
def test_lean_build_fails_on_a_trace_lake_would_not_read(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    content: str | None,
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    dependency(tmp_path, ("info", C_WARNING))
    bad = tmp_path / ".lake" / "packages" / "two" / ".lake" / "build" / "x.trace"
    if content is None:
        bad.mkdir(parents=True)  # unreadable as a file
    else:
        bad.parent.mkdir(parents=True)
        bad.write_text(content, encoding="utf-8")
    monkeypatch.setattr(check, "run", lake((0, LINKED), []))
    assert check.lean_build() is False
    assert ".lake/packages/two/.lake/build/x.trace: unreadable trace: " in capsys.readouterr().out


def test_roots_are_the_library_and_the_executables_of_the_lakefile() -> None:
    config = tomllib.loads((check.LEAN / "lakefile.toml").read_text(encoding="utf-8"))
    roots = [lib["name"] for lib in config["lean_lib"]] + [
        exe["root"] for exe in config["lean_exe"]
    ]
    assert sorted(check.ROOTS) == sorted(roots)
    assert sorted(check.EXES) == sorted(exe["name"] for exe in config["lean_exe"])


def test_lean_axioms_audits_every_root_and_reports_each(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "LEAN", tmp_path)
    seen: list[list[str]] = []

    def fake(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        seen.append(cmd)
        return (1 if cmd[-1] == "RtpExport" else 0), ""

    monkeypatch.setattr(check, "run", fake)
    assert check.lean_axioms() is False
    audits = [cmd[-1] for cmd in seen if "axiom-audit" in cmd]
    assert audits == ["RunThePaper", "RtpExport", "RtpVectors", "RtpConform"]


def test_lean_usage_needs_exit_two(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "usage: x\n"))
    assert check.lean_usage() is False
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (2, "usage: x\n"))
    assert check.lean_usage() is True


def test_shards_split_modules_once_each_and_evenly() -> None:
    counts = {"a": 705, "b": 635, "c": 224, "d": 195, "e": 172, "f": 152, "g": 31}
    groups = check.shards(counts, 4)
    assert sorted(m for g in groups for m in g) == sorted(counts)
    loads = [sum(counts[m] for m in g) for g in groups]
    assert max(loads) == 705  # no group above the largest module
    assert groups == check.shards(dict(reversed(counts.items())), 4)  # input order does not matter


def test_toml_writes_what_tomllib_reads() -> None:
    config: dict[str, object] = {
        "cosmic-ray": {"module-path": ["a.py"], "timeout": 60.0, "distributor": {"name": "http"}}
    }
    assert tomllib.loads(check.toml(config)) == config


class Workers:
    def __init__(self, dead: bool = False) -> None:
        self.pid, self.dead, self.waited = 7, dead, False

    def poll(self) -> int | None:
        return 1 if self.dead else None

    def wait(self) -> int:
        self.waited = True
        return 0

    def terminate(self) -> None:
        self.dead = True


def test_serve_refuses_a_busy_port_and_waits_for_every_worker(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    listening: set[int] = {check.PORT + 1}
    started: list[Workers] = []
    killed: list[int] = []

    def connect(address: tuple[str, int], _timeout: float) -> io.StringIO:
        if address[1] not in listening:
            raise ConnectionRefusedError
        return io.StringIO()

    def popen(dead: bool) -> object:
        def start(*_args: object, **_kwargs: object) -> Workers:
            started.append(Workers(dead))
            return started[-1]

        return start

    def sleep(_s: float) -> None:
        listening.update(check.PORT + i for i in range(check.WORKERS))  # the workers come up

    def killpg(pid: int, _sig: int) -> None:
        killed.append(pid)
        raise ProcessLookupError

    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(socket, "create_connection", connect)
    monkeypatch.setattr(time, "sleep", sleep)
    monkeypatch.setattr(os, "killpg", killpg, raising=False)  # windows has none
    monkeypatch.setattr(subprocess, "Popen", popen(False))
    assert check.serve(Path("c.toml")) is None
    assert started == []
    assert "is in use" in capsys.readouterr().out
    listening.clear()
    assert check.serve(Path("c.toml")) is not None
    assert len(started) == 1
    monkeypatch.setattr(subprocess, "Popen", popen(True))
    listening.clear()
    assert check.serve(Path("c.toml")) is None
    assert started[1].waited
    assert killed == [7]
    assert "did not start" in capsys.readouterr().out
    monkeypatch.setattr(sys, "platform", "win32")
    check.stop(cast("subprocess.Popen[bytes]", started[0]))
    assert started[0].dead
    assert started[0].waited
    assert killed == [7]  # no process group on windows


class Terminated(Workers):
    def __init__(self) -> None:
        super().__init__()
        self.terminated = False

    def terminate(self) -> None:
        self.terminated = True


def test_stop_terminates_the_workers_on_windows(monkeypatch: pytest.MonkeyPatch) -> None:
    w = Terminated()
    monkeypatch.setattr(sys, "platform", "win32")
    check.stop(cast("subprocess.Popen[bytes]", w))
    assert w.terminated
    assert w.waited


def test_dump_reads_one_json_line_per_mutant(monkeypatch: pytest.MonkeyPatch) -> None:
    line = [{"mutations": [{"module_path": "a.py"}]}, None]

    def fake(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        assert cmd[-2:] == ["dump", "s.sqlite"]
        return subprocess.CompletedProcess(
            cmd, 0, json.dumps(line) + "\n" + json.dumps(line) + "\n", ""
        )

    monkeypatch.setattr(subprocess, "run", fake)
    assert check.dump(Path("s.sqlite")) == [line, line]


def test_mutation_refuses_uncommitted_code_and_untested_mutants(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "cosmic-ray.toml").write_text(
        '[cosmic-ray]\nmodule-path = ["a.py", "b.py"]\n[cosmic-ray.distributor]\nname = "local"\n'
    )
    seen: list[list[str]] = []
    configs: list[dict[str, Any]] = []
    state = {"dirty": "", "fail": "", "outcome": "normal"}

    def run(cmd: list[str], _cwd: Path = tmp_path) -> tuple[int, str]:
        seen.append(cmd)
        if cmd[:2] == ["git", "status"]:
            return 0, state["dirty"]
        if cmd[3:4] == ["init"]:
            configs.append(tomllib.loads(Path(cmd[4]).read_text()))
        return (1 if state["fail"] in cmd else 0), ""

    def dump(_db: Path) -> list[list[dict[str, object]]]:
        mutants = [("a.py", "normal"), ("b.py", state["outcome"]), ("b.py", "normal")]
        return [[{"mutations": [{"module_path": m}]}, {"worker_outcome": o}] for m, o in mutants]

    stopped: list[object] = []
    monkeypatch.setattr(check, "run", run)
    monkeypatch.setattr(check, "dump", dump)
    monkeypatch.setattr(check, "serve", lambda _c: "workers")
    monkeypatch.setattr(check, "stop", stopped.append)
    monkeypatch.setattr(check, "MUTATION_SHARDS", 2)
    state["dirty"] = " M src/rtp/hash.py"
    assert check.mutation() is False
    assert "commit or stash" in capsys.readouterr().out
    state["dirty"] = ""
    assert check.mutation(2) is True
    assert [c["cosmic-ray"]["module-path"] for c in configs] == [["a.py", "b.py"], ["a.py"]]
    assert configs[1]["cosmic-ray"]["distributor"]["name"] == "http"
    assert [c[3] for c in seen if c[2] == "cosmic-ray"] == ["init", "init", "baseline", "exec"]
    assert stopped == ["workers"]
    seen.clear()
    configs.clear()
    assert check.mutation() is True
    assert [c["cosmic-ray"]["module-path"] for c in configs] == [["a.py", "b.py"]]
    state["outcome"] = "abnormal"
    assert check.mutation(1) is False
    assert "1 mutant(s) not tested" in capsys.readouterr().out
    state["outcome"] = "normal"
    for step in ("baseline", "cr-rate"):
        state["fail"] = step
        assert check.mutation() is False
    state["fail"] = "init"
    assert check.mutation(1) is False
    assert check.mutation() is False
    state["fail"] = ""
    monkeypatch.setattr(check, "serve", lambda _c: None)
    assert check.mutation() is False


def test_main_runs_an_opt_in_gate_only_when_named(monkeypatch: pytest.MonkeyPatch) -> None:
    calls: list[str] = []
    monkeypatch.setattr(check, "GATES", gates(calls))
    monkeypatch.setattr(check, "OPT_IN", {"c"})
    assert check.main([]) == 0
    assert check.main(["--skip", "a"]) == 0
    assert check.main(["c"]) == 0
    assert calls == ["a", "b", "b", "c"]


SPEC_ENTRY = {
    "id": "rtp:a",
    "family": "a",
    "title": "A",
    "module": "RunThePaper.Spec.M",
    "declaration": "M.f",
    "papers": [],
    "tags": [],
}


def producers(monkeypatch: pytest.MonkeyPatch, art: Path) -> None:
    """Stubs of the exporter and the suite run: each writes what a fresh run of it writes."""

    def export(_ids: list[str]) -> int:
        art.mkdir(parents=True, exist_ok=True)
        (art / "spec.h.json").write_text("spec\n", encoding="utf-8")
        (art / "latest.json").write_text('{"spec":"spec.h.json"}\n', encoding="utf-8")
        return 0

    def vectors(_ids: list[str]) -> int:
        (art / "vectors.v.json").write_text("suite\n", encoding="utf-8")
        latest = '{"spec":"spec.h.json","vectors":"vectors.v.json"}\n'
        (art / "latest.json").write_text(latest, encoding="utf-8")
        return 0

    monkeypatch.setattr(cli, "export", export)
    monkeypatch.setattr(cli, "vectors", vectors)


def committed() -> None:
    """what the two stubs write, as if committed"""
    cli.export([])
    cli.vectors([])


def test_export_current_refuses_what_a_fresh_export_would_not_write(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "specs.json").write_text(json.dumps([SPEC_ENTRY]), encoding="utf-8")
    art = tmp_path / "artifacts" / "a"
    producers(monkeypatch, art)
    assert check.export_current() is False
    assert "artifacts/a/spec.h.json: not committed" in capsys.readouterr().out
    assert not art.exists()  # what the export wrote is removed again, its folder too
    committed()
    assert check.export_current() is True
    (art / "spec.h.json").write_text("tampered\n", encoding="utf-8")
    assert check.export_current() is False
    assert "artifacts/a/spec.h.json: differs from a fresh export" in capsys.readouterr().out
    assert (art / "spec.h.json").read_text(encoding="utf-8") == "tampered\n"  # left as it was
    committed()
    (art / "vectors.v.json").unlink()
    assert check.export_current() is False
    assert "artifacts/a/vectors.v.json: not committed" in capsys.readouterr().out
    assert not (art / "vectors.v.json").exists()
    (art / "vectors.v.json").write_text("tampered\n", encoding="utf-8")
    assert check.export_current() is False
    assert "artifacts/a/vectors.v.json: differs from a fresh export" in capsys.readouterr().out
    committed()
    (art / "spec.old.json").write_text("old\n", encoding="utf-8")
    assert check.export_current() is False
    assert "artifacts/a/spec.old.json: no spec exports it" in capsys.readouterr().out
    (art / "spec.old.json").unlink()
    monkeypatch.setattr(cli, "export", lambda _ids: 1)
    assert check.export_current() is False

    def unreadable(_ids: list[str]) -> int:
        (art / "spec.new.json").write_text("half\n", encoding="utf-8")
        raise ValueError("specs.json is not JSON")

    monkeypatch.setattr(cli, "export", unreadable)
    assert check.export_current() is False
    assert "export: rtp export did not run\nspecs.json is not JSON" in capsys.readouterr().out
    assert sorted(p.name for p in art.iterdir()) == ["latest.json", "spec.h.json", "vectors.v.json"]

    for x in (FileNotFoundError("no specs.json"), TypeError("specs.json is a JSON list")):

        def fails(_ids: list[str], x: Exception = x) -> int:
            raise x

        monkeypatch.setattr(cli, "export", fails)
        assert check.export_current() is False
        assert f"export: rtp export did not run\n{x}" in capsys.readouterr().out

    (art / "verdicts").mkdir()
    (art / "verdicts" / "gate.h.json").write_text("a run\n", encoding="utf-8")
    producers(monkeypatch, art)
    assert check.export_current() is True  # a run's report under verdicts/ no export writes


def test_export_current_refuses_a_suite_a_fresh_run_does_not_write(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A suite of an earlier run, a file no producer writes, and a suite run that fails."""
    monkeypatch.setattr(check, "ROOT", tmp_path)
    art = tmp_path / "artifacts" / "a"
    producers(monkeypatch, art)
    committed()
    for stray in ("vectors.old.json", "notes.json"):
        (art / stray).write_text("old\n", encoding="utf-8")
        assert check.export_current() is False
        assert f"artifacts/a/{stray}: no spec exports it" in capsys.readouterr().out
        assert (art / stray).read_text(encoding="utf-8") == "old\n"  # put back
        (art / stray).unlink()
    assert check.export_current() is True
    monkeypatch.setattr(cli, "vectors", lambda _ids: 1)
    assert check.export_current() is False
    assert capsys.readouterr().out == ""

    def half(_ids: list[str]) -> int:
        (art / "vectors.new.json").write_text("half\n", encoding="utf-8")
        raise OSError("lake is not on the path")

    monkeypatch.setattr(cli, "vectors", half)
    assert check.export_current() is False
    assert "export: rtp vectors did not run\nlake is not on the path" in capsys.readouterr().out
    assert sorted(p.name for p in art.iterdir()) == ["latest.json", "spec.h.json", "vectors.v.json"]
    assert (art / "latest.json").read_text(encoding="utf-8").endswith('"vectors.v.json"}\n')


def test_export_current_refuses_a_stray_file_under_the_store(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Only the gate's own reports are exempt: a verdict or a note under verdicts/ is judged."""
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "specs.json").write_text(json.dumps([SPEC_ENTRY]), encoding="utf-8")
    art = tmp_path / "artifacts" / "a"
    producers(monkeypatch, art)
    committed()
    (art / store.STORE).mkdir()
    (art / store.STORE / "gate.h.json").write_text("a run\n", encoding="utf-8")
    assert check.export_current() is True
    for stray in ("notes.json", f"verdict.{'d' * 64}.json"):
        (art / store.STORE / stray).write_text("{}\n", encoding="utf-8")
        assert check.export_current() is False
        out = capsys.readouterr().out
        assert f"artifacts/a/{store.STORE}/{stray}: no spec exports it" in out
        assert "gate.h.json" not in out
        (art / store.STORE / stray).unlink()


def test_export_current_does_not_count_a_capture_as_an_export(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A capture or a run record under captures/ is a conformance run's, as a report the gate's."""
    monkeypatch.setattr(check, "ROOT", tmp_path)
    art = tmp_path / "artifacts" / "a"
    producers(monkeypatch, art)
    committed()
    (art / "captures").mkdir()
    names = [f"capture.{'c' * 64}.json", f"run.{'d' * 64}.json"]
    for name in names:
        (art / "captures" / name).write_text("{}\n", encoding="utf-8")
    assert check.export_current() is True
    assert sorted(p.name for p in (art / "captures").iterdir()) == names  # put back
    for stray in ("captures.json", "nested/captures/capture.json"):  # only a spec's own folder
        (art / stray).parent.mkdir(parents=True, exist_ok=True)
        (art / stray).write_text("{}\n", encoding="utf-8")
        assert check.export_current() is False
        assert f"artifacts/a/{stray}: no spec exports it" in capsys.readouterr().out
        (art / stray).unlink()


FIXTURES = check.ROOT / "schema" / "fixtures" / "verdicts"


def fixtures(h: str) -> list[Path]:
    """the fixture verdicts whose inputs hash is `h`"""
    return [
        p
        for p in sorted(FIXTURES.glob("verdict.*.json"))
        if json.loads(p.read_text(encoding="utf-8"))["inputsHash"] == h
    ]


def kind(doc: graph.Capture | record.Run) -> str:
    return "run" if isinstance(doc, record.Run) else "capture"


def records(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> tuple[Path, list[Path]]:
    """A committed export with the fixtures' judged capture and run record under `captures/`, a
    stub of `rtp_conform` that prints the first fixture verdict of each, its path put back, and
    one of `rtp_vectors` that writes the fixture suite a variant names."""
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "specs.json").write_text(json.dumps([SPEC_ENTRY]), encoding="utf-8")
    art = tmp_path / "artifacts" / "a"
    producers(monkeypatch, art)
    committed()
    (art / "captures").mkdir()
    (art / store.STORE).mkdir()
    held = []
    for p in FIXTURES.glob("*.json"):
        if p.name.split(".")[0] in ("capture", "run") and len(fixtures(p.name.split(".")[1])) > 1:
            shutil.copy(p, art / "captures" / p.name)
            held.append(art / "captures" / p.name)

    def judged(id: str, module: str, path: Path, run: Path | None = None) -> list[Verdict]:
        assert (id, module) == ("rtp:a", "RunThePaper.Spec.M")
        for p in [path] + ([run] if run else []):  # put back to be judged
            assert p.read_bytes() == (FIXTURES / p.name).read_bytes()
        first = fixtures(path.name.split(".")[1])[0]
        v = Verdict.model_validate_json(first.read_text(encoding="utf-8"))
        assert (run.name if run else None) == (f"run.{v.runHash}.json" if v.runHash else None)
        return [v]

    def assigned(_i: str, v: Verdict) -> Vectors:
        named = FIXTURES / f"vectors.{v.tolerance.id if v.tolerance else ''}.json"
        return Vectors.model_validate_json(named.read_text(encoding="utf-8"))

    monkeypatch.setattr(cli, "judged", judged)
    monkeypatch.setattr(cli, "assigned", assigned)  # the suite the variant names
    monkeypatch.setattr(  # a fresh capture or run of a file target writes the committed one
        check,
        "recaptured",
        lambda _i, c: f"wrote artifacts/a/captures/{kind(c)}.{hash.hash_of(c)}.json\n",
    )
    return art, sorted(held)


def test_export_current_refuses_a_verdict_a_fresh_conform_does_not_print(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    art, held = records(monkeypatch, tmp_path)
    for p in held:
        first = fixtures(p.name.split(".")[1])[0]
        shutil.copy(first, art / store.STORE / first.name)
        v = Verdict.model_validate_json(first.read_text(encoding="utf-8"))
        if cli.variant(v) and v.tolerance:  # the suite it was judged by
            shutil.copy(FIXTURES / f"vectors.{v.tolerance.id}.json", art)
    assert check.export_current() is True
    assert all(p.read_bytes() == (FIXTURES / p.name).read_bytes() for p in held)
    cap = held[0]
    first, second = fixtures(cap.name.split(".")[1])[:2]
    of = f"a fresh rtp_conform of artifacts/a/captures/{cap.name}"
    shutil.copy(second, art / store.STORE / second.name)
    assert check.export_current() is False
    out = capsys.readouterr().out
    assert f"artifacts/a/{store.STORE}/{second.name}: no {of.removeprefix('a ')} prints it" in out
    assert "no spec exports it" not in out
    (art / store.STORE / second.name).unlink()
    (art / store.STORE / first.name).write_text(
        json.dumps(json.loads(first.read_text(encoding="utf-8")), indent=1), encoding="utf-8"
    )
    assert check.export_current() is False
    assert f"{store.STORE}/{first.name}: differs from what {of} prints" in capsys.readouterr().out
    (art / store.STORE / first.name).unlink()
    (art / store.STORE / second.name).write_bytes(second.read_bytes())
    assert check.export_current() is False
    out = capsys.readouterr().out
    assert f"artifacts/a/{store.STORE}/{first.name}: {of} prints it, not committed" in out
    monkeypatch.setattr(cli, "judged", lambda _i, _m, *_p: "rtp_conform rtp:a failed\nno graph")
    assert check.export_current() is False
    said = f"artifacts/a/captures/{cap.name}: rtp_conform did not judge it\nrtp_conform rtp:a"
    assert said in capsys.readouterr().out
    (tmp_path / "specs.json").write_text("[", encoding="utf-8")
    assert check.export_current() is False
    assert "export: rtp conform did not run\n" in capsys.readouterr().out


def test_export_current_captures_a_file_target_again(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    art, held = records(monkeypatch, tmp_path)
    for p in held:
        first = fixtures(p.name.split(".")[1])[0]
        shutil.copy(first, art / store.STORE / first.name)
        v = Verdict.model_validate_json(first.read_text(encoding="utf-8"))
        if cli.variant(v) and v.tolerance:  # the suite it was judged by
            shutil.copy(FIXTURES / f"vectors.{v.tolerance.id}.json", art)
    assert check.export_current() is True
    torchless = "rtp capture: torch is not installed; run uv sync --group capture\n"
    monkeypatch.setattr(check, "recaptured", lambda _i, _c: torchless)
    assert check.export_current() is False
    out = capsys.readouterr().out
    for p in held:  # a capture and a run record
        what = p.name.split(".")[0]
        said = f"artifacts/a/captures/{p.name}: a fresh {what} of its target does not write it\n"
        assert said + torchless in out


def test_export_current_judges_a_fresh_run_whose_digits_differ(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Floating point is not bitwise reproducible across processors: a fresh run whose last digit
    differs passes when it gives exactly the committed verdicts, and fails when any differs."""
    art, held = records(monkeypatch, tmp_path)
    for p in held:
        first = fixtures(p.name.split(".")[1])[0]
        shutil.copy(first, art / store.STORE / first.name)
        v = Verdict.model_validate_json(first.read_text(encoding="utf-8"))
        if cli.variant(v) and v.tolerance:  # the suite it was judged by
            shutil.copy(FIXTURES / f"vectors.{v.tolerance.id}.json", art)
    run = next(p for p in held if p.name.startswith("run."))
    doc = record.Run.model_validate_json(run.read_text(encoding="utf-8"))
    outs = list(doc.outputs or [])
    i, o = next((i, o) for i, o in enumerate(outs) if o.value)
    assert o.value
    x = Fraction(o.value.data[0])
    data = [str(x + Fraction(1, x.denominator)), *o.value.data[1:]]  # one unit in the last place
    outs[i] = o.model_copy(update={"value": o.value.model_copy(update={"data": data})})
    fresh = doc.model_copy(update={"outputs": outs})
    h = hash.hash_of(fresh)
    path = art / "captures" / f"run.{h}.json"
    base, made = cli.judged, check.recaptured
    change: dict[str, object] = {}

    def again(i: str, c: graph.Capture | record.Run) -> str:
        if not isinstance(c, record.Run) or c != doc:
            return made(i, c)
        path.write_text(hash.canonical(fresh.model_dump(mode="json")) + "\n", encoding="utf-8")
        return f"wrote artifacts/a/captures/{path.name}\n"

    def judged(i: str, m: str, p: Path, q: Path | None = None) -> list[Verdict] | str:
        out = base(i, m, run if p == path else p, run if q == path else q)
        if path not in (p, q) or isinstance(out, str):
            return out
        ran = {"inputsHash": h} if p == path else {"runHash": h}
        return [v.model_copy(update={**ran, **change}) for v in out]

    monkeypatch.setattr(check, "recaptured", again)
    monkeypatch.setattr(cli, "judged", judged)
    assert check.export_current() is True
    out = capsys.readouterr().out
    assert f"artifacts/a/captures/{run.name}: case {i} committed" in out
    assert (
        f"artifacts/a/captures/{run.name}: a fresh run differs in its digits, not its verdict"
        in out
    )
    t = Verdict.model_validate_json(fixtures(run.name.split(".")[1])[0].read_text()).target
    change["target"] = t.model_copy(update={"version": "2.15.0"})  # any part of a verdict
    assert check.export_current() is False
    out = capsys.readouterr().out
    said = f"artifacts/a/captures/{run.name}: a fresh run of its target does not write it\n"
    assert said + f"wrote artifacts/a/captures/{path.name}\nits verdicts differ" in out
    assert not path.exists()  # the gate leaves the tree as it was
    monkeypatch.setattr(cli, "judged", lambda _i, _m, *_p: "rtp_conform rtp:a failed\nno run")
    assert check.export_current() is False
    assert said + f"wrote artifacts/a/captures/{path.name}\nrtp_conform rtp:a failed" in (
        capsys.readouterr().out
    )


def test_export_current_makes_no_record_of_a_repository_target_again(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    art, held = records(monkeypatch, tmp_path)
    made: list[object] = []

    def again(_i: str, c: object) -> str:
        made.append(c)
        return ""

    monkeypatch.setattr(check, "recaptured", again)
    monkeypatch.setattr(cli, "judged", lambda _i, _m, *_p: [])
    models: list[type[graph.Capture | record.Run]] = [graph.Capture, record.Run]
    for h, model in zip(held, models, strict=True):  # a capture, a run
        doc = model.model_validate_json(h.read_text(encoding="utf-8"))
        t = doc.target.model_copy(update={"commit": "0" * 40})
        doc = doc.model_copy(update={"target": t})
        p = art / "captures" / f"{kind(doc)}.{hash.hash_of(doc)}.json"
        p.write_text(hash.canonical(doc.model_dump(mode="json")) + "\n", encoding="utf-8")
        bad, _ = check.conformed(tmp_path / "artifacts", {p: p.read_bytes()})
        assert made == []  # not made again
        assert bad == [f"artifacts/a/captures/{p.name}: no committed verdict names it"]


def test_a_committed_capture_of_a_repository_target_is_refused(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A graph and a run record no code here makes again, each with its verdict, fail."""
    art, held = records(monkeypatch, tmp_path)
    printed: dict[str, Verdict] = {}
    moved: dict[str, str] = {}  # each record's hash, before and after
    for p in held:  # a capture and a run record
        model = record.Run if p.name.startswith("run.") else graph.Capture
        doc = model.model_validate_json(p.read_text(encoding="utf-8"))
        t = doc.target.model_copy(update={"repository": "https://example.invalid/grpo.git"})
        doc = doc.model_copy(update={"target": t.model_copy(update={"commit": "a" * 40})})
        p.unlink()
        h = moved[p.name.split(".")[1]] = hash.hash_of(doc)
        (art / "captures" / f"{kind(doc)}.{h}.json").write_text(
            hash.canonical(doc.model_dump(mode="json")) + "\n", encoding="utf-8"
        )
    for was, h in moved.items():
        v = Verdict.model_validate_json(fixtures(was)[0].read_text(encoding="utf-8"))
        if cli.variant(v) and v.tolerance:  # the suite it was judged by
            shutil.copy(FIXTURES / f"vectors.{v.tolerance.id}.json", art)
        v = v.model_copy(update={"inputsHash": h, "runHash": v.runHash and moved[v.runHash]})
        (art / store.STORE / f"verdict.{hash.hash_of(v)}.json").write_text(
            hash.canonical(v.model_dump(mode="json")) + "\n", encoding="utf-8"
        )
        printed[h] = v
    made: list[object] = []

    def again(_i: str, c: object) -> str:
        made.append(c)
        return ""

    monkeypatch.setattr(check, "recaptured", again)
    monkeypatch.setattr(cli, "judged", lambda _i, _m, p, *_r: [printed[p.name.split(".")[1]]])
    assert check.export_current() is False
    out = capsys.readouterr().out
    assert made == []  # not made again
    for h, v in printed.items():
        what = "run" if v.mode == "black" else "capture"
        said = f"artifacts/a/captures/{what}.{h}.json: a {what} of a repository target"
        assert f"{said} is not made again here, so it cannot be committed\n" in out
    assert out.count("artifacts/a/") == 2  # nothing else is wrong


def test_recaptured_runs_rtp_capture_with_torch(monkeypatch: pytest.MonkeyPatch) -> None:
    (p,) = [p for p in sorted(FIXTURES.glob("capture.*.json")) if fixtures(p.name.split(".")[1])][
        :1
    ]
    cap = graph.Capture.model_validate_json(p.read_text(encoding="utf-8"))
    cap = cap.model_copy(update={"lowered": ["log_softmax"]})
    seen: list[list[str]] = []

    def run(cmd: list[str]) -> tuple[int, str]:
        seen.append(cmd)
        return 0, "wrote it\n"

    monkeypatch.setattr(check, "run", run)
    assert check.recaptured("rtp:a", cap) == "wrote it\n"
    ports = ",".join(f"{k}={a}" for k, a in cap.ports.items())
    target = f"{cap.target.repository}::{cap.target.entry}"
    uv = ["uv", "run", "--locked", "--group", "capture", "rtp", "capture", "rtp:a", target]
    assert seen == [[*uv, "--ports", ports, "--format", cap.format, "--lower", "log_softmax"]]


def test_recaptured_runs_a_black_rtp_conform_of_a_run_with_torch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    (p,) = sorted(FIXTURES.glob("run.*.json"))[:1]
    r = record.Run.model_validate_json(p.read_text(encoding="utf-8"))
    seen: list[list[str]] = []

    def run(cmd: list[str]) -> tuple[int, str]:
        seen.append(cmd)
        return 0, "wrote it\n"

    monkeypatch.setattr(check, "run", run)
    assert check.recaptured("rtp:a", r) == "wrote it\n"
    ports = ",".join(f"{k}={a}" for k, a in r.ports.items())
    target = f"{r.target.repository}::{r.target.entry}"
    uv = ["uv", "run", "--locked", "--group", "capture", "rtp", "conform", "rtp:a", target]
    assert seen == [[*uv, "--ports", ports, "--format", r.format, "--black"]]


def test_export_current_judges_the_suite_of_each_variant_again(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    art, held = records(monkeypatch, tmp_path)
    cap, rec = (next(p for p in held if p.name.startswith(k)) for k in ("capture.", "run."))
    variant = next(
        p
        for p in fixtures(cap.name.split(".")[1])
        if json.loads(p.read_text(encoding="utf-8"))["outcome"] == "variant"
    )
    first = fixtures(rec.name.split(".")[1])[0]
    for v in (variant, first):
        shutil.copy(v, art / store.STORE / v.name)
        w = Verdict.model_validate_json(v.read_text(encoding="utf-8"))
        if cli.variant(w) and w.tolerance:  # the suite it was judged by
            shutil.copy(FIXTURES / f"vectors.{w.tolerance.id}.json", art)
    tol = json.loads(variant.read_text(encoding="utf-8"))["tolerance"]["id"]
    suite = FIXTURES / f"vectors.{tol}.json"

    def judged(_i: str, _m: str, path: Path, _run: Path | None = None) -> list[Verdict]:
        pick = variant if path.name.startswith("capture.") else first
        return [Verdict.model_validate_json(pick.read_text(encoding="utf-8"))]

    monkeypatch.setattr(cli, "judged", judged)  # records' assigned: the suite each names
    assert check.export_current() is True  # the variant's suite is no export's, and judged
    (art / suite.name).write_text("tampered\n", encoding="utf-8")
    assert check.export_current() is False
    said = f"artifacts/a/{suite.name}: is not the suite rtp_vectors writes for the variant"
    assert said in capsys.readouterr().out
    monkeypatch.setattr(cli, "assigned", lambda _i, _v: "rtp_vectors rtp:a failed")
    assert check.export_current() is False
    assert said + "\nrtp_vectors rtp:a failed" in capsys.readouterr().out


def test_export_current_makes_a_record_again_at_the_assignment_its_verdicts_are_judged_at(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The fixture rtp conform --at wrote: its capture and run made again with --at, judged at
    it, and the committed suite of that assignment is the one rtp_vectors writes for it, byte for
    byte, counted among what was judged."""
    recaptured = check.recaptured
    art, held = records(monkeypatch, tmp_path)
    for p in held:
        p.unlink()  # the fixture judged at an assignment alone
    (p,) = (q for q in sorted(FIXTURES.glob("verdict.*.json")) if '"at":' in q.read_text("utf-8"))
    v = Verdict.model_validate_json(p.read_text(encoding="utf-8"))
    shutil.copy(p, art / store.STORE / p.name)
    for name in (f"capture.{v.inputsHash}.json", f"run.{v.runHash}.json"):
        shutil.copy(FIXTURES / name, art / "captures" / name)
    suite = FIXTURES / f"vectors.{v.vectorsHash}.json"
    shutil.copy(suite, art)
    made: list[tuple[str, dict[str, str] | None]] = []
    asked: list[tuple[str, str | None, dict[str, str] | None]] = []
    pairs: list[str] = []

    def again(_i: str, c: graph.Capture | record.Run, at: dict[str, str] | None = None) -> str:
        made.append((kind(c), at))
        return f"wrote artifacts/a/captures/{kind(c)}.{hash.hash_of(c)}.json\n"

    def judged(
        _i: str, _m: str, path: Path, run: Path | None = None, *, at: dict[str, str] | None = None
    ) -> list[Verdict]:
        asked.append((path.name, run.name if run else None, at))
        return [v]

    def suite_of(_i: str, p: str) -> Vectors:
        pairs.append(p)
        return Vectors.model_validate_json(suite.read_text(encoding="utf-8"))

    monkeypatch.setattr(check, "recaptured", again)
    monkeypatch.setattr(cli, "judged", judged)
    monkeypatch.setattr(cli, "suite_of", suite_of)
    assert check.export_current() is True
    assert made == [("capture", v.at), ("run", v.at)]
    assert asked == [(f"capture.{v.inputsHash}.json", f"run.{v.runHash}.json", v.at)]
    assert pairs == [cli.spelled(v.at or {})]
    (art / suite.name).write_text("tampered\n", encoding="utf-8")
    assert check.export_current() is False
    said = f"artifacts/a/{suite.name}: is not the suite rtp_vectors writes for the assignment"
    assert said in capsys.readouterr().out
    monkeypatch.setattr(cli, "suite_of", lambda _i, _p: "rtp_vectors rtp:a failed")
    assert check.export_current() is False
    assert said + "\nrtp_vectors rtp:a failed" in capsys.readouterr().out
    assert [check.reading(d) for d in (b"not json", b"[]", b'{"at": 1}')] == [None] * 3
    seen: list[list[str]] = []

    def run(cmd: list[str]) -> tuple[int, str]:
        seen.append(cmd)
        return 0, "wrote it\n"

    monkeypatch.setattr(check, "run", run)
    cap = graph.Capture.model_validate_json(
        (FIXTURES / f"capture.{v.inputsHash}.json").read_text(encoding="utf-8")
    )
    assert recaptured("rtp:a", cap, v.at) == "wrote it\n"
    assert seen[0][-2:] == ["--at", cli.spelled(v.at or {})]


def test_export_current_refuses_a_capture_no_verdict_names(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    art, held = records(monkeypatch, tmp_path)
    assert [p.name.split(".")[0] for p in held] == ["capture", "run"]
    (art / store.STORE / "verdict.json").write_text("not json\n", encoding="utf-8")
    assert check.export_current() is False
    out = capsys.readouterr().out
    for p in held:
        assert f"artifacts/a/captures/{p.name}: no committed verdict names it" in out
    other = tmp_path / "artifacts" / "b" / "captures" / held[0].name
    other.parent.mkdir(parents=True)
    shutil.copy(held[0], other)
    assert check.export_current() is False
    out = capsys.readouterr().out
    assert f"artifacts/b/captures/{other.name}: no committed verdict names it" in out
    assert f"artifacts/b/captures/{other.name}: specs.json lists no spec of b" in out
    assert other.read_bytes() == held[0].read_bytes()  # put back


def test_a_white_capture_is_judged_beside_the_committed_run_its_verdict_names(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The run no black verdict names is no record of its own, and is made again; missing, it is
    a finding and the capture is not judged."""
    art, held = records(monkeypatch, tmp_path)
    cap, run = held
    for v in fixtures(cap.name.split(".")[1])[:1]:  # a white verdict alone, the one judged
        shutil.copy(v, art / store.STORE / v.name)
        w = Verdict.model_validate_json(v.read_text(encoding="utf-8"))
        assert run.name == f"run.{w.runHash}.json"
        if cli.variant(w) and w.tolerance:
            shutil.copy(FIXTURES / f"vectors.{w.tolerance.id}.json", art)
    made: list[str] = []
    beside: list[Path | None] = []

    def again(_i: str, c: graph.Capture | record.Run) -> str:
        made.append(kind(c))
        return f"wrote artifacts/a/captures/{kind(c)}.{hash.hash_of(c)}.json\n"

    def judged(_i: str, _m: str, path: Path, r: Path | None = None) -> list[Verdict]:
        beside.append(r)
        first = fixtures(path.name.split(".")[1])[0]
        return [Verdict.model_validate_json(first.read_text(encoding="utf-8"))]

    monkeypatch.setattr(check, "recaptured", again)
    monkeypatch.setattr(cli, "judged", judged)
    assert check.export_current() is True
    assert (made, beside) == (["capture", "run"], [run])
    run.unlink()
    made.clear()
    beside.clear()
    assert check.export_current() is False
    said = f"artifacts/a/captures/{cap.name}: its verdicts name the run record {run.name},"
    assert f"{said} which is not committed\n" in capsys.readouterr().out
    assert (made, beside) == ([], [])  # nothing judged without it


def manifest_without_floatlib(root: Path) -> None:
    """A lean/ whose lake-manifest.json locks every pinned package but floatlib."""
    (root / "lean").mkdir()
    (root / "lean" / "lean-toolchain").write_text("leanprover/lean4:v9.9.9\n", encoding="utf-8")
    packages = [{"name": "TorchLean", "rev": "t"}]
    (root / "lean" / "lake-manifest.json").write_text(
        json.dumps({"packages": packages}), encoding="utf-8"
    )
    (root / "pyproject.toml").write_text('[project]\nversion = "9.0.1"\n', encoding="utf-8")


def test_a_missing_lean_pin_fails_the_gates_gate_without_a_traceback(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The provenance gate reads the pins; a package the manifest lacks fails the run, named."""
    shutil.copytree(check.ROOT / "artifacts", tmp_path / "artifacts")
    shutil.copy(check.ROOT / "specs.json", tmp_path / "specs.json")
    manifest_without_floatlib(tmp_path)
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    monkeypatch.setattr(provenance, "ROOT", tmp_path)
    before = {p: p.read_bytes() for p in (tmp_path / "artifacts").rglob("*") if p.is_file()}
    assert check.gates_current() is False
    assert "gates: rtp gate did not run\n'floatlib'" in capsys.readouterr().out
    after = {p: p.read_bytes() for p in (tmp_path / "artifacts").rglob("*") if p.is_file()}
    assert after == before  # the stores are put back


def test_a_missing_lean_pin_fails_the_export_gate_without_a_traceback(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    manifest_without_floatlib(tmp_path)
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "artifacts").mkdir()

    def reads_the_pins(_ids: list[str]) -> int:
        provenance.pins(tmp_path)
        return 0

    monkeypatch.setattr(cli, "export", reads_the_pins)
    assert check.export_current() is False
    assert "export: rtp export did not run\n'floatlib'" in capsys.readouterr().out


def test_the_gates_gate_runs_rtp_gate_on_every_spec_and_judges_the_committed_report(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    art = tmp_path / "artifacts" / "a"
    report = art / store.STORE / "gate.h.json"
    calls: list[list[str]] = []

    def gate(ids: list[str]) -> int:
        calls.append(ids)
        report.parent.mkdir(parents=True, exist_ok=True)
        for old in report.parent.glob("gate.*.json"):
            old.unlink()  # the store replaces the spec's earlier report
        report.write_text("a run\n", encoding="utf-8")
        return 0

    monkeypatch.setattr(cli, "gate", gate)
    assert check.gates_current() is False
    assert "artifacts/a/verdicts/gate.h.json: not committed" in capsys.readouterr().out
    assert not art.exists()  # what the run wrote is removed again, its folders too
    report.parent.mkdir(parents=True)
    report.write_text("a run\n", encoding="utf-8")
    assert check.gates_current() is True
    report.write_text("tampered\n", encoding="utf-8")
    assert check.gates_current() is False
    assert "artifacts/a/verdicts/gate.h.json: differs from a fresh run" in capsys.readouterr().out
    assert report.read_text(encoding="utf-8") == "tampered\n"  # left as it was
    stale = report.with_name("gate.old.json")
    stale.write_text("a run\n", encoding="utf-8")
    report.write_text("a run\n", encoding="utf-8")
    assert check.gates_current() is False
    out = capsys.readouterr().out
    assert "artifacts/a/verdicts/gate.old.json: no run of the gates writes it" in out
    stale.unlink()
    assert calls == [[]] * 4  # every spec of specs.json, never a subset

    def found(_ids: list[str]) -> int:
        return 1  # a finding of a gate, with the committed report the one it writes

    monkeypatch.setattr(cli, "gate", found)
    assert check.gates_current() is False

    def unreadable(_ids: list[str]) -> int:
        raise ValueError("specs.json is not JSON")

    monkeypatch.setattr(cli, "gate", unreadable)
    assert check.gates_current() is False
    assert "gates: rtp gate did not run\nspecs.json is not JSON" in capsys.readouterr().out
    assert report.read_text(encoding="utf-8") == "a run\n"


def test_fetched_keeps_a_tree_at_its_pin_and_refetches_any_other(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    seen: list[list[str]] = []
    head = "abc"

    def fake(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        seen.append(cmd)
        return (1 if cmd[:2] == ["git", "fetch"] and head == "bad" else 0), head + "\n"

    monkeypatch.setattr(check, "run", fake)
    tree = tmp_path / ".tools" / "x"
    assert check.fetched("x", "u", "abc") == tree
    assert [c[1] for c in seen] == ["init", "fetch", "checkout"]
    seen.clear()
    (tree / ".git").mkdir()
    assert check.fetched("x", "u", "abc") == tree
    assert [c[1] for c in seen] == ["rev-parse"]
    head = "bad"
    assert check.fetched("x", "u", "abc") is None


class Child:
    def __init__(self, out: bytes | None) -> None:
        self.pid = len(out or b"")
        self.stdout = None if out is None else io.BytesIO(out)


def test_nanoda_exports_each_root_to_a_file_then_checks_it(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(check, "lean_build", lambda: True)
    monkeypatch.setattr(check, "fetched", lambda name, _url, _rev: tmp_path / name)
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, ""))
    (tmp_path / ".tools").mkdir()
    report = b"Checked 3 declarations with no typechecker errors"
    statuses: dict[int, int] = {}
    exports: list[list[str]] = []

    def popen(cmd: list[str], **kw: object) -> Child:
        if kw["stdout"] != subprocess.PIPE:
            exports.append(cmd[3:])
        return Child(report) if kw["stdout"] == subprocess.PIPE else Child(None)

    class Use:
        ru_maxrss = 2048

    monkeypatch.setattr(subprocess, "Popen", popen)
    monkeypatch.setattr(
        os, "wait4", lambda pid, _o: (pid, statuses.get(pid, 0), Use()), raising=False
    )
    assert check.nanoda() is True
    assert exports == [[root] for root in check.ROOTS]  # one root per environment
    config = json.loads((tmp_path / ".tools" / "nanoda.json").read_text(encoding="utf-8"))
    assert config["export_file_path"] == str(tmp_path / ".tools" / "nanoda.export")
    assert config["permitted_axioms"] == check.NANODA_AXIOMS
    assert config["stack_size_bytes"] == check.NANODA_STACK
    assert not (tmp_path / ".tools" / "nanoda.export").exists()  # removed after the check
    out = capsys.readouterr().out
    for root in check.ROOTS:
        assert f"lean4export {root}: exit 0, peak 2 MB" in out
        assert f"nanoda {root}: exit 0, peak 2 MB" in out
    report = b"fatal runtime error: stack overflow, aborting"
    statuses[len(report)] = 134  # aborted
    assert check.nanoda() is False
    assert "stack overflow" in capsys.readouterr().out
    statuses[len(report)] = 0
    assert check.nanoda() is False  # exit 0 without the success line
    capsys.readouterr()
    statuses[0] = 256  # every export fails
    exports.clear()
    assert check.nanoda() is False
    assert len(exports) == len(check.ROOTS)  # a failing root does not stop the others
    assert "nanoda RunThePaper: exit" not in capsys.readouterr().out
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, ""))
    assert check.nanoda() is False
    monkeypatch.setattr(check, "fetched", lambda _n, _u, _r: None)
    assert check.nanoda() is False
    monkeypatch.setattr(check, "lean_build", lambda: False)
    assert check.nanoda() is False
    monkeypatch.setattr(sys, "platform", "win32")
    assert check.nanoda() is False
