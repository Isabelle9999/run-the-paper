import errno
import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import time
import tomllib
from collections.abc import Callable
from importlib import metadata
from pathlib import Path
from typing import Any, Self

import pytest

from rtp import cli, contract, hash
from rtp.bench_test import put
from rtp.capture import child, graph
from rtp.capture.child_test import request as child_request
from rtp.capture.graph_test import op, output, port, ref
from rtp.contract_test import H, spec, verdict
from rtp.contract_test import vectors as suite
from rtp.gates import store
from rtp.run import child as runner
from rtp.run import record

ROOT = Path(__file__).resolve().parents[2]


def test_no_args_prints_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main([]) == 2
    out = capsys.readouterr().out
    assert out.startswith("usage: rtp <")
    assert all(name in out for name in cli.COMMANDS)


def test_unknown_command_is_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["nope"]) == 2
    assert "usage:" in capsys.readouterr().out


def test_unimplemented_command_names_what_is_missing(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["card"]) == 2
    assert "method cards is missing" in capsys.readouterr().out


def test_schema_writes_one_file_per_model(tmp_path: Path) -> None:
    assert cli.schema(tmp_path) == 0
    assert sorted(p.name for p in tmp_path.iterdir()) == [
        "card.schema.json",
        "spec.schema.json",
        "vectors.schema.json",
        "verdict.schema.json",
    ]
    assert b"\r" not in (tmp_path / "spec.schema.json").read_bytes()  # lf on windows too


def test_schema_command_runs(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    assert cli.main(["schema"]) == 0
    assert (tmp_path / "schema" / "spec.schema.json").exists()


def entry(id: str = "rtp:grpo", module: str = "RunThePaper.Spec.GRPO") -> dict[str, object]:
    return {
        "id": id,
        "family": "grpo",
        "title": "t",
        "module": module,
        "declaration": "grpoLoss",
        "papers": [],
        "tags": [],
    }


def project(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *entries: dict[str, object]) -> Path:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    (tmp_path / "specs.json").write_text(json.dumps(list(entries)), encoding="utf-8")
    return tmp_path / "artifacts"


def lake(seen: list[list[str]], build: int = 0, exe: tuple[int, str, str] | None = None) -> object:
    def run(args: list[str]) -> tuple[int, str, str]:
        seen.append(args)
        if args[0] == "build":
            return build, "built", ""
        return exe or (0, spec().model_dump_json() + "\n", "")

    return run


def test_export_writes_the_artifact_by_its_hash_and_names_it_latest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.export([]) == 0
    assert seen == [["build", "RunThePaper.Spec.GRPO"], ["exe", "rtp_export", "rtp:grpo"]]
    name = f"spec.{hash.hash_of(spec())}.json"
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]
    text = (out / "grpo" / name).read_bytes()
    assert text == (hash.canonical(spec().model_dump(mode="json")) + "\n").encode()
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {"spec": name}
    assert cli.export([]) == 0  # again: byte for byte the same files
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]
    assert (out / "grpo" / name).read_bytes() == text
    (out / "grpo" / "spec.old.json").write_text("an earlier spec\n", encoding="utf-8")
    assert cli.export([]) == 0  # a changed spec replaces the earlier artifact
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]


def test_export_runs_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project(tmp_path, monkeypatch, entry("rtp:a", "RunThePaper.Spec.A"), entry("rtp:grpo"))
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.export(["rtp:grpo"]) == 0
    assert [args[1] for args in seen] == ["RunThePaper.Spec.GRPO", "rtp_export"]


def test_export_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.main(["export", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert seen == []


@pytest.mark.parametrize(
    ("build", "exe", "why"),
    [
        (1, None, "lake build RunThePaper.Spec.GRPO failed"),
        (0, (1, "", "rtp_export: no such module"), "rtp_export rtp:grpo failed"),
        (0, (0, "not json", ""), "is not a valid Spec"),
        (0, (0, "[]", ""), "is not a valid Spec"),
        (
            0,
            (0, json.dumps({**spec().model_dump(mode="json"), "family": "Grpo"}), ""),
            "is not a valid Spec",
        ),
    ],
    ids=["build fails", "exporter fails", "not json", "not an object", "not a spec"],
)
def test_export_writes_nothing_when_a_step_fails(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    build: int,
    exe: tuple[int, str, str] | None,
    why: str,
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], build, exe))
    assert cli.main(["export"]) == 1
    assert why in capsys.readouterr().out
    assert not out.exists()


def printed(*bounds: tuple[str, str]) -> str:
    """What rtp_vectors prints: one suite per line, each with its own enclosure, none for `("")`."""
    out = []
    for lo, hi in bounds:
        v = suite()
        enc = {"loss": {"shape": [], "lo": [lo], "hi": [hi]}} if lo or hi else {}
        v["cases"] = [{"inputs": {"logp": {"shape": [1], "data": ["1/2"]}}, "outputs": enc}]
        out.append(json.dumps(v) + "\n")
    return "".join(out)


def written(lines: str) -> list[tuple[str, contract.Vectors]]:
    """The suites of those lines, by the file name each is written as."""
    read = [contract.Vectors.model_validate_json(line) for line in lines.splitlines()]
    return [(f"vectors.{hash.hash_of(v)}.json", v) for v in read]


def test_vectors_writes_one_suite_per_assignment_and_names_the_default_latest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    lines = printed(("-1/3", "7"), ("0", "1/2"))
    monkeypatch.setattr(cli, "lake", lake(seen, exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    assert seen == [["build", "RunThePaper.Spec.GRPO"], ["exe", "rtp_vectors", "rtp:grpo"]]
    (first, v), (second, _) = written(lines)
    assert sorted(p.name for p in (out / "grpo").iterdir()) == sorted(
        ["latest.json", first, second]
    )
    text = (out / "grpo" / first).read_bytes()
    assert text == (hash.canonical(v.model_dump(mode="json")) + "\n").encode()
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{H}.json",  # the document the suites name, by their own spec hash
        "vectors": first,  # the default assignment, which the executable prints first
    }


def test_vectors_replaces_the_suites_of_an_earlier_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors([]) == 0
    name = written(printed(("0", "1/2")))[0][0]
    before = (out / "grpo" / name).read_bytes()
    assert cli.vectors([]) == 0  # again: byte for byte the same file
    assert (out / "grpo" / name).read_bytes() == before
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "3")), "")))
    assert cli.vectors([]) == 0  # a changed suite replaces the earlier one
    assert [p.name for p in (out / "grpo").glob("vectors.*.json")] == [
        written(printed(("0", "3")))[0][0]
    ]


def test_vectors_keeps_the_suite_a_stored_verdict_of_the_spec_names(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """a variant's suite, which rtp conform wrote, stays; one only another spec's verdict names
    goes"""
    out = project(tmp_path, monkeypatch, entry())
    (out / "grpo" / store.STORE).mkdir(parents=True)
    for name, h in (("kept", H), ("gone", "1" * 64)):
        (out / "grpo" / f"vectors.{name}.json").write_text("a variant's suite\n", encoding="utf-8")
        v = verdict(specHash=h, tolerance={"source": "enclosure", "id": name})
        (out / "grpo" / store.STORE / f"verdict.{name}.json").write_text(json.dumps(v))
    (out / "grpo" / store.STORE / "verdict.bad.json").write_text("not json\n", encoding="utf-8")
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors([]) == 0
    assert sorted(p.name for p in (out / "grpo").glob("vectors.*.json")) == sorted(
        [written(printed(("0", "1/2")))[0][0], "vectors.kept.json"]
    )


def test_exporting_a_spec_removes_the_suites_of_its_earlier_artifact(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors([]) == 0
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0
    assert list((out / "grpo").glob("vectors.*.json")) == []
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{hash.hash_of(spec())}.json"
    }


def test_exporting_an_unchanged_spec_keeps_its_suites(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0
    h = hash.hash_of(spec())
    lines = "".join(
        json.dumps({**json.loads(line), "specHash": h}) + "\n"
        for line in printed(("0", "1/2"), ("0", "3")).splitlines()
    )
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    names = sorted(n for n, _ in written(lines))
    first = written(lines)[0][0]
    (out / "grpo" / "vectors.bad.json").write_text("not json\n", encoding="utf-8")
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0  # the same spec hash: its suites stay, an unreadable one goes
    assert sorted(p.name for p in (out / "grpo").glob("vectors.*.json")) == names
    latest = json.loads((out / "grpo" / "latest.json").read_text())
    assert latest == {"spec": f"spec.{h}.json", "vectors": first}
    (out / "grpo" / "latest.json").write_text("not json\n", encoding="utf-8")
    assert cli.export([]) == 0  # a latest.json with no reading names no suite
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {"spec": f"spec.{h}.json"}
    assert sorted(p.name for p in (out / "grpo").glob("vectors.*.json")) == names


def test_exporting_an_edited_module_removes_the_suites_of_the_earlier_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    s = spec()
    s.lean.source = "a" * 64
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, s.model_dump_json() + "\n", "")))
    assert cli.export([]) == 0
    h = hash.hash_of(s)
    line = json.dumps({**json.loads(printed(("0", "1/2"))), "specHash": h}) + "\n"
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, line, "")))
    assert cli.vectors([]) == 0
    assert len(list((out / "grpo").glob("vectors.*.json"))) == 1
    s.lean.source = "b" * 64  # the same records, another module text
    assert hash.hash_of(s) != h
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, s.model_dump_json() + "\n", "")))
    assert cli.export([]) == 0
    assert list((out / "grpo").glob("vectors.*.json")) == []
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{hash.hash_of(s)}.json"
    }


def test_vectors_prints_the_maximal_width_of_every_suite(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    lines = printed(("-1/3", "7"), ("0", "1/2"), ("", ""))
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    said = capsys.readouterr().out.splitlines()
    assert [line.split(" cases width ")[1] for line in said] == ["22/3", "1/2", "0"]
    assert all("lengthNorm=token lean_interval 1 cases" in line for line in said)


def test_vectors_runs_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project(tmp_path, monkeypatch, entry("rtp:a", "RunThePaper.Spec.A"), entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen, exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors(["rtp:grpo"]) == 0
    assert [args[1] for args in seen] == ["RunThePaper.Spec.GRPO", "rtp_vectors"]


def test_vectors_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.main(["vectors", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert seen == []


@pytest.mark.parametrize(
    ("build", "exe", "why"),
    [
        (1, None, "lake build RunThePaper.Spec.GRPO failed"),
        (0, (1, "", "rtp_vectors: rtp_vectors links no spec"), "rtp_vectors rtp:grpo failed"),
        (0, (0, "not json\n", ""), "is not a valid Vectors"),
        (0, (0, json.dumps({**suite(), "engine": "lean_float"}) + "\n", ""), "not a valid Vectors"),
        (0, (0, "", ""), "printed no suite"),
    ],
    ids=["build fails", "executable fails", "not json", "not a suite", "no line printed"],
)
def test_vectors_writes_nothing_when_a_step_fails(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    build: int,
    exe: tuple[int, str, str] | None,
    why: str,
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], build, exe))
    assert cli.main(["vectors"]) == 1
    assert why in capsys.readouterr().out
    assert not out.exists()


def listed() -> list[dict[str, object]]:
    """The entries of the committed specs.json, as the gate command reads them."""
    entries: list[dict[str, object]] = json.loads((ROOT / "specs.json").read_text(encoding="utf-8"))
    return entries


def copied(tmp_path: Path) -> Path:
    """The committed artifacts of the first spec, in a tree of their own: a bundle that gates."""
    name = str(listed()[0]["id"]).removeprefix("rtp:")
    folder = tmp_path / "artifacts" / name
    shutil.copytree(ROOT / "artifacts" / name, folder)
    return folder


def report(folder: Path) -> store.Report:
    p = next((folder / store.STORE).glob("gate.*.json"))
    return store.Report.model_validate_json(p.read_text(encoding="utf-8"))


def tamper(folder: Path) -> None:
    """One character of the committed spec document: the file no longer names its content."""
    p = next(folder.glob("spec.*.json"))
    p.write_text(p.read_text(encoding="utf-8").replace("Group", "group", 1), encoding="utf-8")


def test_gate_writes_a_report_whose_spec_hash_is_the_spec_s_content_hash(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    assert cli.gate([]) == 0
    named = json.loads((folder / "latest.json").read_text(encoding="utf-8"))["spec"]
    r = report(folder)
    assert r.specHash == named.split(".")[1]
    suites = {p.name for p in folder.glob("vectors.*.json")}
    assert suites  # the committed suites are judged with the spec
    at = ROOT / "artifacts" / folder.name
    held = [*at.glob(f"{store.STORE}/verdict.*.json"), *at.glob("captures/*")]
    runs = {p.relative_to(at).as_posix() for p in held}  # the committed conformance runs
    assert set(r.judged) == {"latest.json", named, *suites, *runs}
    assert r.findings == []


def test_gate_prints_a_repair_hint_for_every_finding(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    tamper(copied(tmp_path))
    assert cli.gate([]) == 1
    lines = capsys.readouterr().out.splitlines()
    heads = [i for i, line in enumerate(lines) if not line.startswith(("  hint: ", "wrote "))]
    for i in heads:
        code = lines[i].removeprefix("report ").split(" ")[0]
        assert lines[i + 1] == f"  hint: {store.hint(code)}"
    assert len(heads) * 2 + 1 == len(lines)  # every finding its hint, and the one report written


def test_gate_fails_on_a_tampered_spec_artifact_with_binding_findings(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    assert cli.main(["gate"]) == 0
    before = report(folder)
    capsys.readouterr()
    tamper(folder)
    assert cli.main(["gate"]) == 1
    assert "binding/content" in capsys.readouterr().out
    r = report(folder)
    assert {f.code for f in r.findings} == {"binding/content", "binding/spec-hash"}
    named = [f.path for f in r.findings if f.code == "binding/spec-hash"]
    at = ROOT / "artifacts" / folder.name
    bound = [*at.glob("vectors.*.json"), *at.glob(f"{store.STORE}/verdict.*.json")]
    assert sorted(named) == sorted(p.relative_to(ROOT).as_posix() for p in bound)
    assert r.inputsHash != before.inputsHash  # the run is bound to what it judged
    assert all(f.path.startswith("artifacts/") and f.hint for f in r.findings)


def test_gate_fails_on_a_latest_document_with_no_canonical_form(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    named = json.loads((folder / "latest.json").read_text(encoding="utf-8"))["spec"]
    for text in ('{"spec":1.5}', f'{{"card":0.5,"spec":"{named}"}}', '{"spec":"\\ud800"}'):
        (folder / "latest.json").write_text(text + "\n", encoding="utf-8", newline="\n")
        assert cli.main(["gate"]) == 1
        assert f"schema/invalid artifacts/{folder.name}/latest.json" in capsys.readouterr().out
        assert {f.code for f in report(folder).findings} >= {"schema/invalid"}


def test_gate_judges_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = project(tmp_path, monkeypatch, *listed(), entry("rtp:a", "RunThePaper.Spec.A"))
    folder = copied(tmp_path)
    assert cli.gate([str(listed()[0]["id"])]) == 0
    assert sorted(p.name for p in out.iterdir()) == [folder.name]  # rtp:a was not judged
    assert cli.gate([]) == 1  # rtp:a has no artifacts folder
    assert {f.code for f in report(out / "a").findings} == {"schema/missing"}


def test_gate_reports_the_corpus_without_failing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    copied(tmp_path)
    assert cli.gate([]) == 0
    out = capsys.readouterr().out
    assert "report corpus/missing specs.json: no spec covers" in out


def test_gate_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    out = project(tmp_path, monkeypatch, *listed())
    assert cli.main(["gate", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert not out.exists()


def test_lake_runs_in_the_lean_folder(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    calls: list[tuple[list[str], Path]] = []

    def run(cmd: list[str], **kw: object) -> subprocess.CompletedProcess[str]:
        calls.append((cmd, Path(str(kw["cwd"]))))
        return subprocess.CompletedProcess(cmd, 3, "out", "err")

    monkeypatch.setattr(subprocess, "run", run)
    assert cli.lake(["build", "M"]) == (3, "out", "err")
    assert calls == [(["lake", "build", "M"], tmp_path / "lean")]


def test_specs_json_is_valid() -> None:
    contract.specs((cli.ROOT / "specs.json").read_text(encoding="utf-8"))


def test_the_exporter_writes_the_contract_s_schema_version() -> None:
    text = (cli.ROOT / "lean/RunThePaper/Artifact/Export.lean").read_text(encoding="utf-8")
    assert f'def schemaVersion : String := "{contract.SCHEMA_VERSION}"' in text


def test_the_lean_package_has_the_project_s_version() -> None:
    project = tomllib.loads((cli.ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    lake = tomllib.loads((cli.ROOT / "lean/lakefile.toml").read_text(encoding="utf-8"))
    assert lake["version"] == project["project"]["version"]


def contained() -> bool:
    """whether this machine makes the sandbox's namespaces, which some kernels refuse"""
    jail = shutil.which("unshare") if sys.platform == "linux" else None
    if jail is None:
        return False
    p = subprocess.run([jail, *cli.UNSHARE, "true"], capture_output=True, check=False)
    return p.returncode == 0


def refused(script: Path) -> bool:
    """off linux, where the namespaces cannot be made, the sandbox refuses, which a test of a real
    child asserts instead; on linux the namespaces must be made"""
    if contained():
        return False
    assert sys.platform != "linux", "the sandbox's namespaces cannot be made on linux"
    with pytest.raises(OSError, match="the sandbox"):
        cli.sandbox(script, "")
    return True


def test_sandbox_runs_isolated_in_a_fresh_folder_with_a_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    script = tmp_path / "s.py"
    script.write_text(
        "import ctypes, json, os, sys\n"
        "open('own', 'w').write('a file of its own')\n"
        "c = ctypes.CDLL(None, use_errno=True)\n"
        "c.syscall.argtypes = [ctypes.c_long] * 2 + [ctypes.c_char_p, ctypes.c_long] * 2\n"
        "c.mount.argtypes = [ctypes.c_char_p] * 3 + [ctypes.c_ulong, ctypes.c_char_p]\n"
        "rw = bytes(8) + (1).to_bytes(8, sys.byteorder) + bytes(16)  # rdonly cleared\n"
        "undone = [c.syscall(442, -100, b'/', 0x8000, rw, 32) or 0, ctypes.get_errno()]\n"
        "undone += [c.mount(b'', b'/', b'', 32 | 4096, None) or 0, ctypes.get_errno()]  # rw\n"
        "doc = {'cwd': os.getcwd(), 'files': os.listdir('.'), 'env': dict(os.environ),\n"
        "       'isolated': sys.flags.isolated, 'stdin': sys.stdin.read(), 'undone': undone}\n"
        "os.write(int(sys.argv[1]), json.dumps(doc).encode())\n"
        "print('printed')\n"
        "print('said', file=sys.stderr)\n"
        "sys.exit(3)\n",
        encoding="utf-8",
    )
    monkeypatch.setenv("RTP_SECRET", "not for the child")
    if refused(script):
        return
    code, out, log = cli.sandbox(script, "the request")
    doc = json.loads(out)
    assert (code, sorted(log.splitlines()), doc["files"], doc["isolated"]) == (
        3,
        ["printed", "said"],
        ["own"],
        1,
    )
    assert doc["stdin"] == "the request"
    assert doc["undone"] == [-1, errno.EPERM] * 2  # the mounts stay read-only, locked
    assert Path(doc["cwd"]) != tmp_path
    assert not Path(doc["cwd"]).exists()  # the folder goes with the child
    env = {k: v for k, v in doc["env"].items() if k != "LC_CTYPE"}  # python sets it itself
    assert env == {"HOME": doc["cwd"], "TMPDIR": doc["cwd"]}
    slow = tmp_path / "slow.py"
    slow.write_text("import time\ntime.sleep(60)\n", encoding="utf-8")
    assert cli.sandbox(slow, "", timeout=0.5) == (None, "", "no result within 0.5 s")


def test_a_process_the_child_starts_has_no_network_and_dies_with_it(tmp_path: Path) -> None:
    script = tmp_path / "s.py"
    script.write_text(
        "import _posixsubprocess, errno, os, socket, subprocess, sys, time\n"
        "assert subprocess._fork_exec is _posixsubprocess.fork_exec  # no audit event\n"
        "net = 'import socket; print(socket.if_nameindex())'\n"
        "seen = subprocess.run([sys.executable, '-I', '-c', net], capture_output=True, text=True)\n"
        "try:\n"
        "    socket.create_connection(('192.0.2.1', 9), timeout=1)\n"
        "except OSError as e:\n"
        "    seen.stdout += errno.errorcode[e.errno]\n"
        "late = 'import time; time.sleep(30)'  # holds the log open while it lives\n"
        "subprocess.Popen([sys.executable, '-I', '-c', late], start_new_session=True)\n"
        "os.write(int(sys.argv[1]), seen.stdout.encode())\n"
        "time.sleep(float(sys.stdin.read()))\n",
        encoding="utf-8",
    )
    if refused(script):
        return
    began = time.monotonic()
    code, out, _ = cli.sandbox(script, "0", timeout=20)
    assert (code, out) == (0, "[(1, 'lo')]\nENETUNREACH")  # a loopback alone, and down
    assert cli.sandbox(script, "60", timeout=1.5) == (None, "", "no result within 1.5 s")
    assert time.monotonic() - began < 15  # its own session died with the namespace both times


PROBE = """
import errno, json, os, socket, sys
seen = {}
for p in PLACES + [os.environ["HOME"]]:
    try:
        os.makedirs(p, exist_ok=True)
        open(os.path.join(p, "rtp-probe"), "w").close()
        seen[p] = "wrote"
    except OSError as e:
        seen[p] = errno.errorcode.get(e.errno, type(e).__name__)
try:
    socket.create_connection(("192.0.2.1", 9), timeout=1)
    seen["socket"] = "opened"
except OSError as e:
    seen["socket"] = errno.errorcode.get(e.errno, type(e).__name__)
print("forged by print")
os.write(1, FORGED.encode())
print("probe", json.dumps(seen), file=sys.stderr)


def f(a, b, scale=2):
    return a + b
"""


def test_the_sandbox_keeps_the_target_out_of_the_repository_and_off_stdout(
    tmp_path: Path,
) -> None:
    """The capture child in the sandbox, with the stand-in torch of its own tests, so that no
    library is needed; the probe is the target it loads."""
    places = [ROOT, ROOT / "lean/.lake/build", ROOT / "artifacts", ROOT.parent, Path.home()]
    places.append(tmp_path / "elsewhere")  # any folder of the user outside the repository
    forged = json.dumps({"graphs": []}) + "\n"
    probe = f"PLACES = {[str(p) for p in places]!r}\nFORGED = {forged!r}\n{PROBE}"
    req = child_request(tmp_path, probe)
    wrap = tmp_path / "wrap.py"
    wrap.write_text(
        "import runpy, sys\n"
        "from pathlib import Path\n"
        f"sys.path.insert(0, {str(ROOT / 'src')!r})\n"
        "from rtp.capture.child_test import standin\n"
        f"sys.modules['torch'] = standin(Path({req['file']!r}), [])\n"
        f"runpy.run_path({child.__file__!r}, run_name='__main__')\n",
        encoding="utf-8",
    )
    if refused(wrap):
        assert not [p for p in places if (p / "rtp-probe").exists()]  # the target never ran
        return
    code, out, log = cli.sandbox(wrap, json.dumps(req), keep=[ROOT / "src"])  # the stand-in
    assert code == 0, log
    assert forged in log  # written to its stdout, and only logged
    assert "forged by print\n" in log
    (said,) = [line for line in log.splitlines() if line.startswith("probe ")]
    seen = json.loads(said.removeprefix("probe "))
    (home,) = set(seen) - {str(p) for p in places} - {"socket"}  # its own, the one writable
    assert seen == {**{str(p): "EROFS" for p in places}, home: "wrote", "socket": "PermissionError"}
    assert not [p for p in places if (p / "rtp-probe").exists()]
    assert not (tmp_path / "elsewhere").exists()
    result = json.loads(out)
    assert out != forged
    assert [g["shapes"] for g in result["graphs"]] == [{"x": [1], "y": [1]}, {"x": [2], "y": [2]}]
    names = [n["name"] for n in result["graphs"][0]["nodes"]]
    assert names == ["args_0", "args_1", "c", "add", "g", "output"]  # the real export's nodes


MASKS = """
import ctypes, errno, json, os, sys
c = ctypes.CDLL(None, use_errno=True)
c.connect.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
fd, at = c.socket(1, 1, 0), SOCK.encode()  # unix, stream: libc, no audit event
addr = (1).to_bytes(2, sys.byteorder) + at + bytes(108 - len(at))
seen = {"connect": [c.connect(fd, addr, len(addr)), errno.errorcode[ctypes.get_errno()]]}
for p in (SECRET, PRIVATE, HOME, *ANSWERS):
    try:
        seen[p] = sorted(os.listdir(p)) if os.path.isdir(p) else open(p).read()
    except OSError as e:
        seen[p] = errno.errorcode[e.errno]
os.write(int(sys.argv[1]), json.dumps(seen).encode())
"""


def test_the_sandbox_masks_host_sockets_the_home_private_and_the_answers(
    tmp_path: Path, tmp_path_factory: pytest.TempPathFactory
) -> None:
    """a socket the user listens on, a file of the user outside the repository, the home,
    `private/` and every copy of the committed suites' expected outputs, its suites, fixtures,
    checks and history, are out of the target's reach, whatever it calls through libc, and so
    when the target's folder is the repository's root"""
    host = tmp_path_factory.mktemp("host")
    (host / "secret").write_text("a token", encoding="utf-8")
    places = {"SOCK": host / "s", "SECRET": host / "secret", "PRIVATE": ROOT / "private"}
    places["HOME"] = Path.home()
    answers = [
        ROOT / "artifacts" / "grpo" / "latest.json",
        ROOT / "schema" / "fixtures" / "verdicts" / "latest.json",
        ROOT / "lean" / "RunThePaper" / "Checks" / "Conform.lean",
    ]
    answers += [ROOT / ".git" / "HEAD"] if (ROOT / ".git").is_dir() else []  # not a worktree
    script = tmp_path / "s.py"
    head = "".join(f"{k} = {str(p)!r}\n" for k, p in places.items())
    script.write_text(head + f"ANSWERS = {[str(p) for p in answers]!r}\n" + MASKS, encoding="utf-8")
    if refused(script):
        return
    if sys.platform != "win32":  # no unix socket there, and refused above
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.bind(str(host / "s"))
        sock.listen()
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as reach:
            reach.connect(str(host / "s"))  # reachable outside
        with sock:
            code, out, log = cli.sandbox(script, "", timeout=20)
            top, at_root, log_root = cli.sandbox(script, "", timeout=20, keep=[ROOT])
        assert code == 0, log
        assert top == 0, log_root
        seen = json.loads(out)
        assert seen["connect"] == [-1, "ENOENT"]
        assert seen[str(host / "secret")] == "ENOENT"
        assert seen[str(ROOT / "private")] in ([], "ENOENT")  # masked, or none
        assert all(p.is_file() for p in answers)  # there outside
        assert [seen[str(p)] for p in answers] == ["ENOENT"] * len(answers)
        bound = [Path(os.path.realpath(p)) for p in (sys.prefix, sys.base_prefix)]
        home = Path(os.path.realpath(Path.home()))
        ways = {p.relative_to(home).parts[0] for p in bound if p.is_relative_to(home)}
        listed = seen[str(Path.home())]  # the way to what is bound back, nothing else
        assert listed == "ENOENT" or set(listed) <= ways
        rooted = json.loads(at_root)  # a target at the root: the repository bound, masked in part
        assert rooted[str(ROOT / "private")] in ([], "ENOENT")
        assert [rooted[str(p)] for p in answers] == ["ENOENT"] * len(answers)


TERMINAL = """
import errno, fcntl, json, os, sys, termios
seen, fds = {}, [0, 1, 2]
try:
    fd = os.open("/dev/tty", os.O_RDWR)
    os.write(fd, b"written from the sandbox\\n")
    seen["tty"], fds = "opened", [*fds, fd]
except OSError as e:
    seen["tty"] = errno.errorcode[e.errno]
try:
    seen["pts"] = sorted(os.listdir("/dev/pts"))
except OSError as e:
    seen["pts"] = errno.errorcode[e.errno]
seen["sti"] = []
for fd in fds:
    try:
        fcntl.ioctl(fd, termios.TIOCSTI, b"#")
        seen["sti"].append("typed")
    except OSError as e:
        seen["sti"].append(errno.errorcode[e.errno])
os.write(int(sys.argv[1]), json.dumps(seen).encode())
"""
HELD = """
import fcntl, json, os, sys, termios
from pathlib import Path
sys.path.insert(0, SRC)
from rtp import cli
fcntl.ioctl(0, termios.TIOCSCTTY, 0)  # the pty, its terminal
os.close(os.open("/dev/tty", os.O_RDWR))  # reached here
print(json.dumps(cli.sandbox(Path(SCRIPT), "", timeout=20)))
"""


def test_the_sandboxed_target_has_no_controlling_terminal(tmp_path: Path) -> None:
    """run from a process whose terminal is a pty, as from a user's shell, the target opens no
    terminal, sees none, and types nothing into one"""
    script = tmp_path / "s.py"
    script.write_text(TERMINAL, encoding="utf-8")
    if refused(script):
        return
    if sys.platform != "win32":  # no pty there, and refused above
        master, slave = os.openpty()
        head = f"SRC = {str(ROOT / 'src')!r}\nSCRIPT = {str(script)!r}\n"
        try:
            p = subprocess.run(
                [sys.executable, "-c", head + HELD],
                stdin=slave,
                capture_output=True,
                text=True,
                start_new_session=True,
                timeout=60,
                check=False,
            )
            assert p.returncode == 0, p.stderr
            code, out, log = json.loads(p.stdout)
            assert code == 0, log
            assert json.loads(out) == {"tty": "ENXIO", "pts": [], "sti": ["ENOTTY"] * 3}
            os.set_blocking(master, False)
            with pytest.raises(BlockingIOError):
                os.read(master, 1024)  # nothing written, nothing typed and echoed
        finally:
            os.close(slave)
            os.close(master)


def test_sandbox_runs_nothing_where_it_cannot_contain_the_child(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    script = tmp_path / "s.py"
    script.write_text(f"open({str(tmp_path / 'ran')!r}, 'w')\n", encoding="utf-8")
    monkeypatch.setattr(sys, "platform", "win32")
    want = "the sandbox needs Linux namespaces and unshare, which win32 lacks"
    with pytest.raises(OSError, match=want):
        cli.sandbox(script, "")
    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(shutil, "which", lambda _: None)
    want = "the sandbox needs Linux namespaces and unshare, which linux lacks"
    with pytest.raises(OSError, match=want):
        cli.sandbox(script, "")
    assert not (tmp_path / "ran").exists()


class Jailed:
    """a child under unshare that answers, or outlives its timeout until killed"""

    def __init__(self, cmd: list[str], late: bool) -> None:
        self.cmd, self.late, self.returncode = cmd, late, 4

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_: object) -> None:
        return None

    def communicate(self, request: str = "", timeout: float | None = None) -> tuple[str, None]:
        if self.late:
            raise subprocess.TimeoutExpired(self.cmd, timeout or 0)
        return request, None

    def kill(self) -> None:
        self.late = False


def test_sandbox_starts_the_child_under_unshare_on_every_platform(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    started: list[tuple[list[str], dict[str, Any]]] = []
    late, said = [False], [b"contained\nthe result"]

    def popen(cmd: list[str], **kw: Any) -> Jailed:
        started.append((cmd, kw))
        os.write(kw["pass_fds"][0], said[0])  # what the jail and the child write on the pipe
        return Jailed(cmd, late[0])

    monkeypatch.setattr(sys, "platform", "linux")
    monkeypatch.setattr(shutil, "which", lambda _: "/bin/unshare")
    monkeypatch.setattr(subprocess, "Popen", popen)
    script = tmp_path / "s.py"
    assert cli.sandbox(script, "the request") == (4, "the result", "the request")
    flags = ["--user", "--map-root-user", "--mount", "--net", "--pid", "--fork", "--kill-child"]
    flags.append("--mount-proc")
    cmd, kw = started[0]
    (w,) = kw["pass_fds"]
    assert cmd == [
        "/bin/unshare",
        *flags,
        sys.executable,
        "-I",
        "-c",
        cli.JAIL,
        cmd[13],
        str(script),
        str(w),
    ]
    masked, kept, links, hidden = json.loads(cmd[13])
    assert masked == [*cli.MASKED, str(Path.home())]
    assert {f"/{p}" for p in ("run", "tmp", "dev/shm", "mnt", "home")} <= set(masked)  # sockets
    assert {os.path.realpath(p) for p in (sys.base_prefix, tmp_path)} <= set(kept)
    assert os.path.realpath(cli.ROOT) not in kept  # its fixtures, checks and history hold answers
    assert links == cli.chain(Path(sys.executable).absolute())
    held = ["private", "artifacts", "schema", "lean", ".git"]
    assert hidden == [str(cli.ROOT / p) for p in held]
    assert kw["env"] == {"HOME": kw["cwd"], "TMPDIR": kw["cwd"]}
    assert kw["stderr"] is subprocess.STDOUT  # one log, never the result
    assert not Path(str(kw["cwd"])).exists()  # the folder goes with the child
    late[0] = True
    assert cli.sandbox(script, "", timeout=0.5) == (None, "", "no result within 0.5 s")
    late[0], said[0] = False, b""  # the jail did not finish: the child never ran
    with pytest.raises(OSError, match="the sandbox cannot contain the child: the request"):
        cli.sandbox(script, "the request")
    assert len(started) == 3


def test_chain_follows_each_link_on_the_path_on_every_platform(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    usr = tmp_path / "usr" / "python3"
    links = {str(tmp_path / "bin"): "venv/bin", str(tmp_path / "venv" / "bin" / "python"): str(usr)}
    monkeypatch.setattr(Path, "is_symlink", lambda p: str(p) in links)
    monkeypatch.setattr(Path, "readlink", lambda p: Path(links[str(p)]))
    assert cli.chain(tmp_path / "bin" / "python") == [
        [str(tmp_path / "bin"), "venv/bin".replace("/", os.sep)],  # a folder, relative
        [str(tmp_path / "venv" / "bin" / "python"), str(usr)],  # the file, absolute
    ]
    assert cli.chain(usr) == []


def case(shape: list[int], judged: bool = True, datum: str = "1/2") -> dict[str, object]:
    out = {"loss": {"shape": [], "lo": ["0"], "hi": ["1"]}} if judged else {}
    return {"inputs": {"logp": {"shape": shape, "data": [datum] * shape[0]}}, "outputs": out}


def stored(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *cases: dict[str, object]) -> Path:
    """a project whose spec has a default suite of these cases, a target file, torch and lake"""
    out = project(tmp_path, monkeypatch, entry())
    s = spec()
    v = contract.Vectors.model_validate(
        {**suite(), "specHash": hash.hash_of(s), "cases": list(cases) or [case([1])]}
    )
    folder = out / "grpo"
    folder.mkdir(parents=True)
    for doc, kind in ((s, "spec"), (v, "vectors")):
        text = hash.canonical(doc.model_dump(mode="json")) + "\n"
        (folder / f"{kind}.{hash.hash_of(doc)}.json").write_text(text, encoding="utf-8")
    latest(folder, spec=f"spec.{hash.hash_of(s)}.json", vectors=f"vectors.{hash.hash_of(v)}.json")
    (tmp_path / "t.py").write_text("def f(logp):\n    return logp.exp()\n", encoding="utf-8")
    monkeypatch.setattr(metadata, "version", lambda _: "2.14.1")
    monkeypatch.setattr(cli, "lake", lambda _: (0, "the adapter\n", ""))
    return folder


def latest(folder: Path, **names: str) -> None:
    """`latest.json` with these names changed"""
    p = folder / "latest.json"
    doc = {**(json.loads(p.read_text(encoding="utf-8")) if p.exists() else {}), **names}
    p.write_text(json.dumps({k: v for k, v in doc.items() if v}), encoding="utf-8")


def exported(req: dict[str, Any]) -> str:
    """what the child writes for a request: per shape, the port and its exp"""
    graphs = []
    for g in req["graphs"]:
        shape = tuple(g["logp"]["shape"])
        nodes = [
            port("logp", shape),
            op("e", "aten.exp.default", ref("logp"), shape=shape, kind={"kind": "exp"}),
            output("e"),
        ]
        graphs.append({"shapes": {"logp": list(shape)}, "nodes": nodes})
    return json.dumps({"graphs": graphs})


Answer = tuple[int | None, str, str]


def sandbox(seen: list[dict[str, Any]], answer: Answer | None = None) -> Callable[..., Answer]:
    """the sandbox of a capture: what the child was given, and the child's answer"""

    def run(script: Path, request: str, keep: list[Path]) -> Answer:
        req = json.loads(request)
        assert keep == [Path(req["adapter"]).parent, Path(req["file"]).parent]  # never the root
        req["script"], req["adapter text"] = script, Path(req["adapter"]).read_text()
        req["target text"] = Path(req["file"]).read_text(encoding="utf-8")
        seen.append(req)
        return answer or (0, exported(req), "")

    return run


def captured(folder: Path) -> graph.Capture:
    (p,) = (folder / "captures").glob("capture.*.json")
    c = graph.Capture.model_validate_json(p.read_text(encoding="utf-8"))
    assert p.name == f"capture.{hash.hash_of(c)}.json"
    return c


def test_capture_writes_a_capture_of_the_default_suite_s_shapes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    seen: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(seen))
    assert cli.main(["capture", "rtp:grpo", "t.py::f"]) == 0
    c = captured(folder)
    digest = hashlib.sha256((tmp_path / "t.py").read_bytes()).hexdigest()
    assert c.target == contract.Target(
        repository="t.py", commit=f"sha256:{digest}", entry="f", framework="torch", version="2.14.1"
    )
    v = next(folder.glob("vectors.*.json")).name
    assert (c.specHash, f"vectors.{c.vectorsHash}.json") == (hash.hash_of(spec()), v)
    assert (c.format, c.lowered, c.ports, c.rejection) == ("binary64", [], {"logp": "logp"}, None)
    assert c.graphs is not None
    assert [[n.kind for n in g.nodes] for g in c.graphs] == [["input", "exp"]]
    (req,) = seen
    assert req["script"] == Path(child.__file__)
    assert (req["file"], req["root"]) == (str(tmp_path / "t.py"), str(tmp_path))
    assert (req["function"], req["ports"], req["lower"]) == ("f", {"logp": "logp"}, [])
    assert req["adapter text"] == "the adapter\n"
    assert req["graphs"] == [{"logp": {"shape": [1], "data": ["1/2"]}}]
    name = f"capture.{hash.hash_of(c)}.json"
    assert capsys.readouterr().out == f"wrote artifacts/grpo/captures/{name}\n"


def test_one_graph_is_captured_per_shape_of_the_suite(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    cases = [case([1]), case([2]), case([1], datum="3"), case([3], judged=False)]
    folder = stored(tmp_path, monkeypatch, *cases)
    seen: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(seen))
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 0
    assert seen[0]["graphs"] == [  # the first judged case of each shape, an unjudged one none
        {"logp": {"shape": [1], "data": ["1/2"]}},
        {"logp": {"shape": [2], "data": ["1/2", "1/2"]}},
    ]
    graphs = captured(folder).graphs
    assert graphs is not None
    assert [g.shapes for g in graphs] == [{"logp": [1]}, {"logp": [2]}]


def test_capture_refuses_a_spec_without_a_suite(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    latest(folder, vectors="")
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 1
    assert "rtp:grpo has no exported spec with a default suite" in capsys.readouterr().out
    assert not (folder / "captures").exists()


def renamed(folder: Path) -> None:
    """the suite under a name that is not its hash"""
    next(folder.glob("vectors.*.json")).rename(folder / "vectors.other.json")
    latest(folder, vectors="vectors.other.json")


def rebound(folder: Path) -> None:
    """a suite of another spec, under its own hash"""
    v = contract.Vectors.model_validate_json(next(folder.glob("vectors.*.json")).read_text())
    v.specHash = H
    (folder / f"vectors.{hash.hash_of(v)}.json").write_text(v.model_dump_json(), encoding="utf-8")
    latest(folder, vectors=f"vectors.{hash.hash_of(v)}.json")


@pytest.mark.parametrize(
    ("change", "why"),
    [(renamed, "vectors.other.json does not name its content"), (rebound, "names another spec")],
    ids=["a suite not named by its hash", "a suite of another spec"],
)
def test_capture_refuses_a_suite_that_does_not_bind_the_spec(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    change: Callable[[Path], None],
    why: str,
) -> None:
    folder = stored(tmp_path, monkeypatch)
    change(folder)
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 1
    assert why in capsys.readouterr().out


def test_capture_records_a_timeout_as_the_reason(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    unfinished(tmp_path, monkeypatch, capsys, (None, "", "no result within 300 s"))


def test_capture_records_a_crashed_child_as_the_reason(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    answer = (-11, "", "loaded\nsegfault\n")
    unfinished(tmp_path, monkeypatch, capsys, answer, "the child exited -11: loaded\nsegfault")


def unfinished(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    answer: Answer,
    why: str = "no result within 300 s",
) -> None:
    """a child that gives no result: the capture is its rejection"""
    folder = stored(tmp_path, monkeypatch)
    monkeypatch.setattr(cli, "sandbox", sandbox([], answer))
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 0
    c = captured(folder)
    assert c.graphs is None
    assert c.rejection == graph.Rejection(operator="sandbox", source="", reason=why)
    assert capsys.readouterr().out.startswith(f"rtp capture: rejected sandbox at f: {why}\n")


def test_capture_names_the_capture_group_when_torch_is_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)

    def version(name: str) -> str:
        raise metadata.PackageNotFoundError(name)

    monkeypatch.setattr(metadata, "version", version)
    assert cli.main(["capture", "rtp:grpo", "t.py::f"]) == 1
    assert "torch is not installed; run uv sync --group capture" in capsys.readouterr().out
    assert not (folder / "captures").exists()


def test_capture_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    assert cli.main(["capture", "rtp:nope", "t.py::f"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out


def test_capture_refuses_an_unknown_port_and_a_target_it_cannot_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    assert cli.capture("rtp:grpo", "t.py::f", {"nope": "x"}, "binary64", []) == 2
    assert "rtp:grpo has no port nope" in capsys.readouterr().out
    assert cli.capture("rtp:grpo", "t.py", {}, "binary64", []) == 2
    assert "a target is <file.py>::<function>" in capsys.readouterr().out


@pytest.mark.parametrize(
    "args",
    [
        [],
        ["rtp:grpo"],
        ["rtp:grpo", "t.py::f", "x"],
        ["rtp:grpo", "t.py::f", "--format", "exact"],
        ["rtp:grpo", "t.py::f", "--lower", "exp"],
        ["rtp:grpo", "t.py::f", "--ports", "logp"],
        ["rtp:grpo", "t.py::f", "--ports", "=x"],
        ["rtp:grpo", "t.py::f", "--format"],
    ],
)
def test_capture_prints_its_usage_for_arguments_it_does_not_take(
    capsys: pytest.CaptureFixture[str], args: list[str]
) -> None:
    assert cli.main(["capture", *args]) == 2
    assert capsys.readouterr().out == cli.CAPTURE + "\n"


def test_capture_takes_ports_a_format_and_the_lowering(monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[tuple[object, ...]] = []

    def run(*a: object) -> int:
        seen.append(a)
        return 0

    monkeypatch.setattr(cli, "capture", run)
    args = ["--ports", "logp=lp,mask=m", "--format", "binary32", "--lower", "log_softmax"]
    assert cli.main(["capture", "rtp:grpo", "t.py::f", *args]) == 0
    assert cli.main(["capture", "rtp:grpo", "t.py::f"]) == 0
    assert seen == [
        ("rtp:grpo", "t.py::f", {"logp": "lp", "mask": "m"}, "binary32", ["log_softmax"]),
        ("rtp:grpo", "t.py::f", {}, "binary64", []),
    ]


def git(cwd: Path, *args: str) -> str:
    p = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, check=True)
    return p.stdout.strip()


def test_capture_clones_a_repository_target_at_its_commit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "project").mkdir()
    folder = stored(tmp_path / "project", monkeypatch)
    repo = tmp_path / "repo"
    (repo / "pkg").mkdir(parents=True)
    (repo / "pkg" / "m.py").write_text("def f(logp):\n    return logp\n", encoding="utf-8")
    git(repo, "init", "--quiet")
    git(repo, "add", ".")
    git(repo, "-c", "user.name=t", "-c", "user.email=t@example.org", "commit", "--quiet", "-m", "m")
    commit = git(repo, "rev-parse", "HEAD")
    (repo / "pkg" / "m.py").write_text("def f(logp):\n    return -logp\n", encoding="utf-8")
    seen: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(seen))
    assert cli.capture("rtp:grpo", f"{repo}@{commit}::pkg.m:f", {}, "binary64", []) == 0
    (req,) = seen
    assert Path(req["file"]) == Path(req["root"]) / "pkg" / "m.py"
    assert req["target text"] == "def f(logp):\n    return logp\n"  # the commit, not the tree
    assert not Path(req["root"]).exists()  # the clone goes with the capture
    t = captured(folder).target
    assert (t.repository, t.commit, t.entry) == (str(repo), commit, "pkg.m:f")
    capsys.readouterr()
    assert cli.capture("rtp:grpo", f"{repo}@{'0' * 40}::pkg.m:f", {}, "binary64", []) == 1
    assert f"cannot check out {repo} at {'0' * 40}" in capsys.readouterr().out


def test_capture_fails_on_an_adapter_or_a_child_result_that_does_not_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    monkeypatch.setattr(cli, "lake", lambda _: (1, "", "no executable"))
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 1
    assert "rtp_conform adapter failed\nno executable" in capsys.readouterr().out
    monkeypatch.setattr(cli, "lake", lambda _: (0, "the adapter\n", ""))
    for out in ("not json", json.dumps({"graphs": [{"shapes": {}}]}), json.dumps({"graphs": []})):
        monkeypatch.setattr(cli, "sandbox", sandbox([], (0, out, "")))
        assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 1
        assert "the child's result is no capture" in capsys.readouterr().out
    assert not (folder / "captures").exists()


PROVED = {"source": "proved_bound", "id": "RunThePaper.Conform.Ieee.eval_contains"}
VARIANT = contract.Vectors.model_validate(
    {**suite(), "assignment": {"rtp:grpo:v:lengthNorm": "sequence"}}
)
SUITE = (0, hash.canonical(VARIANT.model_dump(mode="json")) + "\n", "")
OWN = {"source": "enclosure", "id": hash.hash_of(VARIANT)}  # the variant's own suite
Printed = Callable[[str], tuple[int, str, str]]


def judge(
    seen: list[list[str]], printed: Printed, build: int = 0, vectors: Printed = lambda _: SUITE
) -> Callable[..., Answer]:
    """lake for conform: the adapter, the build, a variant's suite, and rtp_conform on the
    record it is given"""

    def run(args: list[str]) -> tuple[int, str, str]:
        seen.append(args)
        if args[:2] == ["exe", "rtp_vectors"]:
            return vectors(args[3])
        if args == ["exe", "rtp_conform", "adapter"]:
            return 0, "the adapter\n", ""
        if args[0] == "build":
            return build, "built", "no module"
        (cli.ROOT / "lean").mkdir(exist_ok=True)  # where lake runs
        text = (cli.ROOT / "lean" / args[3]).read_text(encoding="utf-8")
        return printed(hash.sha256(text.removesuffix("\n")))

    return run


def verdicts(*over: dict[str, object]) -> Printed:
    """what rtp_conform prints: one verdict per line, each over the record it was given"""

    def out(h: str) -> tuple[int, str, str]:
        lines = [json.dumps(verdict(**{"inputsHash": h, "captureHash": h, **o})) for o in over]
        return 0, "".join(line + "\n" for line in lines), ""

    return out


def stored_verdicts(folder: Path) -> dict[str, contract.Verdict]:
    out = {}
    for p in sorted((folder / store.STORE).glob("verdict.*.json")):
        text = p.read_text(encoding="utf-8")
        out[p.name] = contract.Verdict.model_validate_json(text)
        assert text == hash.canonical(out[p.name].model_dump(mode="json")) + "\n"
    return out


def test_conform_writes_every_verdict_rtp_conform_prints_by_its_hash(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    where = {"node": 1, "clause": "rtp:grpo:c1", "code": "aten.exp.default at t.py:2"}
    unplaced = {"node": 2, "code": "aten.sub.Tensor at t.py:3"}
    printed = verdicts(
        {"outcome": "structural", "tolerance": PROVED, "localization": where},
        {"outcome": "structural", "tolerance": PROVED, "localization": unplaced},
        {
            "outcome": "variant",
            "assignment": {"rtp:grpo:v:lengthNorm": "sequence"},
            "tolerance": OWN,
        },
        {"outcome": "unsupported", "tolerance": None, "reason": "a kind is not evaluated"},
        {},
    )
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", judge(seen, printed))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.main(["conform", "rtp:grpo", "t.py::f"]) == 0
    c = captured(folder)
    at = f"../artifacts/grpo/captures/capture.{hash.hash_of(c)}.json"
    assert seen == [
        ["exe", "rtp_conform", "adapter"],
        ["build", "RunThePaper.Spec.GRPO"],
        ["exe", "rtp_conform", "rtp:grpo", at],
        ["exe", "rtp_vectors", "rtp:grpo", "lengthNorm=sequence"],
    ]
    written = folder / f"vectors.{hash.hash_of(VARIANT)}.json"
    assert written.read_text(encoding="utf-8") == SUITE[1]
    vs = stored_verdicts(folder)
    assert sorted(vs) == sorted(f"verdict.{hash.hash_of(v)}.json" for v in vs.values())
    assert {v.outcome for v in vs.values()} == {
        "structural",
        "variant",
        "unsupported",
        "consistent",
    }
    assert all(v.inputsHash == hash.hash_of(c) for v in vs.values())
    out = capsys.readouterr().out.splitlines()
    assert out[0] == f"wrote {at.removeprefix('../')}"
    assert out[1] == f"wrote artifacts/grpo/vectors.{hash.hash_of(VARIANT)}.json"
    said = {line.split(" ", 2)[2] for line in out[2:]}
    assert said == {
        "white structural at rtp:grpo:c1 node 1: aten.exp.default at t.py:2",
        "white structural at node 2: aten.sub.Tensor at t.py:3",
        "white variant lengthNorm=sequence",
        "white unsupported: a kind is not evaluated",
        "white consistent",
    }
    before = {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()}
    monkeypatch.setattr(cli, "lake", judge([], lambda _h: (1, "", "the suite moved")))
    assert cli.conform("rtp:grpo", "t.py::f", {}, "binary64", [], False) == 1
    after = {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()}
    assert after == before  # the capture an earlier run wrote stays


@pytest.mark.parametrize(
    ("answer", "why"),
    [
        ((1, "", "no suite"), "rtp_vectors rtp:grpo lengthNorm=sequence failed\nno suite"),
        ((0, "not json\n", ""), "the suite of lengthNorm=sequence is not a valid Vectors"),
        (
            (0, hash.canonical(suite()) + "\n", ""),
            "the suite of lengthNorm=sequence is not the suite the verdict names",
        ),
    ],
)
def test_conform_writes_nothing_without_the_suite_of_a_variant_it_reports(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    answer: tuple[int, str, str],
    why: str,
) -> None:
    folder = stored(tmp_path, monkeypatch)
    printed = verdicts(
        {
            "outcome": "variant",
            "assignment": {"rtp:grpo:v:lengthNorm": "sequence"},
            "tolerance": OWN,
        }
    )
    monkeypatch.setattr(cli, "lake", judge([], printed, vectors=lambda _: answer))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.main(["conform", "rtp:grpo", "t.py::f"]) == 1
    assert why in capsys.readouterr().out
    assert not list((folder / "captures").glob("*"))  # the record goes again
    assert not (folder / store.STORE).exists()
    assert len(list(folder.glob("vectors.*.json"))) == 1  # the default suite alone


def runner_sandbox(
    seen: list[dict[str, Any]], answer: Answer | None = None
) -> Callable[..., Answer]:
    """the sandbox of a run: what the child was given, and one value per case"""

    def run(script: Path, request: str, keep: list[Path]) -> Answer:
        req = json.loads(request)
        seen.append({**req, "script": script, "keep": keep})
        outs = [{"shape": [], "data": ["1/2"]} for _ in req["cases"]]
        return answer or (0, json.dumps({"outputs": outs}), "")

    return run


def test_conform_black_writes_the_run_record_and_a_black_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch, case([1]), case([2], judged=False))
    calls: list[dict[str, Any]] = []
    seen: list[list[str]] = []
    black: dict[str, object] = {"mode": "black", "captureHash": None, "outcome": "structural"}
    monkeypatch.setattr(cli, "lake", judge(seen, verdicts({**black, "tolerance": PROVED})))
    monkeypatch.setattr(cli, "sandbox", runner_sandbox(calls))
    assert cli.main(["conform", "rtp:grpo", "t.py::f", "--black", "--format", "binary32"]) == 0
    (p,) = (folder / "captures").iterdir()
    r = record.Run.model_validate_json(p.read_text(encoding="utf-8"))
    assert p.name == f"run.{hash.hash_of(r)}.json"
    assert (r.format, r.ports, r.reason) == ("binary32", {"logp": "logp"}, None)
    assert r.outputs == [record.Output(value=contract.Tensor(shape=[], data=["1/2"]))] * 2
    at = f"../artifacts/grpo/captures/{p.name}"
    assert seen == [["build", "RunThePaper.Spec.GRPO"], ["exe", "rtp_conform", "rtp:grpo", at]]
    (req,) = calls
    assert req["script"] == Path(runner.__file__)
    assert (req["file"], req["root"], req["function"]) == (
        str(tmp_path / "t.py"),
        str(tmp_path),
        "f",
    )
    assert req["keep"][1:] == [tmp_path]  # its own folder, never the repository's root
    two = {"logp": {"shape": [2], "data": ["1/2", "1/2"]}}
    assert req["cases"] == [{"logp": {"shape": [1], "data": ["1/2"]}}, two]
    (v,) = stored_verdicts(folder).values()
    assert (v.mode, v.inputsHash, v.captureHash) == ("black", hash.hash_of(r), None)
    assert capsys.readouterr().out.splitlines()[-1].endswith(" black structural")


@pytest.mark.parametrize(
    ("answer", "why"),
    [
        ((None, "", "no result within 300 s"), "no result within 300 s"),
        ((-11, "", "loaded\nsegfault\n"), "the child exited -11: loaded\nsegfault"),
    ],
    ids=["a timeout", "a crash"],
)
def test_conform_black_records_a_child_without_a_result_as_the_reason(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, answer: Answer, why: str
) -> None:
    folder = stored(tmp_path, monkeypatch)
    black = {"mode": "black", "captureHash": None, "outcome": "unsupported", "tolerance": None}
    monkeypatch.setattr(cli, "lake", judge([], verdicts({**black, "reason": why})))
    monkeypatch.setattr(cli, "sandbox", runner_sandbox([], answer))
    assert cli.conform("rtp:grpo", "t.py::f", {}, "binary64", [], True) == 0
    (p,) = (folder / "captures").iterdir()
    assert record.Run.model_validate_json(p.read_text(encoding="utf-8")).reason == why


def test_conform_black_fails_on_a_clone_or_a_child_result_that_does_not_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    monkeypatch.setattr(cli, "sandbox", runner_sandbox([], (0, "not json", "")))
    assert cli.conform("rtp:grpo", "t.py::f", {}, "binary64", [], True) == 1
    assert "the child's result is no run" in capsys.readouterr().out
    nowhere = f"{tmp_path / 'nowhere'}@{'0' * 40}::pkg.m:f"
    assert cli.conform("rtp:grpo", nowhere, {}, "binary64", [], True) == 1
    assert "rtp conform: cannot check out" in capsys.readouterr().out
    assert not (folder / "captures").exists()


def test_capture_and_run_exit_1_where_the_sandbox_cannot_contain_the_child(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)

    def refuse(_script: Path, _request: str, **_: object) -> Answer:
        raise OSError("the sandbox cannot contain the child: unshare failed")

    monkeypatch.setattr(cli, "sandbox", refuse)
    assert cli.capture("rtp:grpo", "t.py::f", {}, "binary64", []) == 1
    want = "the sandbox cannot contain the child: unshare failed\n"
    assert capsys.readouterr().out == f"rtp capture: {want}"
    assert cli.conform("rtp:grpo", "t.py::f", {}, "binary64", [], True) == 1
    assert capsys.readouterr().out == f"rtp conform: {want}"
    assert not (folder / "captures").exists()  # no rejection, no record: nothing ran


def test_conform_passes_the_lowering_and_the_format_to_the_capture(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    seen: list[tuple[object, ...]] = []

    def made(*a: object) -> int:
        seen.append(a)
        return 1

    monkeypatch.setattr(cli, "captured", made)
    monkeypatch.setattr(cli, "ran", made)
    args = ["--ports", "logp=lp", "--format", "binary32", "--lower", "log_softmax"]
    assert cli.main(["conform", "rtp:grpo", "t.py::f", *args]) == 1
    assert cli.main(["conform", "rtp:grpo", "t.py::f", "--black", "--ports", "logp=lp"]) == 1
    assert seen == [
        ("rtp:grpo", "t.py::f", {"logp": "lp"}, "binary32", ["log_softmax"]),
        ("rtp:grpo", "t.py::f", {"logp": "lp"}, "binary64"),
    ]
    for bad in (["rtp:grpo"], ["rtp:grpo", "t.py::f", "--black", "--lower", "log_softmax"]):
        assert cli.main(["conform", *bad]) == 2
        assert capsys.readouterr().out == cli.CONFORM + "\n"
    assert cli.main(["capture", "rtp:grpo", "t.py::f", "--black"]) == 2  # a capture runs nothing
    assert capsys.readouterr().out == cli.CAPTURE + "\n"


def test_conform_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    for black in ([], ["--black"]):
        assert cli.main(["conform", "rtp:nope", "t.py::f", *black]) == 2
        assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert [p.name for p in folder.iterdir() if p.is_dir()] == []


def fails(code: int, err: str = "") -> Printed:
    return lambda _h: (code, "", err)


@pytest.mark.parametrize(
    ("child", "printed", "why"),
    [
        ((0, "not json", ""), verdicts({}), "the child's result is no capture"),
        (None, fails(0), "lake build RunThePaper.Spec.GRPO failed"),
        (None, fails(1, "the suite moved"), "rtp_conform rtp:grpo failed\nthe suite moved"),
        (None, lambda _h: (0, "not json\n", ""), "is not a valid Verdict"),
        (None, verdicts({"outcome": "nope"}), "is not a valid Verdict"),
        (None, fails(0), "rtp_conform rtp:grpo printed no verdict"),
    ],
    ids=[
        "capture fails",
        "build fails",
        "rtp_conform fails",
        "not json",
        "not a verdict",
        "no line printed",
    ],
)
def test_conform_writes_nothing_when_a_step_fails(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    child: Answer | None,
    printed: Printed,
    why: str,
) -> None:
    folder = stored(tmp_path, monkeypatch)
    build = 1 if why.startswith("lake build") else 0
    monkeypatch.setattr(cli, "lake", judge([], printed, build))
    monkeypatch.setattr(cli, "sandbox", sandbox([], child))
    assert cli.main(["conform", "rtp:grpo", "t.py::f"]) == 1
    assert why in capsys.readouterr().out
    assert list(folder.glob("captures/*")) == []
    assert not (folder / store.STORE).exists()


def test_exporting_a_spec_removes_its_verdicts_and_captures(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0
    folder, h = out / "grpo", hash.hash_of(spec())
    (folder / store.STORE).mkdir()
    (folder / "captures").mkdir()
    base = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "vectorsHash": H,
        "target": verdict()["target"],
    }
    base |= {"format": "binary64", "ports": {}}
    refused = {"operator": "o", "source": "", "reason": "r"}
    capture = {**base, "lowered": [], "graphs": None, "rejection": refused}
    docs = {
        f"{store.STORE}/verdict": [verdict(specHash=s) for s in (h, H)],
        "captures/capture": [{**capture, "specHash": s} for s in (h, H)],
        "captures/run": [{**base, "specHash": s, "outputs": None, "reason": "r"} for s in (h, H)],
    }
    kept = []
    for at, pair in docs.items():
        for i, d in enumerate(pair):
            name = f"{at}.{str(i) * 64}.json"
            (folder / name).write_text(json.dumps(d), encoding="utf-8")
            kept += [name] if i == 0 else []
    unread = (f"{store.STORE}/verdict.{'b' * 64}.json", f"captures/capture.{'b' * 64}.json")
    for stray in (*unread, "captures/notes.json"):
        (folder / stray).write_text("not json\n", encoding="utf-8")
    (folder / store.STORE / "gate.g.json").write_text("a run\n", encoding="utf-8")
    assert cli.export([]) == 0  # the same spec: what binds it stays
    left = sorted(p.relative_to(folder).as_posix() for p in folder.glob("*/*"))
    assert left == sorted([*kept, f"{store.STORE}/gate.g.json"])
    s = spec()
    s.lean.source = "c" * 64
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, s.model_dump_json() + "\n", "")))
    assert cli.export([]) == 0  # another spec: no verdict and no record binds it
    assert [p.name for p in folder.glob("*/*")] == ["gate.g.json"]


def turns(*printed: Printed) -> Printed:
    """rtp_conform giving each answer in turn, one per record, in case file order"""
    left = list(printed)

    def out(h: str) -> tuple[int, str, str]:
        return left.pop(0)(h)

    return out


STRUCTURAL: dict[str, object] = {
    "outcome": "structural",
    "tolerance": PROVED,
    "localization": {"node": 1, "clause": "rtp:grpo:c1", "code": "aten.exp.default at t.py:3"},
}


def benched(folder: Path, *over: dict[str, object]) -> Printed:
    """what rtp_conform prints for `t.py::f`, each verdict of its record's spec and target, judged
    on the default suite and its enclosure"""
    at = json.loads((folder / "latest.json").read_text(encoding="utf-8"))
    s, v = at["spec"].split(".")[1], at["vectors"].split(".")[1]
    t = graph.target("t.py::f", cli.ROOT, "2.14.1").model_dump(mode="json")
    on = {
        "specHash": s,
        "vectorsHash": v,
        "target": t,
        "tolerance": {"source": "enclosure", "id": v},
    }
    return verdicts(*({**on, **o} for o in over))


def test_bench_prints_one_row_per_case_and_exits_0_when_every_case_matches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, ok={}, mutant={"outcome": "structural", "clause": "rtp:grpo:c1"})
    seen: list[list[str]] = []
    printed = turns(benched(folder, STRUCTURAL), benched(folder, {}))
    monkeypatch.setattr(cli, "lake", judge(seen, printed))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.main(["bench"]) == 0
    assert capsys.readouterr().out == (
        "case   expected observed\n"
        "mutant structural rtp:grpo:c1 == structural rtp:grpo:c1\n"
        "ok     consistent == consistent\n"
        "2 cases, 0 differ\n"
    )
    assert [a[1] for a in seen].count("rtp_conform") == 4  # the adapter and a judgment, per case


def test_bench_exits_1_on_a_case_whose_verdict_differs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, ok={})
    printed = benched(folder, {"outcome": "unsupported", "tolerance": None, "reason": "r"})
    monkeypatch.setattr(cli, "lake", judge([], printed))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1:] == ["ok   consistent != unsupported", "1 cases, 1 differ"]


@pytest.mark.parametrize(
    ("over", "why"),
    [
        ({"vectorsHash": None}, "conformance/evidence: captures/capture."),
        (
            {"tolerance": {"source": "enclosure", "id": H}},
            f"conformance/tolerance: the enclosure {H} is not the suite ",
        ),
        (
            {"tolerance": PROVED},
            "conformance/tolerance: a white consistent verdict's tolerance is proved_bound",
        ),
        (
            {**STRUCTURAL, "tolerance": {"source": "proved_bound", "id": "x"}},
            f"conformance/tolerance: the bound x is not {PROVED['id']}",
        ),
        (
            {**STRUCTURAL, "localization": {"node": 1, "clause": "rtp:grpo:c1", "code": "a"}},
            "conformance/localization: node 1 is aten.exp.default at t.py:3, not a",
        ),
        (
            {**STRUCTURAL, "localization": {"node": 5, "clause": "rtp:grpo:c1", "code": "a"}},
            "conformance/localization: node 5 is no node of every graph of the capture",
        ),
        ({"specHash": H}, "conformance/evidence: captures/capture."),
        (
            {"inputsHash": H},
            f"conformance/evidence: captures/ holds no capture of the inputs hash {H}",
        ),
        (
            {
                "outcome": "variant",
                "assignment": {"rtp:grpo:v:lengthNorm": "token"},
                "tolerance": OWN,
            },
            "conformance/assignment: the assignment is the default",
        ),
    ],
)
def test_bench_refuses_a_verdict_the_conformance_gate_refuses(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    over: dict[str, object],
    why: str,
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, ok={})
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, over)))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1].startswith(f"ok   consistent != failed: {why}")
    assert out[2:] == ["1 cases, 1 differ"]


def test_bench_exits_1_with_manifest_and_runs_no_case_when_a_case_is_edited(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, c1={"outcome": "structural", "clause": "rtp:grpo:c1"})
    p = tmp_path / "benchmark" / "cases" / "c1.json"
    p.write_text(p.read_text(encoding="utf-8").replace(":c1", ":c2"), encoding="utf-8")
    ran: list[object] = []
    monkeypatch.setattr(cli, "lake", ran.append)
    monkeypatch.setattr(cli, "sandbox", ran.append)
    assert cli.main(["bench"]) == 1
    (line,) = capsys.readouterr().out.splitlines()
    assert line.startswith("manifest: c1.json is ")
    assert ran == []


def test_bench_runs_a_black_case_through_the_runner(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, black={"mode": "black", "format": "binary32", "ports": {"logp": "x"}})
    calls: list[dict[str, Any]] = []
    seen: list[list[str]] = []
    black: dict[str, object] = {"mode": "black", "captureHash": None}
    monkeypatch.setattr(cli, "lake", judge(seen, benched(folder, black)))
    monkeypatch.setattr(cli, "sandbox", runner_sandbox(calls))
    assert cli.bench([]) == 0
    (req,) = calls
    assert req["script"] == Path(runner.__file__)
    assert (req["format"], req["ports"]) == ("binary32", {"logp": "x"})
    assert seen[0] == ["build", "RunThePaper.Spec.GRPO"]
    assert seen[1][3].rpartition("/")[2].startswith("run.")
    assert "black consistent == consistent" in capsys.readouterr().out


def test_bench_judges_each_record_outside_artifacts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    folder = stored(tmp_path, monkeypatch)
    art = tmp_path / "artifacts"
    before = {p: p.read_bytes() for p in art.rglob("*") if p.is_file()}
    put(tmp_path, v={"outcome": "variant", "assignments": [dict(VARIANT.assignment)]})
    seen: list[list[str]] = []
    printed = benched(
        folder, {"outcome": "variant", "assignment": VARIANT.assignment, "tolerance": OWN}
    )
    monkeypatch.setattr(cli, "lake", judge(seen, printed))
    asked: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(asked))
    assert cli.bench([]) == 0
    assert {p: p.read_bytes() for p in art.rglob("*") if p.is_file()} == before
    assert not (folder / "captures").exists()  # no capture, no verdict, no suite
    at = next(a[3] for a in seen if a[:2] == ["exe", "rtp_conform"] and len(a) == 4)
    held = (tmp_path / "lean" / at).resolve()
    assert held.name.startswith("capture.")
    assert art not in held.parents
    assert not held.exists()  # the temporary folder goes with the run
    assert seen[-1] == ["exe", "rtp_vectors", "rtp:grpo", "lengthNorm=sequence"]  # checked
    assert asked[0]["lower"] == []


@pytest.mark.parametrize(
    ("answer", "why"),
    [
        ((1, "", "no suite"), "rtp_vectors rtp:grpo lengthNorm=sequence failed"),
        ((0, "not json\n", ""), "the suite of lengthNorm=sequence is not a valid Vectors"),
        (
            (0, hash.canonical(suite()) + "\n", ""),
            "the suite of lengthNorm=sequence is not the suite the verdict names",
        ),
    ],
)
def test_bench_refuses_a_variant_without_the_suite_its_tolerance_names(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    answer: tuple[int, str, str],
    why: str,
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, v={"outcome": "variant", "assignments": [dict(VARIANT.assignment)]})
    printed = verdicts({"outcome": "variant", "assignment": VARIANT.assignment, "tolerance": OWN})
    monkeypatch.setattr(cli, "lake", judge([], printed, vectors=lambda _: answer))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1:] == [f"v    variant lengthNorm=sequence != failed: {why}", "1 cases, 1 differ"]


def test_bench_counts_a_run_that_fails_as_a_mismatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(
        tmp_path,
        a={"spec": "rtp:other"},
        b={"target": "nope.py::f"},
        c={"lower": ["log_softmax"]},
    )
    asked: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "lake", judge([], fails(1, "the suite moved\nmore")))
    monkeypatch.setattr(cli, "sandbox", sandbox(asked))
    assert cli.main(["bench"]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[0] == "case expected observed"
    assert out[1] == "a    consistent != failed: specs.json lists no spec rtp:other"
    assert out[2] == "rtp capture: nope.py::f: nope.py is no Python file"  # what the step said
    assert out[3] == "b    consistent != failed: exit 2"
    assert out[4] == "c    consistent != failed: rtp_conform rtp:grpo failed"
    assert out[5:] == ["3 cases, 3 differ"]
    assert [r["lower"] for r in asked] == [["log_softmax"]]


def test_bench_freeze_writes_the_manifest_and_runs_no_case(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, b={}, a={"outcome": "unsupported"})
    m = tmp_path / "benchmark" / "manifest.json"
    want = m.read_bytes()
    m.unlink()
    ran: list[object] = []
    monkeypatch.setattr(cli, "lake", ran.append)
    monkeypatch.setattr(cli, "sandbox", ran.append)
    assert cli.main(["bench", "--freeze"]) == 0
    assert m.read_bytes() == want
    pinned = json.loads(want)
    assert capsys.readouterr().out.splitlines() == [
        "wrote benchmark/manifest.json",
        f"a.json {pinned['a.json']}",
        f"b.json {pinned['b.json']}",
    ]
    assert ran == []


def test_bench_freeze_refuses_a_case_it_cannot_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, a={})
    m = tmp_path / "benchmark" / "manifest.json"
    before = m.read_bytes()
    (tmp_path / "benchmark" / "cases" / "b.json").write_text("{}\n", encoding="utf-8")
    assert cli.bench(["--freeze"]) == 1
    (line,) = capsys.readouterr().out.splitlines()
    assert line.startswith("rtp bench: b.json is no case: ")
    assert m.read_bytes() == before


def test_bench_prints_its_usage_for_arguments_it_does_not_take(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for args in (["x"], ["--freeze", "x"], ["--freeze=1"], ["--black"]):
        assert cli.main(["bench", *args]) == 2
        assert capsys.readouterr().out == cli.BENCH + "\n"
