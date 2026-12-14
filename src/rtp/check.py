"""`uv run check`: every gate, in increasing cost; the merge criterion.

Each gate prints its command and raw output, then PASS or FAIL; the last
line is the verdict. A gate that fails stops the run. `uv run check NAME ...`
runs only the named gates; `uv run check --skip NAME ...` runs all others.
"""

import contextlib
import hashlib
import http.client
import importlib.metadata
import io
import json
import os
import platform
import re
import shutil
import signal
import socket
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import urllib.request
import zipfile
from collections.abc import Callable
from pathlib import Path
from typing import IO, cast

from rtp import cli, contract, hash, migrate
from rtp.capture import graph
from rtp.gates import bundle, store
from rtp.run import record

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
ROOTS = ("RunThePaper", "RtpExport", "RtpVectors", "RtpConform")  # lean module roots
EXES = ("rtp_export", "rtp_vectors", "rtp_conform")  # lean executables
LEVELS = ("trace", "info", "warning", "error")  # lake log levels
USAGE_EXIT = 2


def run(cmd: list[str], cwd: Path = ROOT) -> tuple[int, str]:
    print("$ " + " ".join(cmd), flush=True)
    env = {**os.environ, "PYTHONUTF8": "1"}  # utf-8 children
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            check=False,
        )
    except FileNotFoundError:
        print(f"{cmd[0]} not found")
        return 127, ""
    out = p.stdout + p.stderr
    print(out, end="" if out.endswith("\n") or not out else "\n", flush=True)
    return p.returncode, out


def git(*args: str) -> tuple[int, str]:
    """A quiet git query: file lists and history are read, not printed."""
    try:
        p = subprocess.run(
            ["git", *args],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
    except FileNotFoundError:
        return 127, ""
    return p.returncode, p.stdout


def lock() -> bool:
    return run(["uv", "lock", "--check"])[0] == 0


def lint() -> bool:
    return run(["uv", "run", "ruff", "check", "."])[0] == 0 and (
        run(["uv", "run", "ruff", "format", "--check", "."])[0] == 0
    )


def types() -> bool:
    return run(["uv", "run", "mypy"])[0] == 0


def tests() -> bool:
    cmd = ["uv", "run", "pytest", "--cov", "--cov-report=term-missing", "--cov-branch"]
    return run(cmd)[0] == 0


def schema_current() -> bool:
    ok = True
    for name in contract.SCHEMAS:
        path = ROOT / "schema" / f"{name}.schema.json"
        if not path.exists() or path.read_text(encoding="utf-8") != contract.json_schema(name):
            print(f"schema/{name}.schema.json is stale: run `uv run rtp schema`")
            ok = False
    return ok


SUBJECT = re.compile(r"[a-z][a-z0-9-]*: [^ ].+")
OPEN = re.compile(r"TO[D]O|FIX[M]E")  # bracketed: passes its own rule
HEADING = re.compile(r"#+[^# ]|#.*#\s*$")
CONFLICT = re.compile(r"(<{7}|={7}|>{7})( |$)")
PIN = re.compile(r"[A-Za-z0-9._-]+(\[[A-Za-z0-9,._-]+\])?==[A-Za-z0-9.!+_-]+")  # no wildcard
MAX_BYTES = 500_000
LF = "* text=auto eol=lf"
BOTS = {"dependabot[bot]"}


def text_problems(rel: str, text: str) -> list[str]:
    text = text.replace("\r\n", "\n")  # git stores lf
    bad = []
    if text and (not text.endswith("\n") or text.endswith("\n\n")):
        bad.append(f"{rel}: must end with exactly one newline")
    fenced = False
    for n, line in enumerate(text.split("\n"), 1):
        at = f"{rel}:{n}"
        if line != line.rstrip():
            bad.append(f"{at}: trailing whitespace")
        if CONFLICT.match(line):
            bad.append(f"{at}: merge conflict marker")
        if OPEN.search(line) and rel != "CLAUDE.md":
            bad.append(f"{at}: open question left in the tree; report it instead")
        if rel.endswith(".md"):
            if line.startswith("```"):
                fenced = not fenced
            elif not fenced and HEADING.match(line):
                bad.append(f"{at}: headings are '## Title'")
    return bad


def base() -> str | None:
    """The branch the commits under review are compared with."""
    ref = os.environ.get("GITHUB_BASE_REF")
    for name in ([f"origin/{ref}"] if ref else []) + ["main", "origin/main"]:
        if git("rev-parse", "--verify", "--quiet", name)[0] == 0:
            return name
    return None


def subjects() -> list[str]:
    """Every commit since the base is one line, `area: what changed`; bots excepted."""
    start = base()
    if start is None:
        print("no base branch (main, origin/main or the pull request base): subjects not checked")
        return []
    code, log = git("log", "--no-merges", "--format=%h%x00%an%x00%B%x01", f"{start}..HEAD")
    bad = [] if code == 0 else [f"git log {start}..HEAD failed"]
    for entry in log.split("\x01"):
        if not entry.strip():
            continue
        sha, author, message = entry.strip("\n").split("\x00")
        message = message.strip()
        if author not in BOTS and ("\n" in message or not SUBJECT.fullmatch(message)):
            first = message.split("\n")[0]
            bad.append(f"commit {sha}: '{first}' is not one line 'area: what changed'")
    return bad


def pins() -> list[str]:
    project = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    deps = project["project"].get("dependencies", [])
    for group in project.get("dependency-groups", {}).values():
        deps += group
    return [f"pyproject.toml: {d} is not pinned with ==" for d in deps if not PIN.fullmatch(d)]


def policy() -> bool:
    """Repository rules: text hygiene, nothing private, exact pins, commit subjects."""
    code, listing = git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    files = [f for f in listing.split("\0") if f]
    bad = [] if code == 0 and files else ["git could not list the files: not a git checkout?"]
    attributes = ROOT / ".gitattributes"
    if not attributes.is_file() or LF not in attributes.read_text(encoding="utf-8").splitlines():
        bad.append(f".gitattributes: needs '{LF}' so every file is stored with lf")
    for rel in files:
        if rel.startswith("private/"):
            bad.append(f"{rel}: nothing under private/ is committed")
        path = ROOT / rel
        if not path.is_file():
            continue
        data = path.read_bytes()
        if len(data) > MAX_BYTES:
            bad.append(f"{rel}: larger than 500 kB")
        with contextlib.suppress(UnicodeDecodeError):  # binary
            bad += text_problems(rel, data.decode("utf-8"))
    bad += pins() + subjects()
    for line in bad:
        print(line)
    return not bad


TOOLS = {  # release archives pinned by sha-256, and the binary inside
    ("gitleaks", "linux", "x86_64"): (
        "https://github.com/gitleaks/gitleaks/releases/download/v8.30.1/gitleaks_8.30.1_linux_x64.tar.gz",
        "551f6fc83ea457d62a0d98237cbad105af8d557003051f41f3e7ca7b3f2470eb",
        "gitleaks",
    ),
    ("gitleaks", "win32", "AMD64"): (
        "https://github.com/gitleaks/gitleaks/releases/download/v8.30.1/gitleaks_8.30.1_windows_x64.zip",
        "d29144deff3a68aa93ced33dddf84b7fdc26070add4aa0f4513094c8332afc4e",
        "gitleaks.exe",
    ),
    ("actionlint", "linux", "x86_64"): (
        "https://github.com/rhysd/actionlint/releases/download/v1.7.12/actionlint_1.7.12_linux_amd64.tar.gz",
        "8aca8db96f1b94770f1b0d72b6dddcb1ebb8123cb3712530b08cc387b349a3d8",
        "actionlint",
    ),
    ("actionlint", "win32", "AMD64"): (
        "https://github.com/rhysd/actionlint/releases/download/v1.7.12/actionlint_1.7.12_windows_amd64.zip",
        "6e7241b51e6817ea6a047693d8e6fed13b31819c9a0dd6c5a726e1592d22f6e9",
        "actionlint.exe",
    ),
}


def tool(name: str) -> Path | None:
    """A pinned release binary in `.tools`, checked against its archive's sha-256 on every run."""
    pin = TOOLS.get((name, sys.platform, platform.machine()))
    if pin is None:
        print(f"{name}: no pinned build for {sys.platform} {platform.machine()}")
        return None
    url, digest, member = pin
    archive = ROOT / ".tools" / url.rsplit("/", 1)[1]
    try:
        if archive.exists():
            data = archive.read_bytes()
        else:
            with urllib.request.urlopen(url, timeout=60) as r:  # noqa: S310
                data = r.read()
    except (OSError, http.client.HTTPException) as e:
        print(f"{name}: cannot fetch {url}: {e}")
        return None
    if hashlib.sha256(data).hexdigest() != digest:
        print(f"{name}: {archive.name} does not match its pinned sha-256")
        return None
    if url.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            binary = z.read(member)
    else:
        with tarfile.open(fileobj=io.BytesIO(data)) as t:
            binary = t.extractfile(member).read()  # type: ignore[union-attr]
    exe = archive.parent / name / member
    try:
        for path, content in ((archive, data), (exe, binary)):
            if not path.exists() or path.read_bytes() != content:
                path.parent.mkdir(parents=True, exist_ok=True)
                fd, part = tempfile.mkstemp(dir=path.parent)  # whole files only
                with os.fdopen(fd, "wb") as f:
                    f.write(content)
                Path(part).chmod(0o755)
                Path(part).replace(path)
    except OSError as e:
        print(f"{name}: cannot write {exe}: {e}")
        return None
    return exe


def secrets() -> bool:
    """No credential in the history, nor in a tracked or new file: gitleaks over both."""
    exe = tool("gitleaks")
    if exe is None:
        return False
    flags = ["--no-banner", "--no-color", "--redact"]
    if run([str(exe), "git", *flags, "."])[0] != 0:
        return False
    code, listing = git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    with tempfile.TemporaryDirectory() as tmp:  # gitleaks dir reads ignored files too
        for rel in filter(None, listing.split("\0")):
            if (ROOT / rel).is_file():
                (Path(tmp) / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / rel, Path(tmp) / rel)
        return code == 0 and run([str(exe), "dir", *flags, tmp])[0] == 0


LICENSES = {"Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "ISC", "MIT", "PSF-2.0"}


def licenses() -> bool:
    """Runtime dependencies ship with the package: each declares an allowed SPDX license."""
    code, out = run(["uv", "export", "--locked", "--no-dev", "--no-emit-project", "--no-hashes"])
    bad = []
    for name, marker in re.findall(r"^([A-Za-z0-9][\w.-]*)==\S+(.*)$", out, re.MULTILINE):
        try:
            expr = importlib.metadata.metadata(name).get("License-Expression") or "none declared"
        except importlib.metadata.PackageNotFoundError:
            if ";" in marker:
                continue  # another platform's run checks it
            expr = "unknown: not installed"
        if not set(re.findall(r"[\w.+-]+", expr)) - {"AND", "OR", "WITH"} <= LICENSES:
            bad.append(f"{name}: license {expr} is not one of {sorted(LICENSES)}")
    for line in bad:
        print(line)
    return code == 0 and not bad


LOCAL = re.compile(r"^([A-Za-z0-9][\w.-]*==[^\s+;]+)\+[\w.]+", re.MULTILINE)  # name==1.2+cpu


def audit() -> bool:
    """No known vulnerability in any locked dependency, dev tools included.

    Advisories name public versions; a local build (`torch==2.14.1+cpu`) is audited as its
    public version, which strict mode would otherwise refuse as not found on PyPI.
    """
    with tempfile.TemporaryDirectory() as tmp:
        req = Path(tmp) / "requirements.txt"
        export = ["uv", "export", "-q", "--locked", "--all-groups", "--no-emit-project", "-o"]
        if run([*export, str(req)])[0] != 0:
            return False
        text = req.read_text(encoding="utf-8")
        for line in LOCAL.findall(text):
            print(f"{line}: a local build, audited as this public version")
        req.write_text(LOCAL.sub(r"\1", text), encoding="utf-8")
        return run(["uv", "run", "pip-audit", "--strict", "--disable-pip", "-r", str(req)])[0] == 0


def spelling() -> bool:
    return run(["uv", "run", "typos"])[0] == 0


def workflows() -> bool:
    """`.github`: actionlint with ShellCheck, then zizmor; its online audits need GH_TOKEN."""
    exe = tool("actionlint")
    shellcheck = shutil.which("shellcheck")
    if shellcheck is None:
        print("shellcheck not found: run the check through uv, which puts it on the path")
    if exe is None or shellcheck is None or run([str(exe), f"-shellcheck={shellcheck}"])[0] != 0:
        return False
    if not os.environ.get("GH_TOKEN"):
        os.environ.pop("GH_TOKEN", None)  # zizmor refuses an empty one
        print("zizmor: offline audits only; GH_TOKEN enables the online ones")
        return run(["uv", "run", "zizmor", "--offline", ".github"])[0] == 0
    return run(["uv", "run", "zizmor", ".github"])[0] == 0


HEADER = re.compile(
    r"\s*(?:module\s+)?(?:prelude\s+)?(?:(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?[\w.]+\s+)*"
)
IMPORT = re.compile(r"import\s+(?:all\s+)?([\w.]+)")


CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")  # a char literal
RAW = re.compile(r'r(#*)"')  # a raw string opens


def lean_code(text: str) -> str:
    """Lean source with its comments, string and char literals blanked and the code in an
    interpolated string's braces kept, lines and columns kept; a quoted name is the name it quotes
    when that is a plain name (`«debug»` reads `debug`), else blanked."""
    out, depth, i = [], 0, 0
    holes: list[int] = []  # brace depth in each interpolated string the code is in

    def blank(j: int) -> None:
        nonlocal i
        out.append("".join(c if c == "\n" else " " for c in text[i:j]))
        i = j

    def string(j: int, interpolated: bool) -> None:
        while j < len(text) and text[j] != '"' and not (interpolated and text[j] == "{"):
            j += 2 if text[j] == "\\" else 1  # an escaped character
        if interpolated and j < len(text) and text[j] == "{":
            holes.append(0)
        blank(min(j + 1, len(text)))

    while i < len(text):
        word = i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'!?")
        if text.startswith("/-", i) or (depth and text.startswith("-/", i)):
            depth += 1 if text[i] == "/" else -1  # block comments nest
            blank(i + 2)
        elif depth:
            blank(i + 1)
        elif text.startswith("--", i):
            end = text.find("\n", i)
            blank(len(text) if end < 0 else end)
        elif not word and (raw := RAW.match(text, i)):
            end = text.find('"' + raw.group(1), raw.end())
            blank(len(text) if end < 0 else end + 1 + len(raw.group(1)))
        elif text[i] == '"':
            string(i + 1, i > 0 and text[i - 1] == "!")
        elif holes and text[i] == "}" and not holes[-1]:
            holes.pop()
            string(i + 1, True)
        elif text[i] == "«":
            end = text.find("»", i)
            if end > i + 1 and re.fullmatch(r"[\w']+", text[i + 1 : end]):
                out.append(text[i + 1 : end])  # two columns short
                i = end + 1
            else:
                blank(len(text) if end < 0 else end + 1)
        elif not word and (char := CHAR.match(text, i)):
            blank(char.end())
        else:
            if holes and text[i] in "{}":
                holes[-1] += 1 if text[i] == "{" else -1
            out.append(text[i])
            i += 1
    return "".join(out)


def header_imports(text: str) -> list[str]:
    """The modules a Lean file imports; its header ends at the first other command."""
    header = HEADER.match(lean_code(text) + "\n")
    return IMPORT.findall(header.group() if header else "")


def lean_imports() -> bool:
    """Every module of the library is reachable from its root, so `lake build` checks it."""
    seen: set[str] = set()
    todo = ["RunThePaper"]
    while todo:
        module = todo.pop()
        path = LEAN / (module.replace(".", "/") + ".lean")
        if module not in seen and path.exists():
            seen.add(module)
            todo += header_imports(path.read_text(encoding="utf-8"))
    lost = [
        p
        for p in sorted((LEAN / "RunThePaper").rglob("*.lean"))
        if ".".join(p.relative_to(LEAN).with_suffix("").parts) not in seen
    ]
    for p in lost:
        print(f"{p.relative_to(ROOT).as_posix()}: not imported from RunThePaper.lean, never built")
    return not lost


def logs(build: Path) -> list[tuple[str, str, str]] | None:
    """What the jobs whose outputs are under a lake build folder logged above trace level.

    Read from their trace files as lake reads them: a natural number below 2**64 is a stub with no
    log; an object's log is empty when missing or null, else a list of entries, each an object
    with a level and a message. Anything else is unreadable.
    """
    found = []
    for trace in sorted(build.glob("**/*.trace")):
        where = trace.relative_to(LEAN).as_posix()
        try:
            data = json.loads(trace.read_text(encoding="utf-8"))
        except (OSError, ValueError) as e:
            print(f"{where}: unreadable trace: {e}")
            return None
        log: object
        if type(data) is int and 0 <= data < 2**64:  # stub
            log = []
        elif isinstance(data, dict):
            log = [] if data.get("log") is None else data["log"]
        else:
            log = None
        if not isinstance(log, list) or not all(
            isinstance(e, dict) and e.get("level") in LEVELS and isinstance(e.get("message"), str)
            for e in log
        ):
            print(f"{where}: unreadable trace: not a stub or an object with a log of entries")
            return None
        found += [(where, e["level"], e["message"]) for e in log if e["level"] != "trace"]
    return found


def lean_build() -> bool:
    """The library and the executables in one build, each job's log judged by its owner.

    A warning from any job fails (`--wfail`), as does anything a job of this package logs above
    trace level. A
    dependency's info output is shown, not judged: lake logs a compiler's messages at info, and a
    dependency's native code is compiled here by its own rules with this machine's compiler.
    Lake keeps what it built for a module or an executable this package no longer has; that is
    removed first, so their traces are not judged and their oleans not replayed.
    """
    build = LEAN / ".lake" / "build"
    for f in sorted(p for p in build.rglob("*") if p.is_file()):
        rel = f.relative_to(build)
        name = rel.name.partition(".")[0]
        if rel.parts[0] == "bin":
            kept = name in EXES
        elif rel.parts[:2] == ("lib", "lean") or rel.parts[0] == "ir":
            module = rel.parts[1 if rel.parts[0] == "ir" else 2 : -1]
            kept = LEAN.joinpath(*module, f"{name}.lean").exists()
        else:
            kept = True
        if not kept:
            try:
                f.unlink()
            except OSError as e:  # windows: open in an editor
                print(f"cannot remove old output .lake/build/{rel.as_posix()}: {e}")
                return False
            print(f"removed .lake/build/{rel.as_posix()}: its module or executable is gone")
    code, out = run(["lake", "build", "--wfail"], LEAN)
    ours = logs(build)
    theirs = [logs(p) for p in sorted((LEAN / ".lake" / "packages").glob("*/.lake/build"))]
    if code != 0 or ours is None or None in theirs:
        return False
    shown = [e for log in theirs if log for e in log]
    for where, level, message in shown:
        print(f"shown, not judged: {where}: {level}: {message}")
    printed: set[str] = set()  # as lake prints them
    for _, level, message in ours + shown:
        first, *rest = message.split("\n")
        printed |= {f"{level}: {first}", *rest}
    bad = [f"{where}: {level}: {message}" for where, level, message in ours]
    bad += [
        line
        for line in out.splitlines()
        if "PANIC" in line or ("warning:" in line and line not in printed)
    ]
    for line in bad:
        print("forbidden: " + line)
    return not bad


def lean_check() -> bool:
    """Replay every module, library and executables, through the kernel.

    leanchecker replays each module in its own task, and each task loads that module's imports;
    one worker thread replays one module at a time, so memory stays that of the largest module
    instead of growing with the number of modules.
    """
    if not lean_build():
        return False
    was = os.environ.get("LEAN_NUM_THREADS")
    os.environ["LEAN_NUM_THREADS"] = "1"  # one module at a time
    try:
        return run(["lake", "env", "leanchecker", *ROOTS], LEAN)[0] == 0
    finally:
        if was is None:
            del os.environ["LEAN_NUM_THREADS"]
        else:
            os.environ["LEAN_NUM_THREADS"] = was


def lean_axioms() -> bool:
    """No declaration of the library or an executable uses an axiom beyond the standard three."""
    if not lean_build():
        return False
    codes = [run(["lake", "exe", "axiom-audit", "--root", root], LEAN)[0] for root in ROOTS]
    return all(code == 0 for code in codes)


def lean_usage() -> bool:
    ok = True
    for exe in EXES:
        code, out = run(["lake", "exe", exe], LEAN)
        if code != USAGE_EXIT or "usage:" not in out:
            print(f"{exe}: expected usage and exit 2, got exit {code}")
            ok = False
    return ok


def lean_lint() -> bool:
    """Batteries' environment linters over the default targets, through `lake lint`."""
    return lean_build() and run(["lake", "lint"], LEAN)[0] == 0


def inputs(data: bytes, key: str = "inputsHash") -> str | None:
    """the inputs hash a stored verdict names, or the hash at `key`, none when it is no JSON or
    names none"""
    try:
        return bundle.txt(json.loads(data), key)
    except ValueError:
        return None


def recaptured(id: str, cap: graph.Capture | record.Run, at: dict[str, str] | None = None) -> str:
    """what a fresh `rtp capture` of a committed capture's target prints, or a fresh black
    `rtp conform` of a committed run record's, torch synced for it, at the assignment `at` names
    when its verdicts are judged at one"""
    t = cap.target
    ports = ",".join(f"{p}={a}" for p, a in cap.ports.items())
    target = f"{t.repository}::{t.entry}"
    if isinstance(cap, record.Run):
        verb, more = "conform", ["--black"]
    else:
        verb, more = "capture", [a for x in cap.lowered for a in ("--lower", x)]
    more += ["--at", cli.spelled(at)] if at else []
    cmd = ["uv", "run", "--locked", "--group", "capture", "rtp", verb, id, target]
    return run([*cmd, "--ports", ports, "--format", cap.format, *more])[1]


def judge(
    e: contract.SpecEntry, pair: list[Path], at: dict[str, str] | None
) -> list[contract.Verdict] | str:
    """`cli.judged` of a record or a capture beside its run, at `at` only when it names one"""
    if at:
        return cli.judged(e.id, e.module, *pair, at=at)
    return cli.judged(e.id, e.module, *pair)


def reading(data: bytes) -> dict[str, str] | None:
    """the assignment a stored verdict is judged at, none when it is no JSON or names none"""
    try:
        at = json.loads(data).get("at")
    except (ValueError, AttributeError):
        return None
    return at if isinstance(at, dict) else None


def alike(
    e: contract.SpecEntry,
    r: Path,
    pair: list[Path],
    again: str,
    named: dict[Path, bytes],
    at: dict[str, str] | None = None,
) -> str | bool:  # the pair's committed files in place
    """A fresh run whose digits differ from its committed record's, judged in its place: true when
    it gives exactly the committed verdicts, but for the hashes that name the run, else why not.
    Floating point is not bitwise reproducible across processors; a verdict is."""
    wrote = [
        ROOT / line.removeprefix("wrote ")
        for line in again.splitlines()
        if line.startswith("wrote ") and f"/{bundle.CAPTURES}/run." in line
    ]
    if len(wrote) != 1:
        return f"{len(wrote)} fresh run records to judge, not one\n"
    fresh = wrote[0]
    out = judge(e, [fresh if q == r else q for q in pair], at)
    if isinstance(out, str):
        return out + "\n"

    def key(v: dict[str, object]) -> str:  # a verdict without the hashes that name its run
        return json.dumps(
            {k: x for k, x in v.items() if k not in ("inputsHash", "runHash")}, sort_keys=True
        )

    got = sorted(key(v.model_dump(mode="json")) for v in out)
    want = sorted(key(json.loads(data)) for data in named.values())
    if got != want:
        return "its verdicts differ from the committed ones:\n" + "\n".join(got) + "\n"
    was = migrate.load(r.read_text(encoding="utf-8"), record.Run).outputs or []  # committed
    now = migrate.load(fresh.read_text(encoding="utf-8"), record.Run).outputs or []
    for i, (x, y) in enumerate(zip(was, now, strict=False)):  # same verdicts, same cases
        if x != y:
            a, b = (json.dumps(o.model_dump(mode="json")) for o in (x, y))
            print(f"{r.relative_to(ROOT).as_posix()}: case {i} committed {a}, fresh {b}")
    print(f"{r.relative_to(ROOT).as_posix()}: a fresh run differs in its digits, not its verdict")
    return True


def conformed(art: Path, before: dict[Path, bytes]) -> tuple[list[str], set[Path]]:
    """Every committed capture and run record judged again, after a fresh export and suite run.

    A capture or a run record of a file of this repository is first made again (`recaptured`),
    which must write that record byte for byte, or for a run record give exactly its committed
    verdicts (`alike`); one of a repository target is not made again here, so it is refused.
    Each record is put back in place and
    `rtp_conform` judges it as `rtp conform` did: the verdicts it prints are exactly the committed
    verdicts whose inputs
    hash names the record, byte for byte, and a record no committed verdict names is a finding.
    A capture is judged beside the one run record its verdicts name, which must be committed and
    is made again as a black run of the same target; such a run is no record of its own unless a
    verdict's inputs hash names it.
    A record whose verdicts are judged at an assignment (`at`) is made again and judged at it,
    and the committed suite it names is the one `rtp_vectors` writes for that assignment, written
    for `rtp_conform` to read and counted among what was judged.
    The suite of each variant it prints is the one `rtp_vectors` writes for its assignment. A file
    of `captures/` that reads as neither a capture nor a run record is no record. Gives what is
    wrong, and the committed verdicts and suites judged here.
    """
    models: dict[str, type[graph.Capture | record.Run]] = {
        "capture": graph.Capture,
        "run": record.Run,
    }
    held: list[tuple[Path, graph.Capture | record.Run]] = []
    for p in sorted(before):
        kind = p.name.split(".")[0]
        if p.parent.name != bundle.CAPTURES or p.parent.parent.parent != art or kind not in models:
            continue
        with contextlib.suppress(ValueError, TypeError):  # no record
            held.append((p, migrate.load(before[p].decode("utf-8"), models[kind])))
    if not held:
        return [], set()
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    specs = {e.id.removeprefix("rtp:"): e for e in entries}
    bad: list[str] = []
    judged: set[Path] = set()
    docs = dict(held)
    verdicts = [
        (q, data.replace(b"\r\n", b"\n"))  # git stores lf
        for q, data in before.items()
        if q.parent.name == store.STORE and q.name.startswith("verdict.")
    ]
    beside = {(q.parent.parent, inputs(data, "runHash")) for q, data in verdicts}
    own = {(q.parent.parent, inputs(data)) for q, data in verdicts}
    for p, doc in held:
        folder, rel = p.parent.parent, p.relative_to(ROOT).as_posix()
        named = {
            q: data
            for q, data in verdicts
            if q.parent == folder / store.STORE and inputs(data) == p.name.split(".")[1]
        }
        if not named and (folder, p.name.split(".")[1]) in beside:
            continue  # judged with the capture it is beside
        judged |= named.keys()
        if not named:
            bad.append(f"{rel}: no committed verdict names it")
        e = specs.get(folder.name)
        if e is None:
            bad.append(f"{rel}: specs.json lists no spec of {folder.name}")
            continue
        runs = sorted({inputs(data, "runHash") or "" for data in named.values()})
        on = next((a for data in named.values() if (a := reading(data))), None)
        more = {"at": on} if on else {}
        pair = [p]
        if isinstance(doc, graph.Capture):
            if not named:
                continue  # no run to judge it beside, and refused above
            q = folder / bundle.CAPTURES / f"run.{runs[0]}.json"
            if len(runs) != 1 or q not in docs:
                says = f"{len(runs)} run records, not one" if len(runs) != 1 else ""
                says = says or f"the run record {q.name}, which is not committed"
                bad.append(f"{rel}: its verdicts name {says}")
                continue
            pair.append(q)
        for r in pair:
            if r != p and (folder, r.name.split(".")[1]) in own:
                continue  # made again as a record of its own
            at, it = r.relative_to(ROOT).as_posix(), docs[r]
            what = "run" if isinstance(it, record.Run) else "capture"
            if it.target.commit.startswith("sha256:"):
                again = recaptured(e.id, it, **more)
                if f"wrote {at}" not in again.splitlines():
                    for q in pair:
                        q.write_bytes(before[q])
                    same = isinstance(it, record.Run) and alike(e, r, pair, again, named, on)
                    if same is not True:
                        why = same if isinstance(same, str) else ""
                        bad.append(
                            f"{at}: a fresh {what} of its target does not write it\n{again}{why}"
                        )
            elif named:  # one no verdict names is refused above
                bad.append(
                    f"{at}: a {what} of a repository target is not made again here,"
                    " so it cannot be committed"
                )
        for r in pair:
            r.write_bytes(before[r])
        if on:  # the suite it is judged at, which rtp_conform reads: made again, byte for byte
            q = folder / f"vectors.{doc.vectorsHash}.json"
            judged.add(q)
            s = cli.suite_of(e.id, cli.spelled(on))
            text = s if isinstance(s, str) else hash.canonical(s.model_dump(mode="json")) + "\n"
            if before.get(q, b"").replace(b"\r\n", b"\n") != text.encode("utf-8"):  # git stores lf
                at = q.relative_to(ROOT).as_posix()
                bad.append(f"{at}: is not the suite rtp_vectors writes for the assignment\n{text}")
            if not isinstance(s, str):
                w = folder / f"vectors.{hash.hash_of(s)}.json"
                w.write_text(text, encoding="utf-8", newline="\n")
        out = judge(e, pair, on)
        if isinstance(out, str):
            bad.append(f"{rel}: rtp_conform did not judge it\n{out}")
            continue
        for v in filter(cli.variant, out):
            s = cli.assigned(e.id, v)
            q = folder / f"vectors.{v.tolerance.id if v.tolerance else ''}.json"
            judged.add(q)
            text = s if isinstance(s, str) else hash.canonical(s.model_dump(mode="json")) + "\n"
            if before.get(q, b"").replace(b"\r\n", b"\n") != text.encode("utf-8"):  # git stores lf
                at = q.relative_to(ROOT).as_posix()
                bad.append(f"{at}: is not the suite rtp_vectors writes for the variant\n{text}")
        printed = {
            folder / store.STORE / f"verdict.{hash.hash_of(v)}.json": (
                hash.canonical(v.model_dump(mode="json")) + "\n"
            ).encode("utf-8")
            for v in out
        }
        for q in sorted(printed.keys() | named.keys()):
            at = q.relative_to(ROOT).as_posix()
            if q not in named:
                bad.append(f"{at}: a fresh rtp_conform of {rel} prints it, not committed")
            elif q not in printed:
                bad.append(f"{at}: no fresh rtp_conform of {rel} prints it")
            elif named[q] != printed[q]:
                bad.append(f"{at}: differs from what a fresh rtp_conform of {rel} prints")
    return bad, judged


def export_current() -> bool:
    """`artifacts/` holds exactly what a fresh export, suite run and conformance run write.

    The export and then the suites run in place, on the tree cleared of its files, so every file
    the run leaves is one it wrote; then `rtp_conform` judges every committed capture and run
    record again (`conformed`). The tree is put back after, so the gate leaves it as it was. A
    run that cannot start (a `specs.json` it cannot open or read, a `lake` it cannot start) fails
    the gate with its reason. The gate's reports and every file of a spec's `captures/` are no
    export's, and a committed verdict is one only when it names a record judged again.
    """
    art = ROOT / "artifacts"
    before = {p: p.read_bytes() for p in art.rglob("*") if p.is_file()}
    folders = {p for p in art.rglob("*") if p.is_dir()}
    step = "export"
    fresh: dict[Path, bytes] = {}  # what the export and the suites wrote
    found: list[str] = []
    judged: set[Path] = set()
    try:
        for p in before:
            p.unlink()
        code = cli.export([])
        if code == 0:
            step = "vectors"
            code = cli.vectors([])
        fresh = {p: p.read_bytes() for p in art.rglob("*") if p.is_file()}
        if code == 0:
            step = "conform"
            found, judged = conformed(art, before)
    except (OSError, ValueError, TypeError, KeyError) as x:
        print(f"export: rtp {step} did not run\n{x}")
        code = 1
    finally:
        after = {p: p.read_bytes() for p in art.rglob("*") if p.is_file()}
        for p in after.keys() - before.keys():
            p.unlink()
        for p in sorted({p for p in art.rglob("*") if p.is_dir()} - folders, reverse=True):
            p.rmdir()
        for p, data in before.items():
            p.write_bytes(data)
    if code != 0:
        return False
    written = set(fresh)
    bad = [
        f"{p.relative_to(ROOT).as_posix()}: not committed" for p in sorted(written - before.keys())
    ]
    bad += [
        f"{p.relative_to(ROOT).as_posix()}: differs from a fresh export"
        for p in sorted(written & before.keys())
        if before[p] != fresh[p]
    ]
    bad += [
        f"{p.relative_to(ROOT).as_posix()}: no spec exports it"
        for p in sorted(before.keys() - written)
        if not (
            p.parent.parent.parent == art
            and (
                (p.parent.name == store.STORE and p.name.startswith("gate."))  # a run's report
                or p.parent.name == bundle.CAPTURES  # what a conformance run judged
            )
        )
        and p not in judged  # a verdict of a record judged again
    ]
    bad += found
    for line in bad:
        print(line)
    return not bad


def gates_current() -> bool:
    """Every gate on every committed artifact, and each store holds the report of that run.

    The run writes into the stores; what it changed is put back, so the gate leaves the tree as it
    was and a committed report that is not the one a fresh run writes is a finding of its own.
    """
    art = ROOT / "artifacts"
    reports = f"*/{store.STORE}/gate.*.json"
    before = {p: p.read_bytes() for p in art.glob(reports)}
    folders = {p for p in art.rglob("*") if p.is_dir()}
    try:
        code = cli.gate([])
    except (OSError, ValueError, TypeError, KeyError) as x:
        print(f"gates: rtp gate did not run\n{x}")
        code = 1
    finally:
        after = {p: p.read_bytes() for p in art.glob(reports)}
        for p in after.keys() - before.keys():
            p.unlink()
        for p in sorted({p for p in art.rglob("*") if p.is_dir()} - folders, reverse=True):
            p.rmdir()
        for p, data in before.items():
            p.write_bytes(data)
    bad = [
        f"{p.relative_to(ROOT).as_posix()}: not committed"
        for p in sorted(after.keys() - before.keys())
    ]
    bad += [
        f"{p.relative_to(ROOT).as_posix()}: no run of the gates writes it"
        for p in sorted(before.keys() - after.keys())
    ]
    bad += [
        f"{p.relative_to(ROOT).as_posix()}: differs from a fresh run"
        for p in sorted(before.keys() & after.keys())
        if before[p] != after[p]
    ]
    for line in bad:
        print(line)
    return code == 0 and not bad


NANODA = (  # a second kernel and its exporter, at pinned commits, fetched once into .tools
    (
        "lean4export",
        "https://github.com/leanprover/lean4export",
        "076e8e57707e813375e8f9da8bf989799ace9680",
    ),
    (
        "nanoda_lib",
        "https://github.com/ammkrn/nanoda_lib",
        "8de7e0c4ed3052745a7f8725164efd9e76d84c56",
    ),
)
NANODA_STACK = 1 << 30  # bytes per checking worker; the 32 MiB default overflows on the library
NANODA_AXIOMS = [
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.trustCompiler",
]  # core needs the last


def fetched(name: str, url: str, rev: str) -> Path | None:
    """A source tree at a pinned commit, fetched once into `.tools/`."""
    d = ROOT / ".tools" / name
    if (d / ".git").exists() and run(["git", "rev-parse", "HEAD"], d)[1].strip() == rev:
        return d
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    steps = [
        ["git", "init", "-q"],
        ["git", "fetch", "-q", "--depth", "1", url, rev],
        ["git", "checkout", "-q", "FETCH_HEAD"],
    ]
    return d if all(run(step, d)[0] == 0 for step in steps) else None


def nanoda() -> bool:
    """nanoda checks each module root as lean4export writes it, one root at a time.

    Opt-in, Linux only: it runs only when named, `uv run check nanoda`, and needs cargo. The export
    is written to a file and checked after, so the two never hold memory at once. Each step prints
    its exit code, peak memory and time. The axioms admitted are the three of `lean-axioms` and the
    one core's own declarations need to load; `lean-axioms` still refuses it in this package.
    """
    if sys.platform == "win32":
        print("nanoda runs on Linux only")
        return False
    else:  # noqa: RET505 (mypy skips the branch of another platform)
        if not lean_build():
            return False
        export, checker = (fetched(*source) for source in NANODA)
        if export is None or checker is None:
            return False
        if (
            run(["lake", "build"], export)[0] != 0
            or run(["cargo", "build", "--release", "--locked"], checker)[0] != 0
        ):
            return False
        tools = ROOT / ".tools"
        dump = tools / "nanoda.export"
        config = tools / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(dump),
                    "use_stdin": False,
                    "num_threads": os.cpu_count() or 1,
                    "stack_size_bytes": NANODA_STACK,
                    "permitted_axioms": NANODA_AXIOMS,
                    "unpermitted_axiom_hard_error": False,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                }
            ),
            encoding="utf-8",
        )

        def timed(name: str, cmd: list[str], cwd: Path, out: IO[bytes] | int) -> tuple[int, str]:
            start = time.monotonic()
            piped = out == subprocess.PIPE
            err = subprocess.STDOUT if piped else None  # an export file holds only the export
            p = subprocess.Popen(cmd, cwd=cwd, stdout=out, stderr=err)
            text = cast("IO[bytes]", p.stdout).read().decode("utf-8", "replace") if piped else ""
            _, status, use = os.wait4(p.pid, 0)
            code = os.waitstatus_to_exitcode(status)
            took = time.monotonic() - start
            print(f"{name}: exit {code}, peak {use.ru_maxrss >> 10} MB, {took:.0f} s")
            return code, text

        dumper = export / ".lake" / "build" / "bin" / "lean4export"

        def one(root: str) -> bool:
            try:
                with dump.open("wb") as f:
                    written, _ = timed(
                        f"lean4export {root}",
                        ["lake", "env", str(dumper), root],
                        LEAN,
                        f,
                    )
                print(f"export of {root}: {dump.stat().st_size >> 20} MB")
                if written != 0:
                    return False
                code, out = timed(
                    f"nanoda {root}",
                    [str(checker / "target" / "release" / "nanoda_bin"), str(config)],
                    ROOT,
                    subprocess.PIPE,
                )
            finally:
                dump.unlink(missing_ok=True)
            print(out[-4000:])
            return code == 0 and "with no typechecker errors" in out

        oks = [one(root) for root in ROOTS]  # one environment each (every executable has a main)
        return all(oks)


def bench() -> bool:
    """`rtp bench`, torch synced for it: every frozen case judged, from its committed record where
    `export` makes that again, else run again as `recaptured` runs one"""
    return run(["uv", "run", "--locked", "--group", "capture", "rtp", "bench"])[0] == 0


MUTATION_SURVIVAL_LIMIT = "20"  # percent; a score of 80 or more
MUTATION_SHARDS = 4  # one ci check each, so each finishes inside the job limit
WORKERS = 4  # parallel clones per run; a public ci runner has four cores
PORT = 9876  # first worker port


def shards(counts: dict[str, int], n: int) -> list[list[str]]:
    groups: list[list[str]] = [[] for _ in range(n)]
    load = [0] * n
    for module, count in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
        i = load.index(min(load))  # largest first, into the lightest group
        groups[i].append(module)
        load[i] += count
    return groups


def toml(config: dict[str, object], prefix: str = "") -> str:
    plain = [f"{k} = {json.dumps(v)}" for k, v in config.items() if not isinstance(v, dict)]
    head = [f"[{prefix}]"] if prefix else []
    tables = [
        toml(cast("dict[str, object]", v), f"{prefix}.{k}" if prefix else k)
        for k, v in config.items()
        if isinstance(v, dict)
    ]
    return "\n".join(head + plain) + "\n" + "".join("\n" + s for s in tables)


def dump(db: Path) -> list[list[dict[str, object]]]:
    out = subprocess.run(  # not printed: one line per mutant
        ["uv", "run", "cosmic-ray", "dump", db.name],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    return [json.loads(line) for line in out.splitlines()]


def serve(config: Path) -> subprocess.Popen[bytes] | None:
    def up(port: int) -> bool:
        with contextlib.suppress(OSError), socket.create_connection(("localhost", port), 1):
            return True
        return False

    if any(up(PORT + i) for i in range(WORKERS)):
        print(f"a port from {PORT} is in use: a worker of another run would answer")
        return None
    workers = subprocess.Popen(
        ["uv", "run", "cr-http-workers", str(config), "."],
        cwd=ROOT,
        start_new_session=True,  # its workers stop with it
    )
    deadline = time.monotonic() + 300
    while not all(up(PORT + i) for i in range(WORKERS)):
        if workers.poll() is not None or time.monotonic() > deadline:
            stop(workers)
            print("mutation workers did not start")
            return None
        time.sleep(1)
    return workers


def stop(workers: subprocess.Popen[bytes]) -> None:
    if sys.platform == "win32":  # mutation runs on linux; windows has no process groups
        workers.terminate()
    else:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(workers.pid, signal.SIGTERM)
    workers.wait()


def mutation(shard: int = 0) -> bool:
    if run(["git", "status", "--porcelain"])[1].strip():
        print("mutation tests committed code (each worker is a clone): commit or stash first")
        return False
    base = tomllib.loads((ROOT / "cosmic-ray.toml").read_text(encoding="utf-8"))
    cfg = cast("dict[str, object]", base["cosmic-ray"])
    db = ROOT / ".cosmic-ray.sqlite"
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "cosmic-ray.toml"
        init = ["uv", "run", "cosmic-ray", "init", str(config), db.name]
        if shard:
            config.write_text(toml(base), encoding="utf-8")
            db.unlink(missing_ok=True)
            if run(init)[0] != 0:
                return False
            counts: dict[str, int] = {}
            for item, _ in dump(db):
                module = cast("list[dict[str, str]]", item["mutations"])[0]["module_path"]
                counts[module] = counts.get(module, 0) + 1
            cfg["module-path"] = shards(counts, MUTATION_SHARDS)[shard - 1]
        urls = [f"http://localhost:{PORT + i}" for i in range(WORKERS)]
        cfg["distributor"] = {"name": "http", "http": {"worker-urls": urls}}
        config.write_text(toml(base), encoding="utf-8")
        print(f"mutating {cfg['module-path']} with {WORKERS} workers")
        db.unlink(missing_ok=True)
        if run(init)[0] != 0 or (workers := serve(config)) is None:
            return False
        try:  # the baseline runs on a worker too
            ok = all(
                run(["uv", "run", "cosmic-ray", *step])[0] == 0
                for step in (["baseline", str(config)], ["exec", str(config), db.name])
            )
        finally:
            stop(workers)
    steps = [
        ["uv", "run", "cr-report", "--surviving-only", db.name],
        ["uv", "run", "cr-rate", "--fail-over", MUTATION_SURVIVAL_LIMIT, db.name],
    ]
    if not (ok and all(run(step)[0] == 0 for step in steps)):
        return False
    bad = [
        r for _, r in dump(db) if not r or r["worker_outcome"] != "normal"
    ]  # cr-rate counts them killed
    for r in bad[:5]:
        print(f"not tested: {str(r)[-300:]}")
    print(f"{len(bad)} mutant(s) not tested")
    return not bad


GATES: list[tuple[str, Callable[[], bool]]] = [
    ("lock", lock),
    ("lint", lint),
    ("types", types),
    ("tests", tests),
    ("schema", schema_current),
    ("policy", policy),
    ("secrets", secrets),
    ("licenses", licenses),
    ("audit", audit),
    ("spelling", spelling),
    ("workflows", workflows),
    ("lean-imports", lean_imports),
    ("lean-build", lean_build),
    ("lean-check", lean_check),
    ("lean-axioms", lean_axioms),
    ("lean-usage", lean_usage),
    ("lean-lint", lean_lint),
    ("export", export_current),
    ("gates", gates_current),
    ("bench", bench),
    ("nanoda", nanoda),
    ("mutation", mutation),
    *[(f"mutation-{k}", lambda k=k: mutation(k)) for k in range(1, MUTATION_SHARDS + 1)],
]

OPT_IN = {
    "nanoda",
    *(f"mutation-{k}" for k in range(1, MUTATION_SHARDS + 1)),
}  # run only when named


def main(argv: list[str] | None = None) -> int:
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(errors="replace")  # never crash on output
    args = sys.argv[1:] if argv is None else argv
    skip = args[:1] == ["--skip"]
    names = args[1:] if skip else args
    known = [name for name, _ in GATES]
    if any(name not in known for name in names):
        print("usage: uv run check [--skip] [" + "|".join(known) + "] ...")
        return USAGE_EXIT
    for name, gate in GATES:
        if not (name in names if names and not skip else name not in names and name not in OPT_IN):
            continue
        ok = gate()
        print(("PASS " if ok else "FAIL ") + name, flush=True)
        if not ok:
            print("VERDICT FAIL")
            return 1
    print("VERDICT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
