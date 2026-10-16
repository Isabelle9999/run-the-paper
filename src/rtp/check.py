"""`uv run check`: every gate, in increasing cost; the merge criterion.

Each gate prints its command and raw output, then PASS or FAIL; the last
line is the verdict. A gate that fails stops the run. `uv run check NAME ...`
runs only the named gates; `uv run check --skip NAME ...` runs all others.
"""

import contextlib
import importlib.metadata
import io
import os
import re
import subprocess
import sys
import tomllib
from collections.abc import Callable
from pathlib import Path

from rtp import contract

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
ROOTS = ("RunThePaper", "RtpExport", "RtpVectors", "RtpConform")  # lean module roots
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
    for name in contract.MODELS:
        path = ROOT / "schema" / f"{name}.schema.json"
        if not path.exists() or path.read_text(encoding="utf-8") != contract.json_schema(name):
            print(f"schema/{name}.schema.json is stale: run `uv run rtp schema`")
            ok = False
    return ok


SUBJECT = re.compile(r"[a-z][a-z0-9-]*: [^ ].+")
OPEN = re.compile(r"TO[D]O|FIX[M]E")  # bracketed: passes its own rule
HEADING = re.compile(r"#+[^# ]|#.*#\s*$")
CONFLICT = re.compile(r"(<{7}|={7}|>{7})( |$)")
PIN = re.compile(r"[A-Za-z0-9._-]+(\[[A-Za-z0-9,._-]+\])?==[^\s,;]+")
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


def spelling() -> bool:
    return run(["uv", "run", "typos"])[0] == 0


def workflows() -> bool:
    """Static security audit of `.github`; CI adds the audits that need the network."""
    return run(["uv", "run", "zizmor", "--offline", ".github"])[0] == 0


IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)")


def header_imports(text: str) -> list[str]:
    """The modules a Lean file imports; its header ends at the first other command."""
    found: list[str] = []
    comment = False
    for line in text.split("\n"):
        s = line.strip()
        if comment:
            comment = "-/" not in s
        elif s.startswith("/-"):
            comment = "-/" not in s[2:]
        elif s and not s.startswith("--") and s not in ("module", "prelude"):
            m = IMPORT.match(s)
            if m is None:
                break
            found.append(m.group(1))
    return found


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


def lean_build() -> bool:
    code, out = run(["lake", "build", "--wfail", "--iofail"], LEAN)
    if code != 0:
        return False
    bad = [line for line in out.splitlines() if "warning:" in line or "PANIC" in line]
    for line in bad:
        print("forbidden: " + line)
    return not bad


def lean_check() -> bool:
    """Replay every module, library and executables, through the kernel."""
    built = LEAN / ".lake" / "build" / "lib" / "lean"
    for olean in sorted(built.rglob("*.olean")):
        if not (LEAN / olean.relative_to(built)).with_suffix(".lean").exists():
            try:
                olean.unlink()
            except OSError as e:  # windows: open in an editor
                print(f"cannot remove {olean.name}, whose module is gone: {e}")
                return False
            print(f"removed {olean.relative_to(LEAN).as_posix()}: its module is gone")
    return lean_build() and run(["lake", "env", "leanchecker", *ROOTS], LEAN)[0] == 0


def lean_axioms() -> bool:
    """No library declaration uses an axiom beyond propext, Classical.choice and Quot.sound."""
    return lean_build() and run(["lake", "exe", "axiom-audit"], LEAN)[0] == 0


def lean_usage() -> bool:
    ok = True
    for exe in ("rtp_export", "rtp_vectors", "rtp_conform"):
        code, out = run(["lake", "exe", exe], LEAN)
        if code != USAGE_EXIT or "usage:" not in out:
            print(f"{exe}: expected usage and exit 2, got exit {code}")
            ok = False
    return ok


MUTATION_SURVIVAL_LIMIT = "20"  # percent; a score of 80 or more


def mutation() -> bool:
    db = ROOT / ".cosmic-ray.sqlite"
    db.unlink(missing_ok=True)
    steps = [
        ["uv", "run", "cosmic-ray", "init", "cosmic-ray.toml", db.name],
        ["uv", "run", "cosmic-ray", "baseline", "cosmic-ray.toml"],
        ["uv", "run", "cosmic-ray", "exec", "cosmic-ray.toml", db.name],
        ["uv", "run", "cr-report", "--surviving-only", db.name],
        ["uv", "run", "cr-rate", "--fail-over", MUTATION_SURVIVAL_LIMIT, db.name],
    ]
    sources = {p: p.read_bytes() for p in (ROOT / "src" / "rtp").rglob("*.py")}  # mutated in place
    try:
        ok = all(run(step)[0] == 0 for step in steps)
    finally:
        left = [p for p, data in sources.items() if p.read_bytes() != data]
        for p in left:
            p.write_bytes(sources[p])
            print(f"restored {p.name}: a mutant was left in place")
    return ok and not left


GATES: list[tuple[str, Callable[[], bool]]] = [
    ("lock", lock),
    ("lint", lint),
    ("types", types),
    ("tests", tests),
    ("schema", schema_current),
    ("policy", policy),
    ("licenses", licenses),
    ("spelling", spelling),
    ("workflows", workflows),
    ("lean-imports", lean_imports),
    ("lean-build", lean_build),
    ("lean-check", lean_check),
    ("lean-axioms", lean_axioms),
    ("lean-usage", lean_usage),
    ("mutation", mutation),
]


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
        if names and (name in names) == skip:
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
