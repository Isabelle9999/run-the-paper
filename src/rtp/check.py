"""`uv run check`: every gate, in increasing cost; the merge criterion.

Each gate prints its command and raw output, then PASS or FAIL; the last
line is the verdict. A gate that fails stops the run.
"""

import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"


def run(cmd: list[str], cwd: Path = ROOT) -> tuple[int, str]:
    print("$ " + " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf-8")
    out = p.stdout + p.stderr
    print(out, end="" if out.endswith("\n") or not out else "\n", flush=True)
    return p.returncode, out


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
    from rtp import contract

    ok = True
    for name in contract.MODELS:
        path = ROOT / "schema" / f"{name}.schema.json"
        if not path.exists() or path.read_text(encoding="utf-8") != contract.json_schema(name):
            print(f"schema/{name}.schema.json is stale: run `uv run rtp schema`")
            ok = False
    return ok


def lean_build() -> bool:
    if shutil.which("lake") is None:
        print("lake not found")
        return False
    code, out = run(["lake", "build", "--wfail", "--iofail"], LEAN)
    if code != 0:
        return False
    bad = [line for line in out.splitlines() if "warning:" in line or "PANIC" in line]
    for line in bad:
        print("forbidden: " + line)
    return not bad


def lean_usage() -> bool:
    ok = True
    for exe in ("rtp_export", "rtp_vectors", "rtp_conform"):
        code, out = run(["lake", "exe", exe], LEAN)
        if code != 2 or "usage:" not in out:
            print(f"{exe}: expected usage and exit 2, got exit {code}")
            ok = False
    return ok


GATES: list[tuple[str, Callable[[], bool]]] = [
    ("lint", lint),
    ("types", types),
    ("tests", tests),
    ("schema current", schema_current),
    ("lean build", lean_build),
    ("lean usage", lean_usage),
]


def main() -> int:
    for name, gate in GATES:
        ok = gate()
        print(("PASS " if ok else "FAIL ") + name, flush=True)
        if not ok:
            print("VERDICT FAIL")
            return 1
    print("VERDICT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
