"""The substrate imports nothing else from rtp: contract, hash, migrate and gates stand alone."""

import re
from pathlib import Path

SRC = Path(__file__).resolve().parent
SUBSTRATE = ["contract.py", "hash.py", "migrate.py"]
ALLOWED = {"rtp.contract", "rtp.hash", "rtp.migrate", "rtp.gates"}


def imports(path: Path) -> list[str]:
    """Every rtp module a file imports, with `from rtp import x` resolved to `rtp.x`."""
    out: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"\s*from\s+(rtp[\w.]*)\s+import\s+(.+)", line)
        if m and m.group(1) == "rtp":
            out += ["rtp." + name.strip().split(" ")[0] for name in m.group(2).split(",")]
        elif m:
            out.append(m.group(1))
        elif n := re.match(r"\s*import\s+(rtp[\w.]*)", line):
            out.append(n.group(1))
    return out


def substrate_files() -> list[Path]:
    files = [SRC / name for name in SUBSTRATE]
    gates = SRC / "gates"
    if gates.is_dir():
        files += [p for p in gates.rglob("*.py") if not p.name.endswith("_test.py")]
    return files


def test_substrate_imports_only_the_substrate() -> None:
    for path in substrate_files():
        for module in imports(path):
            root = ".".join(module.split(".")[:2])
            assert root in ALLOWED, f"{path.name} imports {module}"


def test_import_scanner_reads_both_forms(tmp_path: Path) -> None:
    p = tmp_path / "x.py"
    lines = [
        "from rtp.contract import Spec",
        "import rtp.hash",
        "from rtp import migrate, cli as c",
        "import json",
    ]
    p.write_text("\n".join(lines) + "\n", encoding="utf-8")
    assert imports(p) == ["rtp.contract", "rtp.hash", "rtp.migrate", "rtp.cli"]
