"""Command-line entry: `uv run rtp <command>`."""

import sys
from pathlib import Path

from rtp import contract

ROOT = Path(__file__).resolve().parents[2]

COMMANDS: dict[str, str] = {
    "schema": "the contract",
    "export": "the spec exporter",
    "vectors": "the vector suite",
    "capture": "graph capture",
    "conform": "the conformance checker",
    "gate": "the gates",
    "card": "method cards",
    "bench": "the benchmark",
}


def schema(out: Path) -> int:
    out.mkdir(parents=True, exist_ok=True)
    for name in contract.MODELS:
        path = out / f"{name}.schema.json"
        path.write_text(contract.json_schema(name), encoding="utf-8", newline="\n")
        print(f"wrote {name}.schema.json")
    return 0


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] not in COMMANDS:
        print("usage: rtp <" + "|".join(COMMANDS) + "> [args]")
        return 2
    if args[0] == "schema":
        return schema(ROOT / "schema")
    print(f"rtp {args[0]}: not implemented yet ({COMMANDS[args[0]]} is missing)")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
