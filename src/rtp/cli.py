"""Command-line entry: `uv run rtp <command>`."""

import sys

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


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] not in COMMANDS:
        print("usage: rtp <" + "|".join(COMMANDS) + "> [args]")
        return 2
    print(f"rtp {args[0]}: not implemented yet ({COMMANDS[args[0]]} is missing)")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
