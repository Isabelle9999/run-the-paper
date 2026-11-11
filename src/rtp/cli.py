"""Command-line entry: `uv run rtp <command>`."""

import subprocess
import sys
from pathlib import Path

from rtp import contract, hash, migrate
from rtp.gates import bundle, corpus, store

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


def lake(args: list[str]) -> tuple[int, str, str]:
    """Run lake in `lean/`: its exit code, standard output and standard error."""
    p = subprocess.run(
        ["lake", *args],
        cwd=ROOT / "lean",
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    return p.returncode, p.stdout, p.stderr


def export(ids: list[str]) -> int:
    """Export the named specs, or every spec, to `artifacts/<name>/spec.<hash>.json`.

    The module is built first, since the exporter imports its `.olean`; `latest.json` names the
    new artifact, and the spec's earlier artifacts are removed. Unknown ids exit 2, a failed build
    or export exits 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp export: specs.json lists no spec {', '.join(unknown)}")
        return 2
    for e in entries:
        if ids and e.id not in ids:
            continue
        code, out, err = lake(["build", e.module])
        if code != 0:
            print(f"rtp export: lake build {e.module} failed\n{out}{err}")
            return 1
        code, out, err = lake(["exe", "rtp_export", e.id])
        if code != 0:
            print(f"rtp export: rtp_export {e.id} failed\n{err}")
            return 1
        try:
            spec = migrate.load(out, contract.Spec)
        except (ValueError, TypeError) as x:
            print(f"rtp export: the artifact of {e.id} is not a valid Spec\n{x}")
            return 1
        name = f"spec.{hash.hash_of(spec)}.json"
        folder = ROOT / "artifacts" / e.id.removeprefix("rtp:")
        folder.mkdir(parents=True, exist_ok=True)
        text = hash.canonical(spec.model_dump(mode="json")) + "\n"
        for old in folder.glob("spec.*.json"):
            old.unlink()
        (folder / name).write_text(text, encoding="utf-8", newline="\n")
        latest = hash.canonical({"spec": name}) + "\n"
        (folder / "latest.json").write_text(latest, encoding="utf-8", newline="\n")
        print(f"wrote artifacts/{folder.name}/{name}")
    return 0


def gate(ids: list[str]) -> int:
    """Gate the named specs, or every spec, and write each run to `artifacts/<name>/verdicts/`.

    Every finding prints its code, the file it is in, what is wrong, and the hint of its code; the
    corpus report prints after them, over every spec, and fails nothing. A judged spec with a
    finding exits 1, an unknown id 2.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp gate: specs.json lists no spec {', '.join(unknown)}")
        return 2
    bundles = [bundle.load(ROOT, e) for e in entries]
    found = 0
    for b in bundles:
        if ids and b.id not in ids:
            continue
        findings = [f for g in store.GATES for f in g(b)]
        for f in findings:
            print(f"{f.code} {f.path}: {f.message}")
            print(f"  hint: {store.hint(f.code)}")
        found += len(findings)
        print(f"wrote {store.write(b, findings).relative_to(ROOT).as_posix()}")
    for f in corpus.gate(bundles):
        print(f"report {f.code} {f.path}: {f.message}")
        print(f"  hint: {store.hint(f.code)}")
    return 1 if found else 0


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] not in COMMANDS:
        print("usage: rtp <" + "|".join(COMMANDS) + "> [args]")
        return 2
    if args[0] == "schema":
        return schema(ROOT / "schema")
    if args[0] == "export":
        return export(args[1:])
    if args[0] == "gate":
        return gate(args[1:])
    print(f"rtp {args[0]}: not implemented yet ({COMMANDS[args[0]]} is missing)")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
