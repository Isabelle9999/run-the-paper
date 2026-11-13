"""Command-line entry: `uv run rtp <command>`."""

import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from importlib import metadata
from pathlib import Path

from rtp import contract, hash, migrate
from rtp.capture import child, graph
from rtp.gates import bundle, corpus, store

ROOT = Path(__file__).resolve().parents[2]
TIMEOUT = 300  # seconds a capture child may run
CAPTURE = (
    "usage: rtp capture <id> <target> [--ports port=param,...] [--format binary32|binary64]"
    " [--lower log_softmax]"
)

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


def binds(p: Path, h: str) -> bool:
    """whether a suite on disk names spec hash `h`"""
    try:
        return migrate.load(p, contract.Vectors).specHash == h
    except (ValueError, TypeError):
        return False


def export(ids: list[str]) -> int:
    """Export the named specs, or every spec, to `artifacts/<name>/spec.<hash>.json`.

    The module is built first, since the exporter imports its `.olean`; `latest.json` names the
    new artifact, and the spec's earlier artifacts are removed: every other spec document and every
    suite that does not name the new hash. An unchanged spec keeps its suites, and `latest.json`
    keeps the default suite it named. Unknown ids exit 2, a failed build or export exits 1.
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
            if old.name != name:
                old.unlink()
        kept = []
        for old in folder.glob("vectors.*.json"):
            if binds(old, hash.hash_of(spec)):
                kept.append(old.name)
            else:
                old.unlink()  # a new spec hash binds no earlier suite
        (folder / name).write_text(text, encoding="utf-8", newline="\n")
        try:
            before = json.loads((folder / "latest.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            before = None
        latest = {"spec": name}
        if isinstance(before, dict) and before.get("vectors") in kept:
            latest["vectors"] = before["vectors"]  # the suite the unchanged spec still binds
        (folder / "latest.json").write_text(
            hash.canonical(latest) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"wrote artifacts/{folder.name}/{name}")
    return 0


def width(v: contract.Vectors) -> Fraction:
    """The widest enclosure a suite writes, and zero when it writes none."""
    return max(
        (
            Fraction(hi) - Fraction(lo)
            for c in v.cases
            for o in c.outputs.values()
            for lo, hi in zip(o.lo, o.hi, strict=True)
        ),
        default=Fraction(0),
    )


def vectors(ids: list[str]) -> int:
    """Write the named specs' vector suites, or every spec's, to `artifacts/<name>/`.

    The executable prints one suite per line, the default assignment first; each is written as
    `vectors.<hash>.json`, the spec's earlier suites are removed, `latest.json` names the spec and
    the default assignment's suite, and every suite prints its assignment, engine, number of cases
    and widest enclosure. Unknown ids exit 2, a failed build or run 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp vectors: specs.json lists no spec {', '.join(unknown)}")
        return 2
    for e in entries:
        if ids and e.id not in ids:
            continue
        code, out, err = lake(["build", e.module])
        if code != 0:
            print(f"rtp vectors: lake build {e.module} failed\n{out}{err}")
            return 1
        code, out, err = lake(["exe", "rtp_vectors", e.id])
        if code != 0:
            print(f"rtp vectors: rtp_vectors {e.id} failed\n{err}")
            return 1
        try:
            suites = [migrate.load(line, contract.Vectors) for line in out.splitlines()]
        except (ValueError, TypeError) as x:
            print(f"rtp vectors: a suite of {e.id} is not a valid Vectors\n{x}")
            return 1
        if not suites:
            print(f"rtp vectors: rtp_vectors {e.id} printed no suite")
            return 1
        folder = ROOT / "artifacts" / e.id.removeprefix("rtp:")
        folder.mkdir(parents=True, exist_ok=True)
        for old in folder.glob("vectors.*.json"):
            old.unlink()
        names = []
        for v in suites:
            names.append(f"vectors.{hash.hash_of(v)}.json")
            text = hash.canonical(v.model_dump(mode="json")) + "\n"
            (folder / names[-1]).write_text(text, encoding="utf-8", newline="\n")
            at = ",".join(f"{i.rpartition(':')[2]}={o}" for i, o in v.assignment.items())
            print(
                f"wrote artifacts/{folder.name}/{names[-1]} {at} {v.engine}"
                f" {len(v.cases)} cases width {width(v)}"
            )
        latest = {"spec": f"spec.{suites[0].specHash}.json", "vectors": names[0]}
        (folder / "latest.json").write_text(
            hash.canonical(latest) + "\n", encoding="utf-8", newline="\n"
        )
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


def sandbox(script: Path, request: str, timeout: float = TIMEOUT) -> tuple[int | None, str, str]:
    """Run a child script isolated: its exit code, standard output and standard error.

    `python -I` in a fresh empty folder, with an environment holding only what the platform needs
    to start Python and the request on standard input; a child still running at the timeout is
    killed, and its exit code is None.
    """
    env = {k: os.environ[k] for k in ("SYSTEMROOT",) if k in os.environ}  # windows needs it
    with tempfile.TemporaryDirectory() as tmp:
        try:
            p = subprocess.run(
                [sys.executable, "-I", str(script)],
                cwd=tmp,
                env=env,
                input=request,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return None, "", f"no result within {timeout} s"
    return p.returncode, p.stdout, p.stderr


def named[M: contract.Base](p: Path, model: type[M]) -> M:
    """a document of the store, refused under a name that is not its content hash"""
    doc = migrate.load(p, model)
    if p.name != f"{p.name.split('.')[0]}.{hash.hash_of(doc)}.json":
        raise ValueError(f"{p.name} does not name its content")
    return doc


def capture(id: str, text: str, ports: dict[str, str], fmt: str, lowered: list[str]) -> int:
    """Capture one target against a spec's default suite: `artifacts/<name>/captures/`.

    The function is exported once per distinct shape of the suite's judged cases, in the sandbox,
    from a temporary clone at its commit for a repository target; a refused operator, a target
    that does not load or export, and a child that does not finish are written as the capture's
    rejection. An unknown id or port exits 2; torch missing, a spec without a suite, a failed clone
    or adapter, or a child result that does not read exits 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    if id not in {e.id for e in entries}:
        print(f"rtp capture: specs.json lists no spec {id}")
        return 2
    try:
        version = metadata.version("torch")
    except metadata.PackageNotFoundError:
        print("rtp capture: torch is not installed; run uv sync --group capture")
        return 1
    folder = ROOT / "artifacts" / id.removeprefix("rtp:")
    try:
        latest = json.loads((folder / "latest.json").read_text(encoding="utf-8"))
        spec = named(folder / latest["spec"], contract.Spec)
        suite = named(folder / latest["vectors"], contract.Vectors)
    except (OSError, ValueError, TypeError, KeyError) as x:
        print(f"rtp capture: {id} has no exported spec with a default suite: {x!r}")
        return 1
    if suite.specHash != hash.hash_of(spec):
        print(f"rtp capture: {latest['vectors']} names another spec than {latest['spec']}")
        return 1
    names = [p.name for p in spec.signature.inputs + spec.signature.parameters]
    unknown = sorted(set(ports) - set(names))
    if unknown:
        print(f"rtp capture: {id} has no port {', '.join(unknown)}")
        return 2
    ports = {n: ports.get(n, n) for n in names}
    shapes: dict[str, dict[str, object]] = {}
    for c in suite.cases:
        if c.outputs:  # a judged case
            key = hash.canonical({n: t.shape for n, t in c.inputs.items()})
            shapes.setdefault(key, {n: t.model_dump(mode="json") for n, t in c.inputs.items()})
    try:
        t = graph.target(text, ROOT, version)
    except ValueError as x:
        print(f"rtp capture: {x}")
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        root, file = ROOT, ROOT / t.repository
        if not t.commit.startswith("sha256:"):
            root = Path(tmp) / "repository"
            module, _, _ = t.entry.partition(":")
            file = root / (module.replace(".", "/") + ".py")
            clone = ["clone", "--quiet", "--no-checkout", t.repository, str(root)]
            for args in (clone, ["-C", str(root), "checkout", "--quiet", t.commit]):
                p = subprocess.run(["git", *args], capture_output=True, text=True, check=False)
                if p.returncode != 0:
                    print(f"rtp capture: cannot check out {t.repository} at {t.commit}\n{p.stderr}")
                    return 1
        code, out, err = lake(["exe", "rtp_conform", "adapter"])
        if code != 0:
            print(f"rtp capture: rtp_conform adapter failed\n{err}")
            return 1
        (Path(tmp) / "adapter.py").write_text(out, encoding="utf-8")
        request = {
            "file": str(file),
            "function": t.entry.rpartition(":")[2],
            "root": str(root),
            "ports": ports,
            "format": fmt,
            "graphs": list(shapes.values()),
            "lower": lowered,
            "adapter": str(Path(tmp) / "adapter.py"),
        }
        done, out, err = sandbox(Path(child.__file__), json.dumps(request))
    try:
        if done == 0:
            result = graph.lower(json.loads(out), fmt, lowered)
        else:
            why = err if done is None else f"the child exited {done}: {err.strip()[-500:]}"
            result = graph.Rejection(operator="sandbox", source="", reason=why)
        rejected = isinstance(result, graph.Rejection)
        cap = graph.Capture.model_validate(
            {
                "schemaVersion": contract.SCHEMA_VERSION,
                "specHash": hash.hash_of(spec),
                "vectorsHash": hash.hash_of(suite),
                "target": t,
                "format": fmt,
                "lowered": lowered,
                "ports": ports,
                "graphs": None if rejected else result,
                "rejection": result if rejected else None,
            }
        )
    except (ValueError, TypeError, KeyError, IndexError) as x:
        print(f"rtp capture: the child's result is no capture: {x!r}")
        return 1
    if cap.rejection is not None:
        r = cap.rejection
        print(f"rtp capture: rejected {r.operator} at {r.source or t.entry}: {r.reason}")
    print(f"wrote {graph.write(folder, cap).relative_to(ROOT).as_posix()}")
    return 0


def capture_args(args: list[str]) -> int:
    """`rtp capture` from its command line, or its usage and exit 2"""
    flags = {"--ports": "", "--format": "binary64", "--lower": ""}
    rest, i = [], 0
    while i < len(args):
        if args[i] in flags and i + 1 < len(args):
            flags[args[i]] = args[i + 1]
            i += 2
        else:
            rest.append(args[i])
            i += 1
    pairs = [p.partition("=") for p in flags["--ports"].split(",") if p]
    if (
        len(rest) != 2
        or flags["--format"] not in graph.DTYPES
        or flags["--lower"] not in ("", "log_softmax")
        or not all(eq and a and b for a, eq, b in pairs)
    ):
        print(CAPTURE)
        return 2
    lowered = [flags["--lower"]] if flags["--lower"] else []
    return capture(rest[0], rest[1], {a: b for a, _, b in pairs}, flags["--format"], lowered)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] not in COMMANDS:
        print("usage: rtp <" + "|".join(COMMANDS) + "> [args]")
        return 2
    if args[0] == "schema":
        return schema(ROOT / "schema")
    if args[0] == "export":
        return export(args[1:])
    if args[0] == "vectors":
        return vectors(args[1:])
    if args[0] == "gate":
        return gate(args[1:])
    if args[0] == "capture":
        return capture_args(args[1:])
    print(f"rtp {args[0]}: not implemented yet ({COMMANDS[args[0]]} is missing)")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
