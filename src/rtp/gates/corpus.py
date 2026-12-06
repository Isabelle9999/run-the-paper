"""The corpus report: the coverage values no spec of the corpus carries yet.

Every value an artifact can hold is one way the machinery is exercised: an evidence status, a
variant's reason, a clause's kind, a property's status, a suite's engine level and format, a
verdict's outcome and mode, the rank of a port. A value nothing covers is a hole in the evidence,
not a broken artifact, so these findings are reports: the gate command prints them and no check
fails on them, until the corpus covers every axis.
"""

from typing import get_args

from rtp import contract
from rtp.gates import bundle
from rtp.gates.bundle import Finding

HINTS = {"corpus/missing": "ship a spec, a suite or a run that carries this value"}

RANKS = ("scalar", "vector", "matrix")  # by the number of dimensions; three or more is batched
LEVEL = {"lean_exact": "certified", "lean_interval": "enclosed"}  # as `contract.level` computes it


def values(model: type[contract.Base], field: str) -> tuple[str, ...]:
    """The values one field of the contract takes, in the order its `Literal` declares them."""
    return get_args(model.model_fields[field].annotation)


# read from the contract, so a value added there is an axis here without a second list
AXES: dict[str, tuple[str, ...]] = {
    "evidence": get_args(contract.Evidence),
    "reason": values(contract.Variant, "reason"),
    "kind": values(contract.Clause, "kind"),
    "status": values(contract.Property, "status"),
    "level": tuple(LEVEL.values()),
    "format": values(contract.Vectors, "format"),
    "outcome": get_args(contract.Outcome),
    "mode": values(contract.Verdict, "mode"),
    "port": (*RANKS, "batched", "state"),
}


def texts(parts: list[object], key: str) -> set[str]:
    """The values one key holds across a list of parts, anything that is no string skipped."""
    return {v for p in parts if (v := bundle.txt(p, key)) is not None}


def ports(spec: object) -> set[str]:
    """What a signature's ports cover: a rank class each, a state port its own value too."""
    out: set[str] = set()
    sig = bundle.obj(spec, "signature")
    for key in ("inputs", "parameters", "outputs"):
        for p in bundle.lst(sig, key):
            rank = len(bundle.lst(p, "shape"))
            out.add(RANKS[rank] if rank < len(RANKS) else "batched")
            if bundle.txt(p, "role") == "state":
                out.add("state")
    return out


def covered(bundles: list[bundle.Bundle]) -> dict[str, set[str]]:
    """Every value the corpus covers, by axis."""
    out: dict[str, set[str]] = {axis: set() for axis in AXES}
    for b in bundles:
        for name, doc in b.docs.items():
            of = bundle.kind(name)
            if of == "spec":
                clauses = bundle.lst(doc, "clauses")
                out["evidence"] |= texts(clauses, "evidence")
                out["kind"] |= texts(clauses, "kind")
                out["reason"] |= texts(bundle.lst(doc, "variants"), "reason")
                out["status"] |= texts(bundle.lst(doc, "properties"), "status")
                out["port"] |= ports(doc)
            if of == "vectors":
                out["format"] |= texts([doc], "format")
                out["level"] |= {LEVEL[e] for e in texts([doc], "engine") if e in LEVEL}
            if of == "verdict":
                out["outcome"] |= texts([doc], "outcome")
                out["mode"] |= texts([doc], "mode")
    return out


def gate(bundles: list[bundle.Bundle]) -> list[Finding]:
    got = covered(bundles)
    return [
        Finding("corpus/missing", "specs.json", f"no spec covers {axis} {value}")
        for axis, values in AXES.items()
        for value in values
        if value not in got[axis]
    ]
