"""The vectors gate: a suite's cases are the signature's ports, its outputs enclosures it can hold.

A client feeds a case's inputs to a function, one keyword argument per port, and judges what comes
back against the case's bounds, so a suite is only as good as these: every input port the
signature declares (its inputs and its parameters) and no other, each tensor filling its shape at
the rank and the fixed sizes its port declares, every symbolic dimension one size across the ports
of a case, an output for every declared output or for none (only a singular case may have none),
and every enclosure ordered and filling its shape. The drawn cases come first and one case per
singular input the generator names last, so a suite has at least as many cases as singular names.
The engine is part of what a suite claims:
`lean_exact` is the certified level, so it writes points, at format `exact`; only the interval
engine widens. A field of the wrong type and a string that is no rational the contract takes are
skipped here: the schema gate reports them. Which variants a suite assigns is the structure gate's.
"""

from fractions import Fraction
from math import prod

from pydantic import TypeAdapter

from rtp import contract
from rtp.gates import bundle
from rtp.gates.bundle import Finding

HINTS = {
    "vectors/enclosure": "write the suite again: every bound pair ordered, one per entry",
    "vectors/shape": "feed every port the signature declares and no other, at its shape",
    "vectors/engine": "the exact engine writes points at format exact; widen with lean_interval",
    "vectors/unjudged": "write the suite again: each drawn case with its output, the singular last",
}

RAT = TypeAdapter(contract.Rat)


def rat(x: object) -> Fraction | None:
    """A bound as the contract reads it, none when it is no rational the contract takes."""
    if not isinstance(x, str):
        return None
    try:
        return Fraction(RAT.validate_python(x))
    except ValueError:  # the schema gate reports it
        return None


def nats(x: object) -> list[int] | None:
    """A shape as sizes, none when it is anything but a list of sizes."""
    if not isinstance(x, list) or not all(type(d) is int and d >= 0 for d in x):
        return None
    return x


def fills(t: object, key: str) -> bool:
    """The entries at a key fill the shape, or one of the two is not there to compare."""
    if not isinstance(t, dict):
        return True
    sizes, data = nats(t.get("shape")), t.get(key)
    return sizes is None or not isinstance(data, list) or len(data) == prod(sizes)


def ports(sig: object, *keys: str) -> dict[str, list[object]]:
    """The declared shape of every port of the lists named, by port name."""
    return {
        n: bundle.lst(p, "shape")
        for key in keys
        for p in bundle.lst(sig, key)
        if (n := bundle.txt(p, "name")) is not None
    }


def bounds(path: str, at: str, outs: dict[str, object], exact: bool) -> list[Finding]:
    """Every output an ordered enclosure filling its shape, and a point when the engine is exact."""
    out = []
    for name, e in outs.items():
        if not (fills(e, "lo") and fills(e, "hi")):
            out.append(Finding("vectors/enclosure", path, f"{at}: {name}'s bounds miss its shape"))
        lo, hi = bundle.lst(e, "lo"), bundle.lst(e, "hi")
        pairs = [
            (a, b)
            for x, y in zip(lo, hi, strict=False)
            if (a := rat(x)) is not None and (b := rat(y)) is not None
        ]
        if any(a > b for a, b in pairs):
            out.append(Finding("vectors/enclosure", path, f"{at}: {name} has an empty enclosure"))
        if exact and any(a != b for a, b in pairs):
            out.append(Finding("vectors/engine", path, f"{at}: the exact engine widened {name}"))
    return out


def shapes(
    path: str,
    at: str,
    given: dict[str, object],
    declared: dict[str, list[object]],
    sizes: dict[str, int],
) -> list[Finding]:
    """Every tensor at the rank and the fixed sizes its port declares, a symbolic size one size."""
    out = []
    for name, t in given.items():
        shape = nats(t.get("shape") if isinstance(t, dict) else None)
        want = declared.get(name)
        if shape is None or want is None:
            continue
        if len(shape) != len(want):
            says = f"{at}: {name} has rank {len(shape)}, not {len(want)}"
            out.append(Finding("vectors/shape", path, says))
            continue
        for d, w in zip(shape, want, strict=True):
            if isinstance(w, str) and sizes.setdefault(w, d) != d:
                says = f"{at}: {name} has {w} = {d}, another port {sizes[w]}"
                out.append(Finding("vectors/shape", path, says))
            elif type(w) is int and w != d:
                out.append(Finding("vectors/shape", path, f"{at}: {name} has size {d}, not {w}"))
    return out


def ported(path: str, at: str, c: object, sig: object) -> list[Finding]:
    """One case's tensors against the signature: the ports it declares, at their shapes."""
    ins, outs = ports(sig, "inputs", "parameters"), ports(sig, "outputs")
    given, got = bundle.obj(c, "inputs"), bundle.obj(c, "outputs")
    out = [
        Finding("vectors/shape", path, f"{at}: {n} is no input the signature declares")
        for n in given
        if n not in ins
    ]
    out += [
        Finding("vectors/shape", path, f"{at}: the input {n} is missing")
        for n in ins
        if n not in given
    ]
    out += [
        Finding("vectors/shape", path, f"{at}: the data of {n} does not fill its shape")
        for n, t in given.items()
        if not fills(t, "data")
    ]
    out += [
        Finding("vectors/shape", path, f"{at}: {n} is no output the signature declares")
        for n in got
        if n not in outs
    ]
    missing = [n for n in outs if n not in got]
    if got and missing:  # a case with no output is unjudged, one with some is judged in part
        out.append(Finding("vectors/shape", path, f"{at}: no output {', '.join(missing)}"))
    sizes: dict[str, int] = {}
    return out + shapes(path, at, given, ins, sizes) + shapes(path, at, got, outs, sizes)


def unjudged(path: str, cases: list[object], singular: list[object]) -> list[Finding]:
    """Every drawn case with an output; only the singular cases, the last ones, may have none."""
    k = len(cases) - len(singular)
    if k < 0:
        says = f"{len(cases)} cases for the generator's {len(singular)} singular inputs"
        return [Finding("vectors/unjudged", path, says)]
    return [
        Finding("vectors/unjudged", path, f"case {i}: a drawn case with no expected output")
        for i, c in enumerate(cases[:k])
        if isinstance(c, dict) and c.get("outputs") == {}  # else the schema gate's
    ]


def suite(doc: object, spec: object, path: str) -> list[Finding]:
    """One suite: its engine and format agree, and every case encloses at the signature's ports."""
    exact = bundle.txt(doc, "engine") == "lean_exact"
    fmt = bundle.txt(doc, "format")
    out = []
    if exact and fmt is not None and fmt != "exact":
        out.append(Finding("vectors/engine", path, f"the exact engine judged at format {fmt}"))
    cases = bundle.lst(doc, "cases")
    out += unjudged(path, cases, bundle.lst(bundle.obj(doc, "generator"), "singular"))
    sig = bundle.obj(spec, "signature")
    for k, c in enumerate(cases):
        out += bounds(path, f"case {k}", bundle.obj(c, "outputs"), exact)
        fed = isinstance(c, dict) and isinstance(c.get("inputs"), dict)  # else the schema gate's
        if sig and fed:  # with no one spec, or a spec with no signature, no ports to read
            out += ported(path, f"case {k}", c, sig)
    return out


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    spec = b.docs[specs[0]] if len(specs) == 1 else None  # the schema gate reports the count
    return [
        f
        for name in sorted(b.docs)
        if bundle.kind(name) == "vectors"
        for f in suite(b.docs[name], spec, bundle.at(b, name))
    ]
