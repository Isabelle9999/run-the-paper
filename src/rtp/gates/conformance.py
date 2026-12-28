"""The conformance gate: a verdict names the evidence it was judged on, and its outcome its fields.

`rtp conform` writes a verdict beside the capture or the run record it judged, so the evidence is
here to read again: a white verdict names a capture of `captures/` and a black one a run record,
each by the digest of its text, and the record is of the spec, the suite and the target the
verdict names; a white verdict names too the run record of the same target, format and ports
its capture was judged beside, whose outputs its graph must enclose; every file of `captures/`
is such a record, and one a verdict names. Every verdict judges the default suite `latest.json`
names, the one `rtp_conform` binds a record to, so a verdict left on a suite an engine change
superseded, or pointed at another assignment's suite, is refused; but a verdict judged at an
assignment (`at`), which is not the default and whose suite is the committed suite of exactly
that assignment, as `rtp conform --at` writes it. The rest
re-expresses over the raw documents what the conformance checker decides about an outcome's
fields: a judged outcome names its suite and was not judged on a record that holds no graph or no
output, nor on a run whose target raised on a case its suite judges, a black one is never
`structural`, an unsupported one names its reason and no tolerance, a variant verdict pins every
declared variant at an assignment other than the default, a localization is a node of every graph
of the capture with that node's code, its alternatives other clauses of the spec, each once,
beside its clause, `consistent` is the suite's enclosure, every enclosure
under `within_sound` at the width of the suite it names, a `structural` the separation
`apart_sound` proves, a variant's enclosure is a committed suite of its own assignment, no verdict
is `numerical`, for no theorem bounds the IEEE comparison and
`rtp_conform` prints none, and no two verdicts of one record contradict each other. Whether the
code computes what the verdict says is the checker's answer, which this gate never recomputes: it
runs no Lean.
"""

import contextlib
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

from rtp import migrate
from rtp.gates import binding, bundle, structure, vectors
from rtp.gates.bundle import Finding

HINTS = {
    "conformance/evidence": "run rtp conform again: a verdict sits beside the record it judged",
    "conformance/outcome": "a verdict judges the default suite latest.json names, a judged outcome"
    " names it and every judged case returned, a black one is never structural",
    "conformance/assignment": "a variant verdict pins every variant, and not at the default",
    "conformance/localization": "localize at a node of the capture's graphs, with its code",
    "conformance/alternatives": "the alternatives are other clauses of the spec, each named once,"
    " beside the clause",
    "conformance/tolerance": "consistent and variant are a suite's enclosure under within_sound"
    " at its width, structural is apart_sound, none is numerical",
    "conformance/contradiction": "a record has one verdict, or one variant verdict per assignment",
    "conformance/at": "a verdict judged at an assignment names one other than the default, and"
    " judges the committed suite of exactly that assignment",
}

JUDGED = ("consistent", "numerical", "structural", "variant")
RECORD = {"white": "capture", "black": "run"}  # the record each mode judges
BOUND = {  # the tolerance source of an outcome in a mode
    ("white", "consistent"): "enclosure",
    ("black", "consistent"): "enclosure",
    ("white", "structural"): "proved_bound",
    ("white", "variant"): "enclosure",
    ("black", "variant"): "enclosure",
}
PROVED = "RunThePaper.Conform.apart_sound"  # the bound of a white structural verdict
WITHIN = "RunThePaper.Conform.within_sound"  # the theorem an enclosure's comparison rests on
HELD = re.compile(r"(capture|run)\.[0-9a-f]{64}\.json")  # what rtp conform writes to captures/


def records(folder: Path) -> dict[str, tuple[str, object]]:
    """Every file of `captures/` by name: the digest of its text as git stores it, line ends lf,
    and what it parses to or none."""
    out: dict[str, tuple[str, object]] = {}
    for p in sorted((folder / bundle.CAPTURES).glob("*")):
        if not p.is_file():
            continue
        data, doc = p.read_bytes(), None
        with contextlib.suppress(ValueError):  # no json, a repeated key, no utf-8
            doc = json.loads(data, object_pairs_hook=migrate.unique)
        stored = data.replace(b"\r\n", b"\n").removesuffix(b"\n")  # git stores lf
        out[p.name] = (hashlib.sha256(stored).hexdigest(), doc)
    return out


def get(doc: object, key: str) -> object:
    """the value at a key, none when the key is missing or the document is no object"""
    return doc.get(key) if isinstance(doc, dict) else None


def evidence(
    doc: object, held: dict[str, tuple[str, object]], path: str
) -> tuple[list[Finding], object]:
    """The record a verdict judged, and how the verdict fails to name it."""
    mode, h = bundle.txt(doc, "mode"), bundle.txt(doc, "inputsHash")
    if mode not in RECORD:  # the schema gate's
        return [], None
    name = f"{RECORD[mode]}.{h}.json"
    if h is None or name not in held:
        says = f"captures/ holds no {RECORD[mode]} of the inputs hash {h}"
        return [Finding("conformance/evidence", path, says)], None
    digest, rec = held[name]
    out = []
    if digest != h:
        out.append(Finding("conformance/evidence", path, f"captures/{name} hashes to {digest}"))
    if mode == "white" and get(doc, "captureHash") != h:
        says = f"the capture hash {get(doc, 'captureHash')} is not the inputs hash {h}"
        out.append(Finding("conformance/evidence", path, says))
    out += [
        Finding("conformance/evidence", path, f"captures/{name} names another {key}")
        for key in ("specHash", "vectorsHash", "target")
        if get(rec, key) != get(doc, key)
    ]
    return out + beside(doc, rec, held, path), rec


def beside(
    doc: object, rec: object, held: dict[str, tuple[str, object]], path: str
) -> list[Finding]:
    """A white verdict names the run record its capture was judged beside: committed under the
    digest of its text, of the verdict's spec, suite and target, and of the capture's format and
    ports, the same target run as a black box."""
    if bundle.txt(doc, "mode") != "white":
        return []
    h = bundle.txt(doc, "runHash")
    name = f"run.{h}.json"
    if h is None or name not in held:
        says = f"captures/ holds no run of the run hash {h}"
        return [Finding("conformance/evidence", path, says)]
    digest, run = held[name]
    out = []
    if digest != h:
        out.append(Finding("conformance/evidence", path, f"captures/{name} hashes to {digest}"))
    out += [
        Finding("conformance/evidence", path, f"captures/{name} names another {key}")
        for key in ("specHash", "vectorsHash", "target")
        if get(run, key) != get(doc, key)
    ]
    out += [
        Finding("conformance/evidence", path, f"captures/{name} has another {key} than the capture")
        for key in ("format", "ports")
        if get(run, key) != get(rec, key)
    ]
    return out


def raised(rec: object, suites: dict[str | None, object]) -> int | None:
    """the first case a run's target raised on that its suite judges, every case judged when the
    suite is not held; none when there is no such case"""
    cases = bundle.lst(suites.get(bundle.txt(rec, "vectorsHash")), "cases")
    for k, o in enumerate(bundle.lst(rec, "outputs")):
        if get(o, "reason") is not None and (k >= len(cases) or bundle.obj(cases[k], "outputs")):
            return k
    return None


def default(b: bundle.Bundle) -> str | None:
    """the hash of the suite `latest.json` names, none when it names no suite"""
    name = bundle.txt(b.docs.get(bundle.LATEST), "vectors")
    return name.split(".")[1] if name is not None and bundle.kind(name) == "vectors" else None


def outcome(
    doc: object, rec: object, suites: dict[str | None, object], d: str | None, path: str
) -> list[Finding]:
    """Every verdict judges the default suite `d`, but one judged at an assignment (`at`); a
    judged outcome names its suite and had something to judge, an unsupported one a reason."""
    o, vh = bundle.txt(doc, "outcome"), bundle.txt(doc, "vectorsHash")
    out = []
    if vh != d and get(doc, "at") is None:
        says = f"the verdict judges the suite {vh}, not the default suite {d} latest.json names"
        out.append(Finding("conformance/outcome", path, says))
    if o in JUDGED and vh is None:
        out.append(Finding("conformance/outcome", path, f"a {o} verdict names no suite"))
    if o == "unsupported" and bundle.txt(doc, "reason") is None:
        out.append(Finding("conformance/outcome", path, "an unsupported verdict names no reason"))
    if o == "unsupported" and get(doc, "tolerance") is not None:
        out.append(Finding("conformance/outcome", path, "an unsupported verdict has a tolerance"))
    if (bundle.txt(doc, "mode"), o) == ("black", "structural"):
        says = "a black verdict is structural: with no graph a numerical difference looks alike"
        out.append(Finding("conformance/outcome", path, says))
    if o in JUDGED and (get(rec, "rejection") is not None or get(rec, "reason") is not None):
        says = f"a {o} verdict on a record that holds no graph or no output"
        out.append(Finding("conformance/outcome", path, says))
    k = raised(rec, suites) if bundle.txt(doc, "mode") == "black" else None
    if o in JUDGED and k is not None:
        says = f"a {o} verdict on a run whose target raised on case {k + 1}"
        out.append(Finding("conformance/outcome", path, says))
    return out


def assignment(doc: object, spec: object, path: str) -> list[Finding]:
    """A variant verdict pins every declared variant, at an assignment other than the default."""
    if bundle.txt(doc, "outcome") != "variant" or spec is None:
        return []
    assigned = bundle.obj(doc, "assignment")
    out = [
        Finding("conformance/assignment", path, f"{v} is declared and not pinned")
        for v in structure.options(spec)
        if v not in assigned
    ]
    vs = bundle.lst(spec, "variants")
    defaults = {bundle.txt(v, "id"): bundle.txt(v, "default") for v in vs}
    if assigned == defaults and None not in defaults.values():
        out.append(Finding("conformance/assignment", path, "the assignment is the default"))
    return out


def at(doc: object, spec: object, suites: dict[str | None, object], path: str) -> list[Finding]:
    """A verdict judged at an assignment names one that is not the default, and its suite is a
    committed suite of exactly that assignment."""
    a = get(doc, "at")
    if a is None:
        return []
    vs = bundle.lst(spec, "variants")
    defaults = {bundle.txt(v, "id"): bundle.txt(v, "default") for v in vs}
    out = []
    if spec is not None and a == defaults:
        says = "the verdict is judged at the default assignment"
        out.append(Finding("conformance/at", path, says))
    vh = bundle.txt(doc, "vectorsHash")
    if not isinstance(a, dict) or not a or bundle.obj(suites.get(vh), "assignment") != a:
        says = f"the suite {vh} is no committed suite of the assignment it is judged at"
        out.append(Finding("conformance/at", path, says))
    return out


def localization(doc: object, rec: object, path: str) -> list[Finding]:
    """A white structural verdict localizes at a node, a node of every graph of the capture, names
    the clause the node realizes, and the code is that node's."""
    loc = bundle.obj(doc, "localization")
    white = (bundle.txt(doc, "mode"), bundle.txt(doc, "outcome")) == ("white", "structural")
    if white and type(loc.get("node")) is not int:
        says = "a white structural verdict localizes at no node"
        return [Finding("conformance/localization", path, says)]
    if white and bundle.txt(loc, "clause") is None:
        says = "a white structural verdict names no clause"
        return [Finding("conformance/localization", path, says)]
    if not loc or rec is None:  # nothing localized, or no record to read: evidence reports it
        return []
    node, code = loc.get("node"), loc.get("code")
    nodes = [bundle.lst(g, "nodes") for g in bundle.lst(rec, "graphs")]
    if not nodes or type(node) is not int or not all(0 <= node < len(ns) for ns in nodes):
        says = f"node {node} is no node of every graph of the capture"
        return [Finding("conformance/localization", path, says)]
    codes = sorted(
        {f"{bundle.txt(n[node], 'aten')} at {bundle.txt(n[node], 'source')}" for n in nodes}
    )
    if codes != [code]:
        says = f"node {node} is {' and '.join(codes)}, not {code}"
        return [Finding("conformance/localization", path, says)]
    return []


def alternatives(doc: object, spec: object, path: str) -> list[Finding]:
    """The alternatives of a localization, the clauses computed inside its clause with no value
    the clause map checks, are clauses of the spec, at least one, each once, none the clause it
    names, and only beside a clause; with no one spec to read, no id is checked against it."""
    loc = bundle.obj(doc, "localization")
    if "alternatives" not in loc:
        return []
    alts, clause = loc["alternatives"], bundle.txt(loc, "clause")
    says = []
    if not isinstance(alts, list) or not alts:
        says.append("the localization names no alternative")
    else:
        known = structure.part_ids(spec, "clauses") if spec is not None else alts
        says += [f"{a} is no clause of the spec" for a in alts if a not in known]
        says += ["an alternative repeats"] if len({json.dumps(a) for a in alts}) < len(alts) else []
        says += [f"the clause {clause} is among its alternatives"] if clause in alts else []
    if clause is None:
        says.append("the localization names alternatives and no clause")
    return [Finding("conformance/alternatives", path, s) for s in says]


def width(suite: object) -> str | None:
    """the widest enclosure a suite writes, zero when it writes none, as `rtp_conform` records it;
    none when a bound is no rational the contract takes or the bounds do not pair"""
    w = Fraction(0)
    for c in bundle.lst(suite, "cases"):
        for e in bundle.obj(c, "outputs").values():
            lo, hi = bundle.lst(e, "lo"), bundle.lst(e, "hi")
            if len(lo) != len(hi):
                return None
            for x, y in zip(lo, hi, strict=True):
                a, b = vectors.rat(x), vectors.rat(y)
                if a is None or b is None:
                    return None
                w = max(w, b - a)
    return str(w)


def tolerance(doc: object, suites: dict[str | None, object], path: str) -> list[Finding]:
    """The tolerance an outcome is judged with: its source, and the suite or the bound it names.

    An enclosure names `within_sound`, the output within twice the suite's width of the spec's
    value, and that width, the widest enclosure of the committed suite its id names. A variant's
    enclosure is a suite committed beside the verdict, of the verdict's assignment and not the
    default suite: `rtp conform` writes the suite of every assignment it reports. A numerical
    verdict has no tolerance the producer writes, whatever it names or none: no theorem bounds the
    IEEE comparison, so `rtp_conform` prints no numerical verdict.
    """
    tol = bundle.obj(doc, "tolerance")
    o, src, i = bundle.txt(doc, "outcome"), bundle.txt(tol, "source"), bundle.txt(tol, "id")
    vh, mo = bundle.txt(doc, "vectorsHash"), (bundle.txt(doc, "mode"), o)
    out = []
    if o == "numerical":
        says = f"a {mo[0]} verdict is numerical: no theorem bounds the IEEE comparison"
        out.append(Finding("conformance/tolerance", path, says))
    if not tol:
        return out
    if mo in BOUND and src != BOUND[mo]:
        says = f"a {mo[0]} {o} verdict's tolerance is {src}, not {BOUND[mo]}"
        out.append(Finding("conformance/tolerance", path, says))
    if src == "enclosure" and o != "variant" and i != vh:
        out.append(
            Finding("conformance/tolerance", path, f"the enclosure {i} is not the suite {vh}")
        )
    own = i in suites and bundle.obj(suites[i], "assignment") == bundle.obj(doc, "assignment")
    if src == "enclosure" and o == "variant" and (i == vh or not own):
        says = f"the enclosure {i} is no suite of the verdict's assignment"
        out.append(Finding("conformance/tolerance", path, says))
    if src == "enclosure" and get(tol, "theorem") != WITHIN:
        says = f"the enclosure rests on {get(tol, 'theorem')}, not {WITHIN}"
        out.append(Finding("conformance/tolerance", path, says))
    w = width(suites[i]) if i in suites else None
    if src == "enclosure" and (w is None or get(tol, "width") != w):
        says = f"the width {get(tol, 'width')} is not the widest enclosure of a committed suite {i}"
        out.append(Finding("conformance/tolerance", path, says))
    if src == "proved_bound" and i != PROVED:
        says = f"the bound {i} is not {PROVED}"
        out.append(Finding("conformance/tolerance", path, says))
    return out


def contradiction(
    doc: object, seen: dict[tuple[str, str], list[tuple[str, object, str]]], name: str, path: str
) -> list[Finding]:
    """Of one record `rtp_conform` prints one verdict, or one variant per assignment: a verdict
    on the capture or the inputs of a verdict read before it is any other pair."""
    o = bundle.txt(doc, "outcome") or ""
    a = get(doc, "assignment")
    out: list[Finding] = []
    for key in ("captureHash", "inputsHash"):
        h = bundle.txt(doc, key)
        if h is None:
            continue
        for was, at, other in seen.setdefault((key, h), []):
            if not out and (o != "variant" or was != "variant" or at == a):
                says = f"{other} says {was} of the same {key} {h}"
                out.append(Finding("conformance/contradiction", path, says))
        seen[key, h].append((o, a, name))
    return out


def unjudged(b: bundle.Bundle, held: dict[str, tuple[str, object]]) -> list[Finding]:
    """Every file of `captures/` is a capture or a run record by its name, an object, and named
    by a verdict of its mode, or a run record by the white verdict judged beside it: nothing else
    sits there ungated."""
    verdicts = [d for n, d in b.docs.items() if bundle.kind(n) == "verdict"]
    named = {
        f"{RECORD[m]}.{h}.json"
        for d in verdicts
        if (m := bundle.txt(d, "mode")) in RECORD and (h := bundle.txt(d, "inputsHash"))
    }
    named |= {
        f"run.{h}.json"
        for d in verdicts
        if bundle.txt(d, "mode") == "white" and (h := bundle.txt(d, "runHash"))
    }
    out = []
    for name, (_, doc) in held.items():
        path, at = bundle.at(b, f"{bundle.CAPTURES}/{name}"), f"captures/{name}"
        says = [
            f"{at} is named as no capture or run record" if not HELD.fullmatch(name) else "",
            f"{at} holds no record" if not isinstance(doc, dict) else "",
            f"no verdict names {at}" if name not in named else "",
        ]
        out += [Finding("conformance/evidence", path, s) for s in says if s]
    return out


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    spec = b.docs[specs[0]] if len(specs) == 1 else None  # the schema gate reports the count
    suites = {binding.content(d): d for n, d in b.docs.items() if bundle.kind(n) == "vectors"}
    held, d = records(b.folder), default(b)
    seen: dict[tuple[str, str], list[tuple[str, object, str]]] = {}
    out: list[Finding] = []
    for name in sorted(b.docs):
        if bundle.kind(name) != "verdict":
            continue
        doc, path = b.docs[name], bundle.at(b, name)
        found, rec = evidence(doc, held, path)
        out += found + outcome(doc, rec, suites, d, path) + assignment(doc, spec, path)
        out += at(doc, spec, suites, path)
        out += localization(doc, rec, path) + alternatives(doc, spec, path)
        out += tolerance(doc, suites, path) + contradiction(doc, seen, name, path)
    return out + unjudged(b, held)
