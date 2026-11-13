"""The conformance gate: a verdict names the evidence it was judged on, and its outcome its fields.

`rtp conform` writes a verdict beside the capture or the run record it judged, so the evidence is
here to read again: a white verdict names a capture of `captures/` and a black one a run record,
each by the digest of its text, and the record is of the spec, the suite and the target the
verdict names. The rest re-expresses over the raw documents what the conformance checker decides
about an outcome's fields: a judged outcome names its suite and was not judged on a record that
holds no graph or no output, an unsupported one names its reason and no tolerance, a variant
verdict pins every declared variant at an assignment other than the default, a localization is a
node of every graph of the capture with that node's code, `consistent` is the suite's enclosure,
`numerical` and `structural` a bound proved in `RunThePaper.Conform`, and a variant's enclosure
is the suite of its own assignment. Whether the code computes what the verdict says is the
checker's answer, which this gate never recomputes: it runs no Lean.
"""

import contextlib
import hashlib
import json
import re
from pathlib import Path

from rtp import migrate
from rtp.gates import binding, bundle, structure
from rtp.gates.bundle import Finding

HINTS = {
    "conformance/evidence": "run rtp conform again: a verdict sits beside the record it judged",
    "conformance/outcome": "a judged outcome names its suite; an unsupported one only its reason",
    "conformance/assignment": "a variant verdict pins every variant, and not at the default",
    "conformance/localization": "localize at a node of the capture's graphs, with its code",
    "conformance/tolerance": "consistent is the suite's enclosure; a bound is proved in Conform",
}

JUDGED = ("consistent", "numerical", "structural", "variant")
RECORD = {"white": "capture", "black": "run"}  # the record each mode judges
BOUND = {"consistent": "enclosure", "numerical": "proved_bound", "structural": "proved_bound"}
PROVED = "RunThePaper.Conform."  # where every bound a verdict names is proved
HEX = re.compile(r"[0-9a-f]{64}")


def records(folder: Path) -> dict[str, tuple[str, object]]:
    """Every file of `captures/` by name: the digest of its text, and what it parses to or none."""
    out: dict[str, tuple[str, object]] = {}
    for p in sorted((folder / bundle.CAPTURES).glob("*")):
        if not p.is_file():
            continue
        data, doc = p.read_bytes(), None
        with contextlib.suppress(ValueError):  # no json, a repeated key, no utf-8
            doc = json.loads(data, object_pairs_hook=migrate.unique)
        out[p.name] = (hashlib.sha256(data.removesuffix(b"\n")).hexdigest(), doc)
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
    return out, rec


def outcome(doc: object, rec: object, path: str) -> list[Finding]:
    """A judged outcome names its suite and had something to judge, an unsupported one a reason."""
    o = bundle.txt(doc, "outcome")
    out = []
    if o in JUDGED and bundle.txt(doc, "vectorsHash") is None:
        out.append(Finding("conformance/outcome", path, f"a {o} verdict names no suite"))
    if o == "unsupported" and bundle.txt(doc, "reason") is None:
        out.append(Finding("conformance/outcome", path, "an unsupported verdict names no reason"))
    if o == "unsupported" and get(doc, "tolerance") is not None:
        out.append(Finding("conformance/outcome", path, "an unsupported verdict has a tolerance"))
    if o in JUDGED and (get(rec, "rejection") is not None or get(rec, "reason") is not None):
        says = f"a {o} verdict on a record that holds no graph or no output"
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


def localization(doc: object, rec: object, path: str) -> list[Finding]:
    """A localized node is a node of every graph of the capture, and the code is that node's."""
    loc = bundle.obj(doc, "localization")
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


def tolerance(doc: object, suites: dict[str | None, object], path: str) -> list[Finding]:
    """The tolerance an outcome is judged with: its source, and the suite or the bound it names.

    A variant's enclosure is the suite of its own assignment; the suites committed are the default
    and each single-variant deviation, so a suite of another assignment may be absent here, and is
    then judged only as a digest that is not the default suite's.
    """
    tol = bundle.obj(doc, "tolerance")
    if not tol:
        return []
    o, src, i = bundle.txt(doc, "outcome"), bundle.txt(tol, "source"), bundle.txt(tol, "id")
    vh = bundle.txt(doc, "vectorsHash")
    out = []
    if o in BOUND and src != BOUND[o]:
        says = f"a {o} verdict's tolerance is {src}, not {BOUND[o]}"
        out.append(Finding("conformance/tolerance", path, says))
    if src == "enclosure" and o != "variant" and i != vh:
        out.append(
            Finding("conformance/tolerance", path, f"the enclosure {i} is not the suite {vh}")
        )
    other = i in suites and bundle.obj(suites[i], "assignment") != bundle.obj(doc, "assignment")
    if src == "enclosure" and o == "variant" and (i == vh or not HEX.fullmatch(i or "") or other):
        says = f"the enclosure {i} is no suite of the verdict's assignment"
        out.append(Finding("conformance/tolerance", path, says))
    if src == "proved_bound" and not (i or "").startswith(PROVED):
        says = f"the bound {i} is no theorem of {PROVED.removesuffix('.')}"
        out.append(Finding("conformance/tolerance", path, says))
    return out


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    spec = b.docs[specs[0]] if len(specs) == 1 else None  # the schema gate reports the count
    suites = {binding.content(d): d for n, d in b.docs.items() if bundle.kind(n) == "vectors"}
    held = records(b.folder)
    out: list[Finding] = []
    for name in sorted(b.docs):
        if bundle.kind(name) != "verdict":
            continue
        doc, path = b.docs[name], bundle.at(b, name)
        found, rec = evidence(doc, held, path)
        out += found + outcome(doc, rec, path) + assignment(doc, spec, path)
        out += localization(doc, rec, path) + tolerance(doc, suites, path)
    return out
