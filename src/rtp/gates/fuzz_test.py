"""Property-based fuzzing of the gates: drawn spec folders and drawn single-field edits.

A tamper test breaks what its author thought of; a generator does not know what it drew, so a
drawn folder is evidence that no gate invents a finding, and a drawn edit is evidence that the
gate the plan assigns to that edit catches it. Every document is drawn valid and written the way
a producer writes it, canonical text named by its own hash, so the folder a gate reads here has
the shape of a folder of `artifacts/`.

Each test carries its own settings instead of registering a profile: property_test.py already
registers `check` for the suite, and cosmic-ray runs this folder under a 60 s timeout per mutant,
so the draws are few and the same every run.
"""

import json
import tempfile
from collections.abc import Callable
from fractions import Fraction
from math import prod
from pathlib import Path
from typing import Any, NamedTuple

from hypothesis import assume, given, settings
from hypothesis import strategies as st

from rtp import contract, hash, migrate
from rtp.capture import graph
from rtp.gates import binding, bundle, conformance, provenance, store, structure, vectors
from rtp.run import record

PINS = provenance.pins(provenance.ROOT)  # the pins a spec records to pass provenance
HEX = "a" * 64
NOWHERE = "nowhere"  # longer than any drawn name: no part and no option is ever this
Edit = Callable[[Path], None]

NAMES = st.text("abcxyz", min_size=1, max_size=4)
WORDS = st.text("lmno pq", min_size=1, max_size=8)  # prose: no digit, and no drawn name in it
UPPER = st.text("ABZ", min_size=1, max_size=2)
IDS = st.lists(st.text("abz09", min_size=1, max_size=3), min_size=1, max_size=2).map("-".join)
LEAN_TERMS = st.builds(lambda u, n: f"RunThePaper.{u}.{n}", UPPER, NAMES)
LOCATORS = st.builds(lambda w: "sec. " + w, WORDS)
HASHES = st.sampled_from("0123456789abcdef").map(lambda c: c * 64)  # never an empty quote's hash
PAPERS = st.builds(lambda t, u, v: {"title": t, "url": u, "version": v}, WORDS, WORDS, WORDS)
AXIOMS = st.lists(st.sampled_from(sorted(contract.AXIOMS)), max_size=3, unique=True)
RATS = st.sampled_from(("0", "1", "-1", "1/2", "-3/4"))  # rationals in lowest terms
WIDTHS = (Fraction(0), Fraction(1, 8), Fraction(1))  # only the interval engine draws past zero

OPTIONS = ("true", "false", "none", "token", "1/5")
KINDS = ("definition", "equation", "constraint", "step", "hyperparameter")
EVIDENCE = ("paper_supported", "inferred", "ambiguous", "unresolved", "delegated")
OUTCOMES = ("consistent", "numerical", "structural", "variant", "unsupported")


class Folder(NamedTuple):
    """One drawn spec: the entry a runner reads it through, its documents by kind, the capture
    or run record its verdict judged and the run a white verdict's capture is judged beside, by
    their kind, and the suite of a variant verdict's assignment beside the default one."""

    entry: contract.SpecEntry
    docs: dict[str, dict[str, Any]]
    records: dict[str, dict[str, Any]]
    suites: list[dict[str, Any]]


def put(path: Path, doc: object) -> None:
    """One document as a producer writes it: the canonical text plus one newline."""
    path.write_text(hash.canonical(doc) + "\n", encoding="utf-8", newline="\n")


def write(root: Path, drawn: Folder) -> Path:
    """A drawn folder on disk: each document named by its content hash, the verdict in the store
    and its record in `captures/`, every top-level document but a variant's suite named by
    latest."""
    folder = root / "artifacts" / drawn.entry.id.removeprefix("rtp:")
    sub = {"verdict": store.STORE, "capture": bundle.CAPTURES, "run": bundle.CAPTURES}
    for at in set(sub.values()):
        (folder / at).mkdir(parents=True)
    named: dict[str, str] = {}
    for of, doc in [*drawn.docs.items(), *drawn.records.items()]:
        name = f"{of}.{hash.sha256(hash.canonical(doc))}.json"
        put(folder / sub.get(of, "") / name, doc)
        if of not in sub:  # a reader starts at a spec, a suite or a card
            named[of] = name
    for doc in drawn.suites:
        put(folder / f"vectors.{hash.sha256(hash.canonical(doc))}.json", doc)
    put(folder / bundle.LATEST, named)
    return folder


def port(draw: st.DrawFn, name: str, role: str, least: int = 0) -> dict[str, Any]:
    return {
        "name": name,
        "shape": draw(st.lists(st.integers(least, 4) | NAMES, max_size=3)),
        "role": role,
    }


def signature(draw: st.DrawFn, full: bool) -> dict[str, Any]:
    """Port names unique across the inputs and the parameters, every role in its own list.

    `full` fixes no output size at zero, so every output of a case has an entry to edit.
    """
    ins = draw(st.lists(NAMES, min_size=1, max_size=3, unique=True))
    outs = draw(st.lists(NAMES, min_size=1, max_size=2, unique=True))
    params = [n for n in draw(st.lists(NAMES, max_size=2, unique=True)) if n not in ins]
    return {
        "inputs": [port(draw, n, draw(st.sampled_from(("input", "state")))) for n in ins],
        "parameters": [port(draw, n, "parameter") for n in params],
        "outputs": [
            port(draw, n, draw(st.sampled_from(("output", "state"))), int(full)) for n in outs
        ],
    }


def sized(shape: list[str | int], sizes: dict[str, int]) -> list[int]:
    return [sizes[d] if isinstance(d, str) else d for d in shape]


def case(
    draw: st.DrawFn, sig: dict[str, Any], exact: bool, full: bool, judged: bool
) -> dict[str, Any]:
    """One case of the signature: every input port, one size per symbolic dimension, and every
    output, or none when it is not `judged`; an exact case's outputs are points, an interval
    case's ordered bounds."""
    ports = sig["inputs"] + sig["parameters"] + sig["outputs"]
    dims = sorted({d for p in ports for d in p["shape"] if isinstance(d, str)})
    sizes = {d: draw(st.integers(int(full), 2)) for d in dims}
    ins = {}
    for p in sig["inputs"] + sig["parameters"]:
        shape = sized(p["shape"], sizes)
        n = prod(shape)
        ins[p["name"]] = {"shape": shape, "data": draw(st.lists(RATS, min_size=n, max_size=n))}
    outs = {}
    if judged or draw(st.booleans()):  # a singular case without outputs is unjudged
        for p in sig["outputs"]:
            shape = sized(p["shape"], sizes)
            n = prod(shape)
            lo = draw(st.lists(RATS, min_size=n, max_size=n))
            wide = st.just(Fraction(0)) if exact else st.sampled_from(WIDTHS)
            hi = [str(Fraction(x) + draw(wide)) for x in lo]
            outs[p["name"]] = {"shape": shape, "lo": lo, "hi": hi}
    return {"inputs": ins, "outputs": outs}


def variant(draw: st.DrawFn, vid: str) -> dict[str, Any]:
    options = draw(st.lists(st.sampled_from(OPTIONS), min_size=2, max_size=3, unique=True))
    return {
        "id": vid,
        "options": options,
        "default": draw(st.none() | st.sampled_from(options)),
        "reason": draw(st.sampled_from(("ambiguous", "stated", "implementation"))),
    }


def clause(draw: st.DrawFn, cid: str, quoting: bool) -> dict[str, Any]:
    """One clause; a spec's first quotes the paper and names a term, for the edits that need one,
    and a delegated one names the term of the function it delegates."""
    evidence = "paper_supported" if quoting else draw(st.sampled_from(EVIDENCE))
    termed = quoting or evidence == "delegated"
    lean = draw(LEAN_TERMS) if termed else draw(st.none() | LEAN_TERMS)
    return {
        "id": cid,
        "kind": draw(st.sampled_from(KINDS)),
        "text": draw(WORDS),
        "source": {"locator": draw(LOCATORS), "quoteHash": draw(HASHES)},
        "evidence": evidence,
        "lean": None if evidence == "unresolved" else lean,
        "variants": [],
    }


def prop(draw: st.DrawFn, pid: str, claimed: bool) -> dict[str, Any]:
    """One property; a spec's first is proved, so the edits about a proof have one to work on."""
    status = "proved" if claimed else draw(st.sampled_from(("proved", "stated", "refuted")))
    return {
        "id": pid,
        "statement": draw(WORDS),
        "status": status,
        "axioms": draw(AXIOMS),
        "lean": draw(st.none() | LEAN_TERMS) if status == "stated" else draw(LEAN_TERMS),
    }


def assign(draw: st.DrawFn, vs: list[dict[str, Any]]) -> dict[str, str]:
    """One of its options per declared variant: a suite that leaves one open is a finding."""
    return {v["id"]: draw(st.sampled_from(v["options"])) for v in vs}


def suite(
    draw: st.DrawFn, of_spec: str, assignment: dict[str, str], sig: dict[str, Any], full: bool
) -> dict[str, Any]:
    """A vector suite of the drawn spec, its engine and its format agreeing.

    `full` draws an exact suite with a case, so every edit of a suite finds a point to widen. The
    drawn cases come first, each with its outputs, then one case per singular input, which may
    have none.
    """
    engine = "lean_exact" if full else draw(st.sampled_from(("lean_exact", "lean_interval")))
    exact = engine == "lean_exact"
    formats = ("exact",) if exact else ("exact", "binary32", "binary64")
    singular = draw(st.lists(WORDS, max_size=2))
    drawn = [case(draw, sig, exact, full, True) for _ in range(draw(st.integers(int(full), 2)))]
    return {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": of_spec,
        "assignment": assignment,
        "format": draw(st.sampled_from(formats)),
        "cases": drawn + [case(draw, sig, exact, full, full) for _ in singular],
        "generator": {
            "grid": draw(WORDS),
            "singular": singular,
            "seed": draw(st.integers(0, 99)),
        },
        "engine": engine,
    }


def chain(draw: st.DrawFn, ports: list[str]) -> dict[str, Any]:
    """One graph of a capture: an input node per port, then a chain of nodes from the first."""
    nodes: list[dict[str, Any]] = [
        {"id": k, "kind": "input", "parents": [], "shape": [], "aten": "", "source": "", "port": p}
        for k, p in enumerate(ports)
    ]
    for _ in range(draw(st.integers(0, 2))):
        aten, source = draw(st.sampled_from(("aten.exp.default", "aten.log.default"))), draw(WORDS)
        kind = aten.split(".")[1]
        step = {"kind": kind, "parents": [len(nodes) - 1], "shape": [], "aten": aten}
        nodes.append({"id": len(nodes), **step, "source": source})
    return {
        "shapes": {p: [] for p in ports},
        "nodes": nodes,
        "inputs": {p: k for k, p in enumerate(ports)},
        "output": len(nodes) - 1,
    }


def held(
    draw: st.DrawFn, mode: str, judged: bool, base: dict[str, Any], ports: list[str], cases: int
) -> tuple[str, dict[str, Any]]:
    """The record a verdict of a mode judged: a capture or a run, judgeable when `judged`."""
    shared = {**base, "format": draw(st.sampled_from(("binary32", "binary64")))}
    shared["ports"] = {p: p for p in ports}
    gave = judged or draw(st.booleans())
    if mode == "white":
        graphs = [chain(draw, ports)] if gave else None
        refused = None if gave else {"operator": draw(WORDS), "source": "", "reason": draw(WORDS)}
        return "capture", {**shared, "lowered": [], "graphs": graphs, "rejection": refused}
    outputs = [{"value": {"shape": [], "data": [draw(RATS)]}} for _ in range(cases)]
    return "run", {**shared, "outputs": outputs if gave else None, "reason": None if gave else "l"}


def verdict(
    draw: st.DrawFn,
    of_spec: str,
    of_suite: tuple[str, dict[str, Any]],
    spec: dict[str, Any],
    full: bool,
) -> tuple[dict[str, Any], dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """A verdict of the drawn spec, its record, its fields the ones its outcome allows, and the
    suite of its assignment when it is a variant one; never numerical, which rtp_conform does
    not print."""
    vs, cs = spec["variants"], spec["clauses"]
    mode = draw(st.sampled_from(("white", "black")))
    drawn = [o for o in OUTCOMES if o != "numerical" and (mode, o) != ("black", "structural")]
    outcome = draw(st.sampled_from(drawn))
    target = {k: draw(WORDS) for k in ("repository", "commit", "entry", "framework", "version")}
    base: dict[str, Any] = {"schemaVersion": contract.SCHEMA_VERSION, "specHash": of_spec}
    base |= {"vectorsHash": of_suite[0], "target": target}
    ports = [p["name"] for p in spec["signature"]["inputs"] + spec["signature"]["parameters"]]
    cases = len(of_suite[1]["cases"])
    of, rec = held(draw, mode, outcome != "unsupported", base, ports, cases)
    h = hash.sha256(hash.canonical(rec))
    records = {of: rec}
    if mode == "white":  # the run of the same target its capture is judged beside
        run = {k: rec[k] for k in ("schemaVersion", "specHash", "vectorsHash", "target")}
        run |= {"format": rec["format"], "ports": rec["ports"], "reason": None}
        run["outputs"] = [{"value": {"shape": [], "data": ["0"]}} for _ in range(cases)]
        records["run"] = run
    where = None
    if outcome == "structural" and mode == "white":
        nodes = rec["graphs"][0]["nodes"]
        n = nodes[draw(st.integers(0, len(nodes) - 1))]
        where = {
            "node": n["id"],
            "clause": draw(st.sampled_from([c["id"] for c in cs])),
            "code": f"{n['aten']} at {n['source']}",
        }
    tolerance: dict[str, Any] = {"source": "proved_bound", "id": conformance.PROVED}
    if outcome == "consistent":
        tolerance = {"source": "enclosure", "id": of_suite[0], "theorem": conformance.WITHIN}
        tolerance["width"] = conformance.width(of_suite[1])
    assigned, suites = None, []
    if outcome == "variant":  # every variant pinned, one of them off its default
        first = vs[0]
        off = [o for o in first["options"] if o != first["default"]]
        assigned = {**assign(draw, vs), first["id"]: draw(st.sampled_from(off))}
        suites = [suite(draw, of_spec, assigned, spec["signature"], full)]
        own = hash.sha256(hash.canonical(suites[0]))
        assume(own != of_suite[0])  # the default suite is no variant's enclosure
        tolerance = {"source": "enclosure", "id": own, "theorem": conformance.WITHIN}
        tolerance["width"] = conformance.width(suites[0])
    why = {"tolerance": None, "reason": draw(WORDS)} if outcome == "unsupported" else {}
    doc = {
        **base,
        "mode": mode,
        "outcome": outcome,
        "assignment": assigned,
        "localization": where,
        "tolerance": tolerance,
        "inputsHash": h,
        "captureHash": h if mode == "white" else None,
        **why,
    }
    if mode == "white":
        doc["runHash"] = hash.sha256(hash.canonical(records["run"]))
    return doc, records, suites


def prose(draw: st.DrawFn, parts: list[str]) -> str:
    """Prose with no number, and at most one template naming a part the spec declares."""
    return (draw(WORDS) + " " + draw(st.just("") | st.sampled_from(parts))).strip()


def card(
    draw: st.DrawFn,
    of_spec: str,
    vs: list[dict[str, Any]],
    cs: list[dict[str, Any]],
    ps: list[dict[str, Any]],
    full: bool,
) -> dict[str, Any]:
    """A card of the drawn spec, reviewed as it reads unreviewed or not reviewed at all."""
    parts = [f"{{clause:{c['id']}}}" for c in cs]
    parts += [f"{{prop:{p['id']}}}" for p in ps] + [f"{{variant:{v['id']}}}" for v in vs]
    doc: dict[str, Any] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": of_spec,
        "summary": prose(draw, parts),
        "variantNotes": {v["id"]: prose(draw, parts) for v in vs if full or draw(st.booleans())},
        "readingGuide": prose(draw, parts),
        "proseStatus": "unreviewed",
        "reviewHash": None,
    }
    if full or draw(st.booleans()):  # the review names the card as it was read
        doc.update(proseStatus="human-reviewed", reviewHash=hash.sha256(hash.canonical(doc)))
    return doc


@st.composite
def folders(draw: st.DrawFn, full: bool = False) -> Folder:
    """A spec folder: the spec, and the suite, the verdict and the card when they are drawn.

    `full` draws every document, assigns every variant and reviews the card, so that each edit of
    MUTATIONS finds the document and the field it changes.
    """
    sid = "rtp:" + draw(IDS)
    module, declaration = "RunThePaper.Spec." + draw(UPPER), draw(LEAN_TERMS)
    names = draw(st.lists(NAMES, min_size=1, max_size=3, unique=True))
    vs = [variant(draw, f"{sid}:v:{n}") for n in names]
    cs = [clause(draw, f"{sid}:c{k + 1}", k == 0) for k in range(draw(st.integers(1, 4)))]
    open_ = [c for c in cs if c["evidence"] != "delegated"]  # a delegated clause names none
    for k, v in enumerate(vs):  # every variant is named by a clause, so none is an orphan
        open_[k % len(open_)]["variants"].append(v["id"])
    for c in cs:  # an open reading names the variant that records the choice
        if c["evidence"] in structure.CHOOSING and not c["variants"]:
            c["variants"].append(vs[0]["id"])
    ps = [prop(draw, f"{sid}:p{k + 1}", k == 0) for k in range(draw(st.integers(1, 3)))]
    papers, title, family = draw(st.lists(PAPERS, max_size=2)), draw(WORDS), draw(NAMES)
    spec: dict[str, Any] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "id": sid,
        "family": family,
        "title": title,
        "papers": papers,
        "versions": dict(PINS),
        "signature": signature(draw, full),
        "variants": vs,
        "clauses": cs,
        "properties": ps,
        "lean": {"module": module, "declaration": declaration, "axioms": draw(AXIOMS)},
    }
    of_spec = hash.sha256(hash.canonical(spec))
    docs: dict[str, dict[str, Any]] = {"spec": spec}
    if full or draw(st.booleans()):
        docs["vectors"] = suite(draw, of_spec, assign(draw, vs), spec["signature"], full)
    records: dict[str, dict[str, Any]] = {}
    suites: list[dict[str, Any]] = []
    if "vectors" in docs and (full or draw(st.booleans())):  # a verdict names the suite it ran
        ran = (hash.sha256(hash.canonical(docs["vectors"])), docs["vectors"])
        docs["verdict"], records, suites = verdict(draw, of_spec, ran, spec, full)
    if full or draw(st.booleans()):
        docs["card"] = card(draw, of_spec, vs, cs, ps, full)
    entry = contract.SpecEntry.model_validate(
        {
            "id": sid,
            "family": family,
            "title": title,
            "module": module,
            "declaration": declaration,
            "papers": papers,
            "tags": draw(st.lists(NAMES, max_size=2, unique=True)),
        }
    )
    return Folder(entry, docs, records, suites)


def doc_at(folder: Path, of: str) -> tuple[Path, dict[str, Any]]:
    """The one document of a kind a drawn folder holds, a verdict in the store; of a kind with
    more than one, the one latest.json names."""
    found = list((folder / (store.STORE if of == "verdict" else "")).glob(f"{of}.*.json"))
    if len(found) > 1:
        found = [folder / json.loads((folder / bundle.LATEST).read_text(encoding="utf-8"))[of]]
    assert len(found) == 1, found
    p = found[0]
    doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
    return p, doc


def on(of: str, change: Callable[[dict[str, Any]], object]) -> Edit:
    """One field of one document changed, the document written again where it stood."""

    def apply(folder: Path) -> None:
        p, doc = doc_at(folder, of)
        change(doc)
        put(p, doc)

    return apply


def unmention(folder: Path) -> None:
    """One variant taken out of every clause that names it: it is then named nowhere."""
    p, doc = doc_at(folder, "spec")
    gone = doc["variants"][-1]["id"]
    for c in doc["clauses"]:
        c["variants"] = [v for v in c["variants"] if v != gone]
    put(p, doc)


def reassign(folder: Path) -> None:
    """The suite assigned an option its variant does not offer."""
    on("vectors", lambda d: d["assignment"].update({next(iter(d["assignment"])): NOWHERE}))(folder)


def unassign(folder: Path) -> None:
    """The suite with one declared variant left open."""
    on("vectors", lambda d: d["assignment"].pop(next(iter(d["assignment"]))))(folder)


def rename(folder: Path) -> None:
    """The spec under a name that is no longer the hash of what the file holds."""
    doc_at(folder, "spec")[0].rename(folder / f"spec.{HEX}.json")


def relatest(folder: Path) -> None:
    """latest.json pointing at a spec document this folder does not hold."""
    put(folder / bundle.LATEST, {"spec": f"spec.{HEX}.json"})


def bounds(lo: str, hi: str) -> Edit:
    """The first bound pair of the first case's first output, which `full` draws, set to these."""

    def change(d: dict[str, Any]) -> None:
        o = next(iter(d["cases"][0]["outputs"].values()))
        o["lo"][0], o["hi"][0] = lo, hi

    return on("vectors", change)


def drop(folder: Path) -> None:
    """One input port the signature declares left out of the first case."""
    on("vectors", lambda d: d["cases"][0]["inputs"].popitem())(folder)


def unrecord(folder: Path) -> None:
    """The capture or run record the verdict judged, the one its inputs hash names, removed."""
    d = doc_at(folder, "verdict")[1]
    (folder / bundle.CAPTURES / f"{conformance.RECORD[d['mode']]}.{d['inputsHash']}.json").unlink()


def resource(d: dict[str, Any]) -> None:
    """The tolerance from the other source, or one where an unsupported verdict has none."""
    t = d["tolerance"]
    other = {"proved_bound": "enclosure", "enclosure": "proved_bound"}
    if t is None:
        d["tolerance"] = {"source": "enclosure", "id": d["vectorsHash"]}
    else:
        t["source"] = other[t["source"]]


def undefault(folder: Path) -> None:
    """The verdict a variant one, at every default the spec declares."""
    vs = doc_at(folder, "spec")[1]["variants"]
    at = {v["id"]: v["default"] for v in vs if v["default"] is not None}
    on("verdict", lambda d: d.update(outcome="variant", assignment=at))(folder)


BY_NAME: dict[str, store.Gate] = {
    "structure": structure.gate,
    "provenance": provenance.gate,
    "binding": binding.gate,
    "vectors": vectors.gate,
    "conformance": conformance.gate,
}

MUTATIONS: list[tuple[str, Edit]] = [
    ("structure", on("spec", lambda d: d["clauses"][0].update(id=f"rtp:{NOWHERE}:c1"))),
    ("structure", on("spec", lambda d: d["clauses"].append(d["clauses"][0]))),
    ("structure", unmention),
    ("structure", reassign),
    ("structure", unassign),
    ("structure", on("spec", lambda d: d.update(clauses=[]))),
    ("structure", on("spec", lambda d: d["clauses"][0]["source"].update(locator=" "))),
    (
        "structure",
        on("spec", lambda d: d["clauses"][0]["source"].update(quoteHash=structure.EMPTY)),
    ),
    ("structure", on("spec", lambda d: d["clauses"][0].update(evidence="unresolved"))),
    ("structure", on("card", lambda d: d.update(summary="divide by 2"))),
    ("provenance", on("spec", lambda d: d.update(id="rtp:" + NOWHERE))),
    ("provenance", on("spec", lambda d: d.update(family=NOWHERE))),
    ("provenance", on("spec", lambda d: d["lean"]["axioms"].append("sorryAx"))),
    ("provenance", on("spec", lambda d: d["properties"][0]["axioms"].append("sorryAx"))),
    ("provenance", on("spec", lambda d: d["properties"][0].update(lean=None))),
    ("provenance", on("spec", lambda d: d["lean"].update(module=d["lean"]["module"] + "X"))),
    (
        "provenance",
        on("spec", lambda d: d["lean"].update(declaration=d["lean"]["declaration"] + "'")),
    ),
    ("provenance", on("spec", lambda d: d["versions"].update(rtp="99.0.0"))),
    ("provenance", on("spec", lambda d: d["versions"].update(lean="leanprover/lean4:v4.0.0"))),
    ("binding", on("card", lambda d: d.update(specHash=HEX))),
    ("binding", on("verdict", lambda d: d.update(vectorsHash=HEX))),
    ("binding", on("card", lambda d: d.update(reviewHash=HEX))),
    ("binding", rename),
    ("binding", relatest),
    ("vectors", bounds("2", "-2")),
    ("vectors", drop),
    ("vectors", bounds("0", "1")),  # an exact suite, widened
    ("vectors", on("vectors", lambda d: d.update(format="binary64"))),
    ("conformance", unrecord),
    ("conformance", on("verdict", resource)),
    ("conformance", undefault),  # at the default, or pinning only the variants with one
]

ANY_DOC = st.recursive(
    st.none() | st.booleans() | st.integers(-9, 9) | st.text("ab{}:", max_size=4),
    lambda inner: (
        st.lists(inner, max_size=3)
        | st.dictionaries(st.text("abid", max_size=4), inner, max_size=3)
    ),
    max_leaves=8,
)


@settings(derandomize=True, deadline=None, max_examples=25)
@given(folders())
def test_a_drawn_spec_folder_raises_no_finding(drawn: Folder) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        write(root, drawn)
        b = bundle.load(root, drawn.entry)
        assert len(b.docs) == len(drawn.docs) + len(drawn.suites) + 1  # latest.json among them
        for gate in store.GATES:
            assert gate(b) == []


@settings(derandomize=True, deadline=None, max_examples=25)
@given(folders())
def test_a_drawn_spec_document_passes_the_contract(drawn: Folder) -> None:
    for of, doc in drawn.docs.items():
        read = migrate.load(hash.canonical(doc) + "\n", contract.MODELS[of])
        assert read.schemaVersion == contract.SCHEMA_VERSION
    for doc in drawn.suites:  # a variant's suite, of the verdict's assignment
        own = migrate.load(hash.canonical(doc) + "\n", contract.Vectors)
        assert own.assignment == drawn.docs["verdict"]["assignment"]
    for of, doc in drawn.records.items():  # the record a verdict judged, as its producer writes it
        rec = (
            graph.Capture.model_validate(doc) if of == "capture" else record.Run.model_validate(doc)
        )
        assert rec.specHash == drawn.docs["verdict"]["specHash"]
    assert contract.Spec.model_validate(drawn.docs["spec"]).id == drawn.entry.id


@settings(derandomize=True, deadline=None, max_examples=25)
@given(folders(full=True), st.permutations(MUTATIONS))
def test_a_drawn_mutation_is_caught_by_the_gate_the_plan_names(
    drawn: Folder, mutations: list[tuple[str, Edit]]
) -> None:
    """The whole table in a drawn order, each mutation on a folder of its own: drawing one
    mutation per example would leave some of them undrawn at 25 examples."""
    for name, edit in mutations:
        gate = BY_NAME[name]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = write(root, drawn)
            assert gate(bundle.load(root, drawn.entry)) == []
            edit(folder)
            found = gate(bundle.load(root, drawn.entry))
        assert found, name
        assert all(f.code.startswith(name + "/") and f.message for f in found)


@settings(derandomize=True, deadline=None, max_examples=25)
@given(folders(), st.lists(ANY_DOC, min_size=1, max_size=5))
def test_a_drawn_document_of_any_shape_raises_no_exception(
    drawn: Folder, docs: list[object]
) -> None:
    kinds = ("spec", "vectors", "verdict", "card", "latest")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        folder = root / "artifacts" / drawn.entry.id.removeprefix("rtp:")
        folder.mkdir(parents=True)
        for of, doc in zip(kinds, docs, strict=False):
            name = bundle.LATEST if of == "latest" else f"{of}.{HEX}.json"
            (folder / name).write_text(json.dumps(doc), encoding="utf-8", newline="\n")
        b = bundle.load(root, drawn.entry)
        found = [f for gate in store.GATES for f in gate(b)]
    assert found  # a name that is no content hash is a finding of every folder drawn here
    assert all(store.hint(f.code) and f.message for f in found)  # a registered code, with a hint
    assert all(f.path.startswith(f"artifacts/{folder.name}") for f in found)
