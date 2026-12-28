import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any, get_args

import pytest

from rtp import contract, migrate
from rtp.gates import bundle, corpus
from rtp.gates.bundle import Finding

ROOT = Path(__file__).resolve().parents[3]
HEX = "a" * 64
Edit = Callable[[Path], None]


def entry() -> contract.SpecEntry:
    """The first entry of specs.json: the spec whose committed artifacts the tampers copy."""
    return contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))[0]


def copied(tmp_path: Path) -> Path:
    """The committed artifacts of that spec, in a tree of their own; artifacts/ is never edited."""
    name = entry().id.removeprefix("rtp:")
    folder = tmp_path / "artifacts" / name
    shutil.copytree(ROOT / "artifacts" / name, folder)
    return folder


def put(folder: Path, name: str, doc: object) -> None:
    (folder / name).write_text(json.dumps(doc), encoding="utf-8", newline="\n")


def spec_doc(folder: Path) -> tuple[str, dict[str, Any]]:
    """The one spec document of the folder; a second one would make the pick an order's."""
    found = list(folder.glob("spec.*.json"))
    assert len(found) == 1, found
    p = found[0]
    doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
    return p.name, doc


def recode(key: str, frm: str, to: str) -> Edit:
    """Every clause that carries one value of a key carries another: the corpus loses the value."""

    def apply(folder: Path) -> None:
        name, doc = spec_doc(folder)
        for c in doc["clauses"]:
            c[key] = to if c[key] == frm else c[key]
        put(folder, name, doc)

    return apply


def missing(bundles: list[bundle.Bundle]) -> list[str]:
    return [f.message for f in corpus.gate(bundles)]


def says(axis: str, value: str) -> str:
    return f"no spec covers {axis} {value}"


# what the corpus does not carry yet: two specs, every evidence status, reason and clause kind,
# properties proved and refuted, suites of format exact at level enclosed only, so those two values
# are covered, and verdicts of both modes consistent, structural, variant and unsupported, but not
# numerical, which no spec proves a bound for
MISSING: dict[str, tuple[str, ...]] = {
    "status": ("stated",),
    "level": ("certified",),
    "format": ("binary32", "binary64"),
    "outcome": ("numerical",),
    "port": ("batched", "state"),
}


def test_every_axis_reads_the_contract() -> None:
    """The axes are the contract's own values, so a value added there is an axis without a list."""
    assert corpus.AXES["evidence"] == get_args(contract.Evidence)
    assert corpus.AXES["outcome"] == get_args(contract.Outcome)
    assert set(corpus.LEVEL) == set(corpus.values(contract.Vectors, "engine"))
    assert corpus.AXES["level"] == tuple(corpus.LEVEL.values())
    for axis, model in (
        ("kind", contract.Clause),
        ("reason", contract.Variant),
        ("status", contract.Property),
        ("format", contract.Vectors),
        ("mode", contract.Verdict),
    ):
        assert corpus.AXES[axis] == corpus.values(model, axis)


def test_the_corpus_reports_the_values_no_spec_covers() -> None:
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    found = corpus.gate([bundle.load(ROOT, e) for e in entries])
    assert [f.message for f in found] == [says(a, v) for a, vs in MISSING.items() for v in vs]
    assert all(f.code == "corpus/missing" and f.path == "specs.json" for f in found)


def test_the_committed_corpus_carries_a_delegated_clause() -> None:
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    assert "delegated" in corpus.covered([bundle.load(ROOT, e) for e in entries])["evidence"]


def test_the_committed_corpus_carries_a_refuted_property() -> None:
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    assert "refuted" in corpus.covered([bundle.load(ROOT, e) for e in entries])["status"]


def test_the_corpus_drops_a_value_once_a_spec_covers_it(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    before = missing([bundle.load(tmp_path, entry())])
    put(folder, f"vectors.{HEX}.json", {"format": "binary32", "engine": "lean_exact"})
    put(folder, f"verdict.{HEX}.json", {"outcome": "numerical", "mode": "black"})
    gone = [says("format", "binary32"), says("level", "certified"), says("outcome", "numerical")]
    assert all(line in before for line in gone)
    assert missing([bundle.load(tmp_path, entry())]) == [m for m in before if m not in gone]


def test_the_port_shape_axis_reads_every_rank() -> None:
    spec = {
        "signature": {
            "inputs": [{"shape": ["g", "t", "d"], "role": "input"}],
            "parameters": [{"shape": ["n"], "role": "parameter"}],
            "outputs": [
                {"shape": [], "role": "output"},
                {"shape": ["n", "n"], "role": "output"},
                {"shape": [1, 2, 3, 4], "role": "state"},
            ],
        }
    }
    assert corpus.ports(spec) == {"batched", "scalar", "vector", "matrix", "state"}
    assert corpus.ports({}) == set()


def test_a_document_of_any_shape_raises_no_corpus_exception(tmp_path: Path) -> None:
    folder = tmp_path / "artifacts" / entry().id.removeprefix("rtp:")
    folder.mkdir(parents=True)
    spec = {
        "clauses": [5],
        "variants": "none",
        "properties": [{}],
        "signature": {"inputs": [{"shape": "none"}]},  # a port of no shape reads as a scalar
    }
    put(folder, f"spec.{HEX}.json", spec)
    put(folder, f"vectors.{HEX}.json", {"format": 5, "engine": "guess"})
    put(folder, f"verdict.{HEX}.json", [])
    put(folder, f"card.{HEX}.json", {"summary": "s"})
    put(folder, "latest.json", {"spec": 1})
    want = [
        says(axis, value)
        for axis, values in corpus.AXES.items()
        for value in values
        if (axis, value) != ("port", "scalar")
    ]
    assert missing([bundle.load(tmp_path, entry())]) == want


TAMPERS: list[tuple[str, str, str, Edit]] = [
    (
        "corpus/missing",
        "no clause is paper supported",
        says("evidence", "paper_supported"),
        recode("evidence", "paper_supported", "delegated"),
    ),
    (
        "corpus/missing",
        "no clause is a hyperparameter",
        says("kind", "hyperparameter"),
        recode("kind", "hyperparameter", "equation"),
    ),
]


@pytest.mark.parametrize(
    ("code", "message", "edit"),
    [pytest.param(code, message, edit, id=how) for code, how, message, edit in TAMPERS],
)
def test_corpus_tamper_raises_its_code(tmp_path: Path, code: str, message: str, edit: Edit) -> None:
    folder = copied(tmp_path)
    before = missing([bundle.load(tmp_path, entry())])
    edit(folder)
    found = corpus.gate([bundle.load(tmp_path, entry())])
    assert message not in before
    assert Finding(code, "specs.json", message) in found
    assert all(f.code in corpus.HINTS and f.message for f in found)


def test_every_corpus_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _, _ in TAMPERS)
    assert set(counts) == set(corpus.HINTS)
    assert min(counts.values()) >= 2


def counts(values: list[str], order: tuple[str, ...]) -> str:
    """each value present, in the contract's order, with how often it occurs"""
    return ", ".join(f"{v} {values.count(v)}" for v in order if v in values)


READ = (  # how docs/families.md reads a structural verdict
    "A structural verdict names the clause where the separation is first explained, then, after"
    "\n`or`, its alternatives: the clauses the code computes inside it with no value the clause"
    "\nmap can check, any of which may hold the fault."
)


def notes(e: contract.SpecEntry) -> list[str]:
    """one family's section of docs/families.md, from its committed artifacts"""
    b = bundle.load(ROOT, e)
    of = {n: bundle.kind(n) for n in b.texts}
    (spec,) = [migrate.load(t, contract.Spec) for n, t in b.texts.items() if of[n] == "spec"]
    suites = [migrate.load(t, contract.Vectors) for n, t in b.texts.items() if of[n] == "vectors"]
    engines = [s.engine for s in suites]
    targets: dict[str, list[str]] = {}
    for n, t in b.texts.items():
        if of[n] != "verdict":
            continue
        v = migrate.load(t, contract.Verdict)
        said = f"{v.mode} {v.outcome}"
        if v.outcome == "structural" and v.localization and v.localization.clause:
            said += f" {v.localization.clause}"
            said += "".join(f" or {a}" for a in v.localization.alternatives or [])
        if v.outcome == "variant" and v.assignment:
            said += " " + ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in v.assignment.items())
        if v.at:
            said += " at " + ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in v.at.items())
        targets.setdefault(f"{v.target.repository}::{v.target.entry}", []).append(said)
    evidence: list[str] = [c.evidence for c in spec.clauses]
    status: list[str] = [p.status for p in spec.properties]
    levels = ", ".join(f"{g} ({corpus.LEVEL[g]})" for g in corpus.LEVEL if g in engines)
    return [
        f"## {e.title} (`{e.id}`)",
        "",
        f"- clauses: {len(evidence)}; {counts(evidence, corpus.AXES['evidence'])}",
        f"- properties: {len(status)}; {counts(status, corpus.AXES['status'])}",
        f"- suites: {len(suites)}; {levels}",
        f"- conformed: {len(targets)} targets",
        *(f"  - `{t}`: " + "; ".join(sorted(targets[t])) for t in sorted(targets)),
    ]


def test_the_family_notes_state_each_family_s_committed_artifacts() -> None:
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    sections = ["\n".join(notes(e)) for e in entries]
    text = "\n\n".join(["# Families", READ, *sections]) + "\n"
    assert (ROOT / "docs" / "families.md").read_text(encoding="utf-8") == text
