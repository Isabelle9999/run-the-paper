import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from rtp import contract
from rtp.gates import bundle, structure

ROOT = Path(__file__).resolve().parents[3]
HEX = "a" * 64
H = "0" * 64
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


def on_spec(change: Callable[[dict[str, Any]], object]) -> Edit:
    def apply(folder: Path) -> None:
        name, doc = spec_doc(folder)
        change(doc)
        put(folder, name, doc)

    return apply


def beside(kind: str, make: Callable[[dict[str, Any]], dict[str, object]]) -> Edit:
    """One more document of the spec, built from the spec it joins."""

    def apply(folder: Path) -> None:
        put(folder, f"{kind}.{HEX}.json", make(spec_doc(folder)[1]))

    return apply


def clause(doc: dict[str, Any], evidence: str) -> dict[str, Any]:
    found: dict[str, Any] = next(c for c in doc["clauses"] if c["evidence"] == evidence)
    return found


def silence(folder: Path) -> None:
    """Every mention of the variants out of the spec: each of them is then named nowhere."""
    name, doc = spec_doc(folder)
    doc["properties"] = []
    for c in doc["clauses"]:
        c["variants"] = []
    put(folder, name, doc)


def prefix(folder: Path) -> None:
    """A second variant whose id is a prefix of the one a property names, named nowhere itself."""
    name, doc = spec_doc(folder)
    for c in doc["clauses"]:
        c["variants"] = []
    first = doc["variants"][0]
    doc["properties"] = [
        {
            "id": doc["id"] + ":p1",
            "statement": f"it holds at {first['id']}",
            "status": "stated",
            "axioms": [],
            "lean": None,
        }
    ]
    doc["variants"] = [first, dict(first, id=first["id"][:-1])]
    put(folder, name, doc)


def anonymous(folder: Path) -> None:
    """Every clause without its id: the spec then declares no clause any part of it can name."""
    name, doc = spec_doc(folder)
    for c in doc["clauses"]:
        c.pop("id")
    put(folder, name, doc)


def vectors(**over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "assignment": {},
        "format": "exact",
        "cases": [],
        "generator": {"grid": "g", "singular": [], "seed": 1},
        "engine": "lean_exact",
    }
    doc.update(over)
    return doc


def verdict(**over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "vectorsHash": None,
        "target": {
            "repository": "r",
            "commit": "c",
            "entry": "e",
            "framework": "f",
            "version": "1",
        },
        "mode": "white",
        "outcome": "consistent",
        "assignment": None,
        "localization": None,
        "tolerance": {
            "source": "enclosure",
            "id": "w",
            "theorem": "RunThePaper.Conform.within_sound",
            "width": "0",
        },
        "inputsHash": H,
        "captureHash": H,
        "runHash": H,
    }
    doc.update(over)
    return doc


def card(**over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "summary": "a summary",
        "variantNotes": {},
        "readingGuide": "a guide",
        "proseStatus": "unreviewed",
        "reviewHash": None,
    }
    doc.update(over)
    return doc


def test_the_committed_artifacts_raise_no_structure_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert structure.gate(bundle.load(ROOT, e)) == []


def test_only_a_property_naming_the_whole_variant_id_keeps_it_off_the_orphan_list(
    tmp_path: Path,
) -> None:
    """A statement is a pretty-printed term, so a short name in it is no mention of a variant."""
    folder = copied(tmp_path)
    name, doc = spec_doc(folder)
    first = doc["variants"][0]["id"]
    for c in doc["clauses"]:
        c["variants"] = []
    doc["properties"] = [
        {
            "id": doc["id"] + ":p1",
            "statement": f"it holds at {first}, for {first.rpartition(':')[2]} alone",
            "status": "stated",
            "axioms": [],
            "lean": None,
        }
    ]
    put(folder, name, doc)
    found = structure.gate(bundle.load(tmp_path, entry()))
    orphans = {f.message for f in found if f.code == "structure/orphan"}
    assert orphans == {
        f"{v['id']} is named by no clause and no property" for v in doc["variants"][1:]
    }
    assert orphans  # the spec declares more than one variant, so the rule did fire


ODD_SPEC: dict[str, object] = {
    "id": 5,  # not a string: the rule about belonging has nothing to compare with
    "variants": [
        "a variant is an object",
        {"id": "rtp:odd:v:a", "options": ["one", 2], "default": None},
        {"options": ["x", "y"]},
    ],
    "clauses": [
        {"evidence": "ambiguous", "variants": [7], "source": "sec. 1"},
        {"id": "rtp:odd:c1", "evidence": "unresolved", "lean": "f", "source": {"locator": " "}},
        {"id": "rtp:odd:c2", "evidence": "stated", "variants": ["rtp:odd:v:a"]},
        "a clause is an object",
    ],
    "properties": [{"id": "rtp:odd:p1", "statement": 9}, {}],
}


def test_a_document_of_any_shape_raises_no_structure_exception(tmp_path: Path) -> None:
    folder = tmp_path / "artifacts" / entry().id.removeprefix("rtp:")
    folder.mkdir(parents=True)
    put(folder, f"spec.{HEX}.json", ODD_SPEC)
    put(folder, f"vectors.{HEX}.json", {"assignment": {"rtp:odd:v:a": "one", "rtp:odd:v:b": 3}})
    put(folder, f"verdict.{HEX}.json", {"localization": {"clause": 4}})
    put(
        folder,
        f"card.{HEX}.json",
        {"variantNotes": {"rtp:odd:v:a": 5}, "readingGuide": "see {clause:rtp:odd:c1}"},
    )
    found = structure.gate(bundle.load(tmp_path, entry()))
    assert {f.code for f in found} == {
        "structure/evidence",
        "structure/source",
        "structure/variant",
    }
    assert structure.gate(bundle.load(tmp_path / "elsewhere", entry())) == []  # no spec document


TAMPERS: list[tuple[str, str, Edit]] = [
    ("structure/empty", "a spec declaring no clause", on_spec(lambda d: d.update(clauses=[]))),
    ("structure/empty", "clauses, none of them with an id", anonymous),
    (
        "structure/id",
        "foreign clause id",
        on_spec(lambda d: d["clauses"][0].update(id="rtp:elsewhere:c1")),
    ),
    (
        "structure/id",
        "two parts share an id",
        on_spec(lambda d: d["clauses"].append(d["clauses"][0])),
    ),
    (
        "structure/variant",
        "clause names an undeclared variant",
        on_spec(lambda d: d["clauses"][0].update(variants=[d["id"] + ":v:nowhere"])),
    ),
    (
        "structure/variant",
        "assignment names an undeclared variant",
        beside("vectors", lambda d: vectors(assignment={d["id"] + ":v:nowhere": "true"})),
    ),
    (
        "structure/orphan",
        "variant named nowhere",
        on_spec(
            lambda d: d["variants"].append(
                {
                    "id": d["id"] + ":v:nowhere",
                    "options": ["a", "b"],
                    "default": None,
                    "reason": "stated",
                }
            )
        ),
    ),
    ("structure/orphan", "a second variant named nowhere", silence),
    ("structure/orphan", "variant id a prefix of a named one", prefix),
    (
        "structure/option",
        "assignment option the variant does not offer",
        beside(
            "verdict",
            lambda d: verdict(outcome="variant", assignment={d["variants"][0]["id"]: "nothing"}),
        ),
    ),
    (
        "structure/option",
        "suite leaving every declared variant open",
        beside("vectors", lambda _d: vectors()),
    ),
    (
        "structure/option",
        "suite pinning all but one declared variant",
        beside(
            "vectors",
            lambda d: vectors(
                assignment={v["id"]: v["options"][0] for v in d["variants"][1:]},
            ),
        ),
    ),
    (
        "structure/option",
        "default outside the options",
        on_spec(lambda d: d["variants"][0].update(default="nothing")),
    ),
    (
        "structure/source",
        "empty locator",
        on_spec(lambda d: d["clauses"][0]["source"].update(locator=" \t")),
    ),
    (
        "structure/source",
        "paper supported clause with no quote",
        on_spec(lambda d: clause(d, "paper_supported")["source"].update(quoteHash=structure.EMPTY)),
    ),
    (
        "structure/evidence",
        "ambiguous clause names no variant",
        on_spec(lambda d: clause(d, "ambiguous").update(variants=[])),
    ),
    (
        "structure/evidence",
        "unresolved clause names a lean term",
        on_spec(lambda d: clause(d, "unresolved").update(lean=d["lean"]["declaration"])),
    ),
    (
        "structure/evidence",
        "delegated clause has no lean term",
        on_spec(lambda d: d["clauses"][0].update(evidence="delegated", lean=None)),
    ),
    (
        "structure/evidence",
        "delegated clause names a variant",
        on_spec(lambda d: clause(d, "ambiguous").update(evidence="delegated")),
    ),
    (
        "structure/reference",
        "card template names a missing clause",
        beside("card", lambda d: card(summary="see {clause:" + d["id"] + ":c99}")),
    ),
    (
        "structure/reference",
        "localization names a missing clause",
        beside(
            "verdict",
            lambda d: verdict(
                outcome="structural",
                localization={"node": 0, "clause": d["id"] + ":c99", "code": "f.py:1"},
            ),
        ),
    ),
    (
        "structure/reference",
        "note on an undeclared variant",
        beside("card", lambda d: card(variantNotes={d["id"] + ":v:nowhere": "a note"})),
    ),
    (
        "structure/prose",
        "digit in the summary",
        beside("card", lambda _d: card(summary="divide by 2")),
    ),
    (
        "structure/prose",
        "malformed template",
        beside("card", lambda _d: card(readingGuide="see {clause:x}")),
    ),
]


@pytest.mark.parametrize(
    ("code", "edit"), [pytest.param(code, edit, id=how) for code, how, edit in TAMPERS]
)
def test_structure_tamper_raises_its_code(tmp_path: Path, code: str, edit: Edit) -> None:
    folder = copied(tmp_path)
    before = structure.gate(bundle.load(tmp_path, entry()))
    edit(folder)
    found = structure.gate(bundle.load(tmp_path, entry()))
    assert before == []
    assert code in {f.code for f in found}
    assert all(f.path.startswith(f"artifacts/{folder.name}") and f.message for f in found)


def test_every_structure_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _ in TAMPERS)
    assert set(counts) == set(structure.HINTS)
    assert min(counts.values()) >= 2
