import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

from rtp import contract, hash
from rtp.gates import binding, bundle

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
    """A file no producer would write: the text tampers and the unusable documents use it."""
    (folder / name).write_text(json.dumps(doc), encoding="utf-8", newline="\n")


def write(folder: Path, kind: str, doc: object) -> str:
    """One document as a producer writes it: canonical text plus one newline, named by its hash."""
    text = hash.canonical(doc) + "\n"
    name = f"{kind}.{hash.sha256(hash.canonical(doc))}.json"
    (folder / name).write_text(text, encoding="utf-8", newline="\n")
    return name


def hashed(name: str) -> str:
    return name.split(".")[1]


def only(folder: Path, kind: str) -> Path:
    """The one document of a kind the folder holds; a second one would make the pick an order's."""
    found = list(folder.glob(f"{kind}.*.json"))
    assert len(found) == 1, found
    return found[0]


def spec_doc(folder: Path) -> tuple[str, dict[str, Any]]:
    p = only(folder, "spec")
    doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
    return p.name, doc


def vectors(h: str, **over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": h,
        "assignment": {},
        "format": "exact",
        "cases": [],
        "generator": {"grid": "g", "singular": [], "seed": 1},
        "engine": "lean_exact",
    }
    doc.update(over)
    return doc


def verdict(h: str, **over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": h,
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


def card(h: str, **over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": h,
        "summary": "a summary",
        "variantNotes": {},
        "readingGuide": "a guide",
        "proseStatus": "unreviewed",
        "reviewHash": None,
    }
    doc.update(over)
    return doc


def bound(folder: Path) -> None:
    """A bundle that binds: the committed spec, a suite, the verdict of that suite, a read card."""
    h = hashed(spec_doc(folder)[0])
    suite = write(folder, "vectors", vectors(h))
    write(folder, "verdict", verdict(h, vectorsHash=hashed(suite)))
    write(folder, "card", card(h, proseStatus="human-reviewed", reviewHash=read(card(h))))


def read(doc: dict[str, object]) -> str:
    """The hash a review names: the card as the person read it, before the review."""
    return hash.sha256(hash.canonical(dict(doc, proseStatus="unreviewed", reviewHash=None)))


def beside(kind: str, make: Callable[[str], dict[str, object]]) -> Edit:
    """One more document of the spec, built from the hash the spec document has."""

    def apply(folder: Path) -> None:
        write(folder, kind, make(hashed(spec_doc(folder)[0])))

    return apply


def redo(p: Path, change: Callable[[dict[str, Any]], object]) -> None:
    """One document, changed and written again under the hash of what it now holds."""
    doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
    p.unlink()
    change(doc)
    write(p.parent, p.name.split(".")[0], doc)


def swap(kind: str, change: Callable[[dict[str, Any]], object]) -> Edit:
    """The one document of a kind, changed and written again."""

    def apply(folder: Path) -> None:
        redo(only(folder, kind), change)

    return apply


def reseed(folder: Path) -> None:
    """The suite the verdict ran, edited: the verdict names a suite the folder no longer holds."""
    ran = json.loads(only(folder, "verdict").read_text(encoding="utf-8"))["vectorsHash"]
    redo(folder / f"vectors.{ran}.json", lambda d: d["generator"].update(seed=2))


def relatest(make: Callable[[str], object]) -> Edit:
    """latest.json written again, from the name the spec document has."""

    def apply(folder: Path) -> None:
        doc = make(spec_doc(folder)[0])
        text = hash.canonical(doc) + "\n"
        (folder / "latest.json").write_text(text, encoding="utf-8", newline="\n")

    return apply


def miskind(folder: Path) -> None:
    """latest naming the card under its spec key: a reader starting there reads no spec."""
    text = hash.canonical({"spec": only(folder, "card").name}) + "\n"
    (folder / "latest.json").write_text(text, encoding="utf-8", newline="\n")


def rename(folder: Path) -> None:
    """A suite under a name that is no longer the hash of what the file holds."""
    min(folder.glob("vectors.*.json")).rename(folder / f"vectors.{HEX}.json")


def respace(folder: Path) -> None:
    """The spec, indented: the same document, no longer its canonical text."""
    name, doc = spec_doc(folder)
    (folder / name).write_text(json.dumps(doc, indent=1), encoding="utf-8", newline="\n")


def earlier(folder: Path) -> None:
    """The card read when it named an earlier spec, its spec hash moved on since the review."""
    doc = spec_doc(folder)[1]
    doc["title"] = doc["title"] + ", again"
    old = hash.sha256(hash.canonical(doc))
    swap("card", lambda c: c.update(reviewHash=read(dict(c, specHash=old))))(folder)


def spec_reviewed(folder: Path) -> None:
    """The review naming the spec hash: the spec was read, not the prose of the card."""
    h = hashed(spec_doc(folder)[0])
    swap("card", lambda c: c.update(reviewHash=h))(folder)


def test_the_committed_artifacts_raise_no_binding_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert binding.gate(bundle.load(ROOT, e)) == []


def test_a_document_without_a_canonical_form_raises_no_binding_exception(tmp_path: Path) -> None:
    folder = tmp_path / "artifacts" / entry().id.removeprefix("rtp:")
    folder.mkdir(parents=True)
    put(folder, f"spec.{HEX}.json", {"versions": {"rtp": 1.5}})  # a float
    put(folder, f"vectors.{HEX}.json", {"cases": [2**53]})  # an integer outside the safe range
    put(folder, f"card.{HEX}.json", {"summary": "\ud800"})  # a lone surrogate
    assert binding.gate(bundle.load(tmp_path, entry())) == [
        bundle.Finding(
            "binding/latest",
            f"artifacts/{folder.name}/latest.json",
            "the folder names no latest document",
        )
    ]
    assert binding.gate(bundle.load(tmp_path / "elsewhere", entry())) == []  # no spec document
    odd: list[object] = [[], {"spec": 5}]  # a latest that is no object, and one naming no name
    for doc in odd:
        put(folder, "latest.json", doc)
        found = binding.gate(bundle.load(tmp_path, entry()))
        assert {f.code for f in found} == {"binding/content", "binding/latest"}


def test_a_card_naming_a_foreign_spec_hash_beside_two_specs_raises_no_spec_hash_finding(
    tmp_path: Path,
) -> None:
    """With two spec documents there is no one hash to bind to; the schema gate reports the pair."""
    folder = copied(tmp_path)
    name = spec_doc(folder)[0]
    (folder / f"spec.{HEX}.json").write_bytes((folder / name).read_bytes())
    write(folder, "card", card(H))
    found = binding.gate(bundle.load(tmp_path, entry()))
    assert "binding/spec-hash" not in {f.code for f in found}
    assert "binding/content" in {f.code for f in found}  # the copy is not named by its hash


TAMPERS: list[tuple[str, str, Edit]] = [
    (
        "binding/spec-hash",
        "vectors name another spec hash",
        beside("vectors", lambda _h: vectors(H)),
    ),
    (
        "binding/spec-hash",
        "card names another spec hash",
        swap("card", lambda d: d.update(specHash=H)),
    ),
    (
        "binding/vectors-hash",
        "verdict names an unknown vectors hash",
        swap("verdict", lambda d: d.update(vectorsHash=HEX)),
    ),
    ("binding/vectors-hash", "edited suite no longer hashes to the named one", reseed),
    ("binding/content", "file name is not its content hash", rename),
    ("binding/content", "text is not the canonical form", respace),
    (
        "binding/latest",
        "latest names a missing file",
        relatest(lambda _n: {"spec": f"spec.{HEX}.json"}),
    ),
    ("binding/latest", "latest names no spec", relatest(lambda _n: {})),
    ("binding/latest", "latest names an unknown kind", relatest(lambda n: {"spec": n, "notes": n})),
    ("binding/latest", "latest names a card as the spec", miskind),
    ("binding/latest", "latest names itself", relatest(lambda _n: {"spec": bundle.LATEST})),
    ("binding/latest", "no latest document", lambda f: (f / bundle.LATEST).unlink()),
    (
        "binding/review",
        "review names no card",
        swap("card", lambda d: d.update(reviewHash=H)),
    ),
    ("binding/review", "card reviewed against an earlier spec", earlier),
    (
        "binding/review",
        "prose changed after the review",
        swap("card", lambda d: d.update(summary="other words")),
    ),
    ("binding/review", "review names the spec hash", spec_reviewed),
]


def test_binding_tamper_raises_its_code(tmp_path: Path) -> None:
    """The whole table, each tamper on a folder of its own and named by its assertion."""
    for i, (code, how, edit) in enumerate(TAMPERS):
        root = tmp_path / str(i)
        folder = copied(root)
        bound(folder)
        before = binding.gate(bundle.load(root, entry()))
        edit(folder)
        found = binding.gate(bundle.load(root, entry()))
        assert before == [], how
        assert code in {f.code for f in found}, how
        assert all(f.path.startswith(f"artifacts/{folder.name}") and f.message for f in found), how


def test_every_binding_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _ in TAMPERS)
    assert set(counts) == set(binding.HINTS)
    assert min(counts.values()) >= 2
