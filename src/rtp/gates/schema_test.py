import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from rtp import contract
from rtp.gates import bundle, schema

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


def spec_path(folder: Path) -> Path:
    """The one spec document of the folder; a second one would make the pick an order's."""
    found = list(folder.glob("spec.*.json"))
    assert len(found) == 1, found
    return found[0]


def retext(change: Callable[[str], str]) -> Edit:
    def apply(folder: Path) -> None:
        p = spec_path(folder)
        p.write_text(change(p.read_text(encoding="utf-8")), encoding="utf-8", newline="\n")

    return apply


def rewrite(change: Callable[[dict[str, Any]], object]) -> Edit:
    def apply(folder: Path) -> None:
        p = spec_path(folder)
        doc = json.loads(p.read_text(encoding="utf-8"))
        change(doc)
        p.write_text(json.dumps(doc), encoding="utf-8", newline="\n")

    return apply


def put(name: str) -> Edit:
    def apply(folder: Path) -> None:
        (folder / name).write_text("{}\n", encoding="utf-8", newline="\n")

    return apply


def latest(text: str) -> Edit:
    """latest.json written as this text: it has no model, so only its canonical form judges it."""

    def apply(folder: Path) -> None:
        (folder / bundle.LATEST).write_text(text, encoding="utf-8", newline="\n")

    return apply


def beside(folder: Path) -> None:
    """A float under a key beside the spec latest.json names: every name it holds still resolves."""
    text = f'{{"card":0.5,"spec":"{spec_path(folder).name}"}}\n'
    (folder / bundle.LATEST).write_text(text, encoding="utf-8", newline="\n")


def drop(folder: Path) -> None:
    spec_path(folder).unlink()


def twin(folder: Path) -> None:
    """A second spec document beside the committed one: no gate knows which one to read."""
    p = spec_path(folder)
    (folder / f"spec.{HEX}.json").write_text(
        p.read_text(encoding="utf-8"), encoding="utf-8", newline="\n"
    )


def wipe(folder: Path) -> None:
    shutil.rmtree(folder)


def test_load_classifies_every_top_level_file_of_a_spec_folder(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    suites = {p.name for p in folder.glob("vectors.*.json")}  # the committed ones
    for name in (f"vectors.{HEX}.json", f"verdict.{HEX}.json", f"card.{HEX}.json"):
        (folder / name).write_text("{}\n", encoding="utf-8", newline="\n")
    for name in ("notes.json", "spec.json"):
        (folder / name).write_text("{}\n", encoding="utf-8", newline="\n")
    b = bundle.load(tmp_path, entry())
    assert (b.id, b.entry, b.folder) == (entry().id, entry(), folder)
    assert {bundle.kind(name) for name in b.texts} == {
        "card",
        "latest",
        "spec",
        "vectors",
        "verdict",
    }
    assert b.unknown == ["notes.json", "spec.json"]
    latest = b.docs["latest.json"]
    assert isinstance(latest, dict)
    assert set(latest) == {"spec", "vectors"}
    assert latest["spec"] == spec_path(folder).name
    assert latest["vectors"] in suites
    assert bundle.at(b, "latest.json") == f"artifacts/{folder.name}/latest.json"


def test_load_ignores_a_subfolder_and_a_missing_folder(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    (folder / "verdicts").mkdir(exist_ok=True)  # the committed artifacts hold the gate's store
    (folder / "verdicts" / f"verdict.{HEX}.json").write_text("{}\n", encoding="utf-8", newline="\n")
    (folder / "captures").mkdir(exist_ok=True)  # read by the conformance gate alone
    (folder / "captures" / f"verdict.{HEX}.json").write_text("{}\n", encoding="utf-8", newline="\n")
    (folder / f"card.{HEX}.json").mkdir()  # a folder named like a document
    b = bundle.load(tmp_path, entry())
    suites = [p.name for p in folder.glob("vectors.*.json")]
    assert suites  # the committed suites
    stored = f"verdicts/verdict.{HEX}.json"  # the store's verdicts are read
    store = ROOT / "artifacts" / folder.name / "verdicts"
    committed = [f"verdicts/{p.name}" for p in store.glob("verdict.*.json")]
    expected = ["latest.json", spec_path(folder).name, *suites, *committed, stored]
    assert sorted(b.texts) == sorted(expected)
    assert b.unknown == []
    gone = bundle.load(tmp_path / "elsewhere", entry())
    assert (gone.texts, gone.docs, gone.unknown) == ({}, {}, [])


def test_load_reads_the_verdicts_of_the_store_and_skips_its_report(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    store = folder / "verdicts"
    reports = sorted(p.name for p in store.glob("gate.*.json"))
    assert reports  # the committed report
    verdict = f"verdict.{HEX}.json"
    for name in (verdict, "notes.json", f"spec.{HEX}.json"):
        (store / name).write_text('{"a": 1}\r\n', encoding="utf-8", newline="")
    (store / f"verdict.{'b' * 64}.json").mkdir()  # a folder named like a verdict
    b = bundle.load(tmp_path, entry())
    assert b.texts[f"verdicts/{verdict}"] == '{"a": 1}\r\n'
    assert b.docs[f"verdicts/{verdict}"] == {"a": 1}
    assert bundle.kind(f"verdicts/{verdict}") == "verdict"
    committed = ROOT / "artifacts" / folder.name / "verdicts"
    kept = {f"verdicts/{p.name}" for p in committed.glob("verdict.*.json")}
    assert {n for n in b.texts if n.startswith("verdicts/")} == kept | {f"verdicts/{verdict}"}
    assert b.unknown == ["verdicts/notes.json", f"verdicts/spec.{HEX}.json"]  # no kind there
    assert bundle.at(b, f"verdicts/{verdict}") == f"artifacts/{folder.name}/verdicts/{verdict}"
    assert bundle.kind(f"verdicts/{reports[0]}") is None
    assert bundle.kind(f"captures/{verdict}") is None


def test_load_keeps_a_document_it_cannot_parse_as_text(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    broken, repeated = f"card.{HEX}.json", f"vectors.{HEX}.json"
    (folder / broken).write_text("{oops", encoding="utf-8", newline="\n")
    (folder / repeated).write_text('{"a": 1, "a": 2}', encoding="utf-8", newline="\n")
    (folder / "latest.json").write_bytes(b'{"spec": "none"}\r\n')
    b = bundle.load(tmp_path, entry())
    assert b.texts[broken] == "{oops"
    assert broken not in b.docs
    assert repeated not in b.docs
    assert b.texts["latest.json"].endswith("\r\n")  # read with the file's own newlines


def test_the_typed_readers_fall_back() -> None:
    doc = {"o": {"k": "v"}, "l": [1], "t": "s", "n": None}
    assert bundle.obj(doc, "o") == {"k": "v"}
    assert bundle.lst(doc, "l") == [1]
    assert bundle.txt(doc, "t") == "s"
    for key in ("missing", "n", "t"):
        assert bundle.obj(doc, key) == {}
        assert bundle.lst(doc, key) == []
    assert bundle.txt(doc, "o") is None
    assert bundle.obj([], "o") == {}
    assert bundle.lst("x", "l") == []
    assert bundle.txt(None, "t") is None


def test_the_committed_artifacts_raise_no_schema_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert schema.gate(bundle.load(ROOT, e)) == []


TAMPERS: list[tuple[str, str, Edit]] = [
    ("schema/json", "not json", retext(lambda t: t.replace("{", "", 1))),
    ("schema/json", "repeated key", retext(lambda t: t.replace('"id"', '"id":"x","id"', 1))),
    ("schema/json", "json list", retext(lambda _t: "[]\n")),
    ("schema/invalid", "wrong field type", rewrite(lambda d: d.update(family=5))),
    ("schema/invalid", "unreadable major", rewrite(lambda d: d.update(schemaVersion="2.0.0"))),
    ("schema/invalid", "latest naming a float", latest('{"spec":1.5}\n')),
    ("schema/invalid", "latest naming a wide integer", latest('{"spec":9007199254740993}\n')),
    ("schema/invalid", "latest naming a surrogate", latest('{"spec":"\\ud800"}\n')),
    ("schema/invalid", "latest with a float beside the spec", beside),
    ("schema/kind", "name without a kind", put("notes.json")),
    ("schema/kind", "name without a hash", put("spec.json")),
    ("schema/kind", "name with a kind's name as its prefix", put(f"spec.{HEX}.json.json")),
    ("schema/missing", "no spec document", drop),
    ("schema/missing", "no spec folder", wipe),
    ("schema/missing", "a second spec document", twin),
]


@pytest.mark.parametrize(
    ("code", "edit"), [pytest.param(code, edit, id=how) for code, how, edit in TAMPERS]
)
def test_schema_tamper_raises_its_code(tmp_path: Path, code: str, edit: Edit) -> None:
    folder = copied(tmp_path)
    before = schema.gate(bundle.load(tmp_path, entry()))
    edit(folder)
    found = schema.gate(bundle.load(tmp_path, entry()))
    assert before == []
    assert code in {f.code for f in found}
    assert all(f.path.startswith(f"artifacts/{folder.name}") and f.message for f in found)


def test_every_schema_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _ in TAMPERS)
    assert set(counts) == set(schema.HINTS)
    assert min(counts.values()) >= 2
