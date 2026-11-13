import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from rtp import contract
from rtp.gates import bundle, provenance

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


def on_spec(change: Callable[[dict[str, Any]], object]) -> Edit:
    def apply(folder: Path) -> None:
        name, doc = spec_doc(folder)
        change(doc)
        put(folder, name, doc)

    return apply


def test_the_committed_artifacts_raise_no_provenance_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert provenance.gate(bundle.load(ROOT, e)) == []


def test_pins_come_from_the_toolchain_file_the_manifest_and_pyproject(tmp_path: Path) -> None:
    (tmp_path / "lean").mkdir()
    toolchain = tmp_path / "lean" / "lean-toolchain"
    toolchain.write_text(" leanprover/lean4:v9.9.9 \n", encoding="utf-8")
    packages = [{"name": n, "rev": n[0]} for n in ("floatlib", "TorchLean", "mathlib")]
    put(tmp_path / "lean", "lake-manifest.json", {"packages": packages})
    (tmp_path / "pyproject.toml").write_text('[project]\nversion = "9.0.1"\n', encoding="utf-8")
    assert provenance.pins(tmp_path) == {
        "lean": "leanprover/lean4:v9.9.9",
        "torchlean": "T",
        "floatlib": "f",
        "rtp": "9.0.1",
    }
    exporter = (ROOT / "lean/RunThePaper/Artifact/Export.lean").read_text(encoding="utf-8")
    for read in ('"lean-toolchain"', '"lake-manifest.json"', '"../pyproject.toml"'):
        assert read in exporter  # the exporter reads the pins from the same three files
    for pkg in ('"TorchLean"', '"floatlib"'):
        assert pkg in exporter


ODD_SPEC: dict[str, object] = {
    "lean": {"module": 5, "axioms": ["propext", 7]},  # neither field is a string to compare
    "versions": {"lean": None},
    "properties": [
        {"id": "rtp:odd:p1", "status": "stated", "axioms": ["sorryAx"], "lean": None},
        {"status": "proved", "axioms": [[]], "lean": "f"},  # a property without an id
        "a property is an object",
    ],
}


def test_a_document_of_any_shape_raises_no_provenance_exception(tmp_path: Path) -> None:
    folder = tmp_path / "artifacts" / entry().id.removeprefix("rtp:")
    folder.mkdir(parents=True)
    put(folder, f"spec.{HEX}.json", ODD_SPEC)
    found = provenance.gate(bundle.load(tmp_path, entry()))
    assert {f.code for f in found} == {
        "provenance/axioms",  # a list holding what is no axiom name is no axiom list
        "provenance/definition",
        "provenance/versions",
    }
    assert len([f for f in found if f.code == "provenance/versions"]) == 4  # every pin unnamed
    assert provenance.gate(bundle.load(tmp_path / "elsewhere", entry())) == []  # no spec document


TAMPERS: list[tuple[str, str, Edit]] = [
    (
        "provenance/axioms",
        "proved property names sorryAx",
        on_spec(lambda d: d["properties"][0]["axioms"].append("sorryAx")),
    ),
    (
        "provenance/axioms",
        "definition names an extra axiom",
        on_spec(lambda d: d["lean"]["axioms"].append("Lean.trustCompiler")),
    ),
    (
        "provenance/axioms",
        "definition names no axiom list",
        on_spec(lambda d: d["lean"].pop("axioms")),
    ),
    (
        "provenance/axioms",
        "proved property names no axiom list",
        on_spec(lambda d: d["properties"][0].update(axioms="propext")),
    ),
    (
        "provenance/proof",
        "proved property names no theorem",
        on_spec(lambda d: d["properties"][0].update(lean=None)),
    ),
    (
        "provenance/proof",
        "refuted property names no theorem",
        on_spec(lambda d: d["properties"][-1].update(status="refuted", lean=None)),
    ),
    (
        "provenance/definition",
        "the spec document names another spec",
        on_spec(lambda d: d.update(id="rtp:elsewhere")),
    ),
    (
        "provenance/definition",
        "family differs from specs.json",
        on_spec(lambda d: d.update(family=d["family"] + "x")),
    ),
    (
        "provenance/definition",
        "module differs from specs.json",
        on_spec(lambda d: d["lean"].update(module="RunThePaper.Spec.Elsewhere")),
    ),
    (
        "provenance/definition",
        "declaration differs from specs.json",
        on_spec(lambda d: d["lean"].update(declaration=d["lean"]["declaration"] + "'")),
    ),
    (
        "provenance/versions",
        "toolchain pin differs",
        on_spec(lambda d: d["versions"].update(lean="leanprover/lean4:v4.0.0")),
    ),
    (
        "provenance/versions",
        "torchlean rev differs",
        on_spec(lambda d: d["versions"].update(torchlean="0" * 40)),
    ),
    (
        "provenance/versions",
        "rtp version differs",
        on_spec(lambda d: d["versions"].update(rtp="99.0.0")),
    ),
]


@pytest.mark.parametrize(
    ("code", "edit"), [pytest.param(code, edit, id=how) for code, how, edit in TAMPERS]
)
def test_provenance_tamper_raises_its_code(tmp_path: Path, code: str, edit: Edit) -> None:
    folder = copied(tmp_path)
    before = provenance.gate(bundle.load(tmp_path, entry()))
    edit(folder)
    found = provenance.gate(bundle.load(tmp_path, entry()))
    assert before == []
    assert code in {f.code for f in found}
    assert all(f.path.startswith(f"artifacts/{folder.name}") and f.message for f in found)


def test_every_provenance_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _ in TAMPERS)
    assert set(counts) == set(provenance.HINTS)
    assert min(counts.values()) >= 2
