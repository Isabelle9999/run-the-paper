import json
import shutil
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from rtp import contract, hash
from rtp.gates import bundle, vectors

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


def bare(tmp_path: Path) -> Path:
    """that copy without its committed suites, so a test judges only the suite it writes"""
    folder = copied(tmp_path)
    for p in folder.glob("vectors.*.json"):
        p.unlink()
    return folder


def only(folder: Path, kind: str) -> Path:
    """The one document of a kind the folder holds; a second one would make the pick an order's."""
    found = list(folder.glob(f"{kind}.*.json"))
    assert len(found) == 1, found
    return found[0]


def put(folder: Path, name: str, doc: object) -> None:
    (folder / name).write_text(json.dumps(doc), encoding="utf-8", newline="\n")


def write(folder: Path, kind: str, doc: object) -> str:
    """One document as a producer writes it: canonical text plus one newline, named by its hash."""
    name = f"{kind}.{hash.sha256(hash.canonical(doc))}.json"
    (folder / name).write_text(hash.canonical(doc) + "\n", encoding="utf-8", newline="\n")
    return name


def tensor(shape: list[int]) -> dict[str, object]:
    n = 1
    for d in shape:
        n *= d
    return {"shape": shape, "data": ["1/2"] * n}


def point(x: str) -> dict[str, object]:
    return {"shape": [], "lo": [x], "hi": [x]}


def case(signature: dict[str, Any], g: int, t: int) -> dict[str, object]:
    """One case of the spec's signature at the sizes given, every output a point."""
    sizes = {"g": g, "t": t}
    ins = signature["inputs"] + signature["parameters"]
    return {
        "inputs": {p["name"]: tensor([sizes[d] for d in p["shape"]]) for p in ins},
        "outputs": {p["name"]: point("-1/3") for p in signature["outputs"]},
    }


def suite(folder: Path, **over: object) -> dict[str, Any]:
    """An exact suite of the spec in the folder: two cases, the second judging nothing."""
    p = only(folder, "spec")
    spec = json.loads(p.read_text(encoding="utf-8"))
    blank = dict(case(spec["signature"], 1, 1), outputs={})
    doc: dict[str, Any] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": p.name.split(".")[1],
        "assignment": {v["id"]: v["options"][0] for v in spec["variants"]},
        "format": "exact",
        "cases": [case(spec["signature"], 2, 3), blank],
        "generator": {"grid": "g", "singular": ["one token"], "seed": 1},
        "engine": "lean_exact",
    }
    doc.update(over)
    return doc


def swap(change: Callable[[dict[str, Any]], object]) -> Edit:
    """The one suite, changed and written again under the hash of what it now holds."""

    def apply(folder: Path) -> None:
        p = only(folder, "vectors")
        doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
        p.unlink()
        change(doc)
        write(folder, "vectors", doc)

    return apply


def resign(change: Callable[[dict[str, Any]], object]) -> Edit:
    """The spec's signature changed where it stands, the suite left as it was written."""

    def apply(folder: Path) -> None:
        p = only(folder, "spec")
        doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
        change(doc["signature"])
        p.write_text(hash.canonical(doc) + "\n", encoding="utf-8", newline="\n")

    return apply


def first(change: Callable[[dict[str, Any]], object]) -> Edit:
    """The first case of the suite changed."""
    return swap(lambda d: change(d["cases"][0]))


def out(d: dict[str, Any]) -> dict[str, Any]:
    o: dict[str, Any] = next(iter(d["outputs"].values()))
    return o


def mask(d: dict[str, Any]) -> dict[str, Any]:
    m: dict[str, Any] = d["inputs"]["mask"]
    return m


def test_the_committed_artifacts_raise_no_vectors_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert vectors.gate(bundle.load(ROOT, e)) == []


def test_a_suite_the_producer_could_write_raises_no_finding(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    write(folder, "vectors", suite(folder))
    widened = suite(folder, engine="lean_interval", format="binary32")
    out(widened["cases"][0]).update(lo=["-1/2"], hi=["0"])
    write(folder, "vectors", widened)
    b = bundle.load(tmp_path, entry())
    for name in b.docs:
        if bundle.kind(name) == "vectors":
            contract.Vectors.model_validate(b.docs[name])
    assert vectors.gate(b) == []


ODD_CASES: list[object] = [
    "a case is an object",
    {"inputs": [], "outputs": "none"},  # no input is missing from what is no object
    {"outputs": {"out": point("1")}},
    {
        "inputs": {
            "logp": "a tensor is an object",
            "mask": {"shape": [2, True], "data": ["1"]},  # a size that is no size
            "reward": {"shape": [2], "data": "1"},
            "logpOld": {"shape": [2, 1], "data": ["1", "1"]},
            "logpRef": {"data": ["1"]},
        },
        "outputs": {
            "out": {"shape": [], "lo": [1], "hi": ["1"]},
            "aux": {"shape": [], "lo": ["0.5"], "hi": ["2/4"]},  # no rational the contract takes
            "beta": "an enclosure is an object",
        },
    },
]


def test_a_document_of_any_shape_raises_no_vectors_exception(tmp_path: Path) -> None:
    folder = bare(tmp_path)
    put(folder, f"vectors.{HEX}.json", {"engine": "lean_exact", "format": 5, "cases": ODD_CASES})
    put(folder, f"vectors.{'b' * 64}.json", ["a suite is an object"])
    found = vectors.gate(bundle.load(tmp_path, entry()))
    assert all(f.code in vectors.HINTS and f.path.startswith("artifacts/grpo/") for f in found)
    assert {f.message for f in found} == {  # what is no number, no size or no object is skipped
        "case 3: aux is no output the signature declares",
        "case 3: beta is no output the signature declares",
    }
    shape: list[object] = [{}]  # a size of the signature that is no size is the schema gate's
    resign(lambda s: s.update(outputs=[{"name": "out", "shape": shape, "role": "output"}]))(folder)
    odd = {"inputs": {}, "outputs": {"out": {"shape": [2], "lo": ["0", "0"], "hi": ["0", "0"]}}}
    put(folder, f"vectors.{HEX}.json", {"cases": [odd]})
    found = vectors.gate(bundle.load(tmp_path, entry()))
    ports = ("logp", "logpOld", "logpRef", "reward", "mask")
    assert {f.message for f in found} == {f"case 0: the input {p} is missing" for p in ports}
    put(folder, f"spec.{'c' * 64}.json", {})
    assert vectors.gate(bundle.load(tmp_path, entry())) == []  # two specs: no signature to read
    shutil.rmtree(folder)
    folder.mkdir()
    put(folder, f"spec.{HEX}.json", {"signature": "a signature is an object"})
    write(folder, "vectors", suite(copied(tmp_path / "elsewhere")))
    assert vectors.gate(bundle.load(tmp_path, entry())) == []


def unfill(d: dict[str, Any]) -> None:
    """One more lower bound than the output's shape has entries."""
    out(d)["lo"].append("0")


def disagree(d: dict[str, Any]) -> None:
    """The mask one token longer than the log-probabilities, the data still filling its shape."""
    d["inputs"]["mask"] = tensor([2, 4])


TAMPERS: list[tuple[str, str, Edit]] = [
    ("vectors/enclosure", "empty enclosure", first(lambda c: out(c).update(lo=["1"], hi=["0"]))),
    ("vectors/enclosure", "bounds that do not fill the shape", first(unfill)),
    (
        "vectors/enclosure",
        "an empty enclosure in an interval suite",
        swap(lambda d: [d.update(engine="lean_interval"), out(d["cases"][0]).update(hi=["-1"])]),
    ),
    (
        "vectors/shape",
        "an input the signature does not declare",
        first(lambda c: c["inputs"].update(beta=tensor([]))),
    ),
    (
        "vectors/shape",
        "an input the signature declares and the case omits",
        first(lambda c: c["inputs"].pop("reward")),
    ),
    ("vectors/shape", "a dimension two ports disagree on", first(disagree)),
    (
        "vectors/shape",
        "some outputs but not every one",
        resign(lambda s: s["outputs"].append({"name": "aux", "shape": [], "role": "output"})),
    ),
    (
        "vectors/shape",
        "input data that does not fill its shape",
        first(lambda c: mask(c)["data"].pop()),
    ),
    (
        "vectors/shape",
        "an output the signature does not declare",
        first(lambda c: c["outputs"].update(aux=point("0"))),
    ),
    (
        "vectors/shape",
        "a port at another rank",
        first(lambda c: c["inputs"].update(reward=tensor([2, 1]))),
    ),
    (
        "vectors/shape",
        "a size the signature fixes",
        resign(lambda s: s["inputs"][3].update(shape=[3])),
    ),
    (
        "vectors/shape",
        "a parameter the case omits",
        resign(
            lambda s: s["parameters"].append({"name": "beta", "shape": [], "role": "parameter"})
        ),
    ),
    (
        "vectors/engine",
        "an exact suite with a widened output",
        first(lambda c: out(c).update(hi=["0"])),
    ),
    (
        "vectors/engine",
        "an exact suite judged in another format",
        swap(lambda d: d.update(format="binary64")),
    ),
    ("vectors/unjudged", "a drawn case without its output", first(lambda c: c.update(outputs={}))),
    (
        "vectors/unjudged",
        "fewer cases than singular inputs",
        swap(lambda d: d["generator"].update(singular=["zero mask", "one token", "equal rewards"])),
    ),
]


@pytest.mark.parametrize(
    ("code", "edit"), [pytest.param(code, edit, id=how) for code, how, edit in TAMPERS]
)
def test_vectors_tamper_raises_its_code(tmp_path: Path, code: str, edit: Edit) -> None:
    folder = bare(tmp_path)
    write(folder, "vectors", suite(folder))
    before = vectors.gate(bundle.load(tmp_path, entry()))
    edit(folder)
    found = vectors.gate(bundle.load(tmp_path, entry()))
    assert before == []
    assert code in {f.code for f in found}
    assert all(f.path.startswith(f"artifacts/{folder.name}/vectors.") and f.message for f in found)


def test_every_vectors_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _ in TAMPERS)
    assert set(counts) == set(vectors.HINTS)
    assert min(counts.values()) >= 2
