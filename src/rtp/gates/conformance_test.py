import json
import shutil
from collections import Counter
from collections.abc import Callable
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any, get_args

import pytest

from rtp import contract, hash
from rtp.gates import bundle, conformance, store

ROOT = Path(__file__).resolve().parents[3]
FIXTURES = ROOT / "schema" / "fixtures" / "verdicts"
HEX = "a" * 64
MODES = ("white", "black")
Change = Callable[[dict[str, Any], Path], object]
Edit = Callable[[Path], None]


def doc_of(p: Path) -> dict[str, Any]:
    doc: dict[str, Any] = json.loads(p.read_text(encoding="utf-8"))
    return doc


def entry() -> contract.SpecEntry:
    """The entry the fixtures' small spec would have in specs.json."""
    (p,) = FIXTURES.glob("spec.*.json")
    s = doc_of(p)
    return contract.SpecEntry(
        id=s["id"],
        family=s["family"],
        title=s["title"],
        module=s["lean"]["module"],
        declaration=s["lean"]["declaration"],
        papers=[],
        tags=[],
    )


def tree(tmp_path: Path) -> Path:
    """The fixtures laid out as `rtp conform` writes them: verdicts in the store, records apart."""
    folder = tmp_path / "artifacts" / entry().id.removeprefix("rtp:")
    sub = {"verdict": store.STORE, "capture": bundle.CAPTURES, "run": bundle.CAPTURES}
    for at in set(sub.values()):
        (folder / at).mkdir(parents=True)
    for p in FIXTURES.glob("*.json"):
        shutil.copy(p, folder / sub.get(p.name.split(".")[0], "") / p.name)
    return folder


def gated(tmp_path: Path) -> list[bundle.Finding]:
    return conformance.gate(bundle.load(tmp_path, entry()))


def write(folder: Path, doc: object) -> str:
    """A verdict as the producer writes it: canonical text plus one newline, named by its hash."""
    name = f"verdict.{hash.sha256(hash.canonical(doc))}.json"
    (folder / store.STORE / name).write_text(hash.canonical(doc) + "\n", encoding="utf-8")
    return name


def pick(folder: Path, mode: str, outcome: str) -> Path:
    """The first stored verdict of a mode and an outcome judged at the default assignment."""
    return min(
        p
        for p in (folder / store.STORE).glob("verdict.*.json")
        if (doc_of(p)["mode"], doc_of(p)["outcome"]) == (mode, outcome) and "at" not in doc_of(p)
    )


def judged_at(folder: Path) -> Path:
    """The stored verdict judged at an assignment other than the default."""
    (p,) = (p for p in (folder / store.STORE).glob("verdict.*.json") if "at" in doc_of(p))
    return p


def record(folder: Path, of: str, judged: bool = True) -> str:
    """The hash of the first capture or run that holds graphs or outputs, or that does not."""
    return min(
        p.name
        for p in (folder / bundle.CAPTURES).glob(f"{of}.*.json")
        if (doc_of(p).get("rejection") is None and doc_of(p).get("reason") is None) == judged
    ).split(".")[1]


def unloaded(folder: Path) -> str:
    """the hash of a run of the first judged run's target whose child did not finish"""
    doc = doc_of(folder / bundle.CAPTURES / f"run.{record(folder, 'run')}.json")
    doc.update(outputs=None, reason="the child exited 1")
    h = hash.sha256(hash.canonical(doc))
    (folder / bundle.CAPTURES / f"run.{h}.json").write_text(
        hash.canonical(doc) + "\n", encoding="utf-8"
    )
    return h


def suite(folder: Path, default: bool) -> str:
    """The hash of the default suite, or of the first other one."""
    named = doc_of(folder / bundle.LATEST)["vectors"]
    name = min(p.name for p in folder.glob("vectors.*.json") if (p.name == named) == default)
    return name.split(".")[1]


def defaults(folder: Path) -> dict[str, str]:
    (p,) = folder.glob("spec.*.json")
    return {v["id"]: v["default"] for v in doc_of(p)["variants"]}


def bound(folder: Path) -> str:
    """the theorem of the spec's first property, proved"""
    (p,) = folder.glob("spec.*.json")
    lean: str = doc_of(p)["properties"][0]["lean"]
    return lean


def fits(f: Path, h: str) -> dict[str, Any]:
    """the enclosure of a suite of the folder as rtp_conform names it, with its theorem and width"""
    w = conformance.width(doc_of(f / f"vectors.{h}.json"))
    return {"source": "enclosure", "id": h, "theorem": conformance.WITHIN, "width": w}


def consistent(d: dict[str, Any], f: Path) -> None:
    d.update(outcome="consistent", localization=None, tolerance=fits(f, d["vectorsHash"]))


def numerical(d: dict[str, Any], f: Path) -> None:
    d.update(outcome="numerical", localization=None)
    d.update(tolerance={"source": "proved_bound", "id": bound(f)})


def structural(d: dict[str, Any], _f: Path) -> None:
    d.update(outcome="structural", localization=None)


REFUSED: dict[tuple[str, str], tuple[str, Change]] = {  # what rtp_conform does not print
    ("white", "numerical"): ("structural", numerical),
    ("black", "numerical"): ("consistent", numerical),
    ("black", "structural"): ("consistent", structural),
}


def verdict(mode: str, outcome: str, change: Change) -> Edit:
    """The first stored verdict of a mode and an outcome, changed and written again under its new
    hash; of an outcome no fixture has, a fixture's verdict relabelled first."""
    was, relabel = REFUSED.get((mode, outcome), (outcome, lambda _d, _f: None))

    def apply(folder: Path) -> None:
        p = pick(folder, mode, was)
        doc = doc_of(p)
        p.unlink()
        relabel(doc, folder)
        change(doc, folder)
        write(folder, doc)

    return apply


def beside(how: Change) -> Change:
    """the verdict left as it is, and a second one of its record written beside it"""

    def apply(d: dict[str, Any], f: Path) -> None:
        other = json.loads(json.dumps(d))
        how(other, f)
        write(f, other)

    return apply


def nowhere(d: dict[str, Any], _f: Path) -> None:
    d.update(inputsHash=HEX, captureHash=HEX)


def as_run(d: dict[str, Any], f: Path) -> None:
    d.update(inputsHash=record(f, "capture"))


def raising(d: dict[str, Any], f: Path) -> None:
    """the verdict's run, its target raising on the first case its suite judges"""
    doc = doc_of(f / bundle.CAPTURES / f"run.{d['inputsHash']}.json")
    cases = doc_of(f / f"vectors.{doc['vectorsHash']}.json")["cases"]
    k = next(k for k, c in enumerate(cases) if c["outputs"])
    doc["outputs"][k] = {"reason": "PermissionError: write refused"}
    h = hash.sha256(hash.canonical(doc))
    (f / bundle.CAPTURES / f"run.{h}.json").write_text(hash.canonical(doc) + "\n", encoding="utf-8")
    d.update(inputsHash=h)


def one_pinned(d: dict[str, Any], _f: Path) -> None:
    d["assignment"].popitem()


def at_default(d: dict[str, Any], f: Path) -> None:
    d.update(assignment=defaults(f))


def proved_bound(d: dict[str, Any], f: Path) -> None:
    d.update(tolerance={"source": "proved_bound", "id": suite(f, True)})


def enclosure(d: dict[str, Any], f: Path) -> None:
    d.update(tolerance=fits(f, suite(f, True)))


def other_suite(d: dict[str, Any], f: Path) -> None:
    d.update(tolerance=fits(f, suite(f, False)))


def graph_bound(d: dict[str, Any], _f: Path) -> None:
    d.update(tolerance={"source": "proved_bound", "id": conformance.PROVED})


def evaluated(d: dict[str, Any], _f: Path) -> None:
    """the bound of the graph's evaluation, which shows no separation"""
    d.update(tolerance={"source": "proved_bound", "id": "RunThePaper.Conform.Ieee.eval_contains"})


def junk(_d: dict[str, Any], f: Path) -> None:
    """a file under captures/ that names no record"""
    (f / bundle.CAPTURES / "notes.txt").write_text("a note\n", encoding="utf-8")


def orphan(d: dict[str, Any], f: Path) -> None:
    """the verdict's record, written again with another target under its own hash"""
    of = conformance.RECORD[d["mode"]]
    doc = doc_of(f / bundle.CAPTURES / f"{of}.{d['inputsHash']}.json")
    doc["target"]["entry"] = "another"
    h = hash.sha256(hash.canonical(doc))
    (f / bundle.CAPTURES / f"{of}.{h}.json").write_text(
        hash.canonical(doc) + "\n", encoding="utf-8"
    )


def rerun(how: Callable[[dict[str, Any]], object]) -> Change:
    """the run a white verdict names, changed by `how` and written under its own hash, named"""

    def apply(d: dict[str, Any], f: Path) -> None:
        doc = doc_of(f / bundle.CAPTURES / f"run.{d['runHash']}.json")
        how(doc)
        h = hash.sha256(hash.canonical(doc))
        (f / bundle.CAPTURES / f"run.{h}.json").write_text(
            hash.canonical(doc) + "\n", encoding="utf-8"
        )
        d.update(runHash=h)

    return apply


def repoint(d: dict[str, Any], f: Path) -> None:
    """the verdict, its record and the run beside it pointed at another suite, each re-hashed"""
    vh = suite(f, False)
    for key, of in (("inputsHash", conformance.RECORD[d["mode"]]), ("runHash", "run")):
        if d.get(key) is None:
            continue
        doc = doc_of(f / bundle.CAPTURES / f"{of}.{d[key]}.json")
        doc["vectorsHash"] = vh
        h = hash.sha256(hash.canonical(doc))
        (f / bundle.CAPTURES / f"{of}.{h}.json").write_text(
            hash.canonical(doc) + "\n", encoding="utf-8"
        )
        d[key] = h
    d.update(vectorsHash=vh, tolerance=fits(f, vh))
    if d["mode"] == "white":
        d.update(captureHash=d["inputsHash"])


def stated(_d: dict[str, Any], f: Path) -> None:
    """the property the verdict names, stated and not proved"""
    (p,) = f.glob("spec.*.json")
    s = doc_of(p)
    s["properties"][0]["status"] = "stated"
    p.write_text(hash.canonical(s) + "\n", encoding="utf-8")


TAMPERS: list[tuple[str, str, str, str, Change]] = [
    ("conformance/evidence", "consistent", "white", "naming no capture here", nowhere),
    ("conformance/evidence", "numerical", "black", "naming a capture as its run", as_run),
    ("conformance/evidence", "variant", "white", "beside a file under captures/", junk),
    ("conformance/evidence", "consistent", "black", "beside a run no verdict names", orphan),
    (
        "conformance/evidence",
        "consistent",
        "white",
        "naming no run here",
        lambda d, _f: d.update(runHash=HEX),
    ),
    (
        "conformance/evidence",
        "structural",
        "white",
        "beside a run in another format",
        rerun(lambda r: r.update(format="binary32")),
    ),
    (
        "conformance/outcome",
        "consistent",
        "black",
        "with no suite",
        lambda d, _f: d.update(vectorsHash=None),
    ),
    (
        "conformance/outcome",
        "unsupported",
        "white",
        "with no reason",
        lambda d, _f: d.pop("reason"),
    ),
    ("conformance/outcome", "unsupported", "black", "with a tolerance", enclosure),
    ("conformance/outcome", "consistent", "white", "judging another suite", repoint),
    ("conformance/outcome", "variant", "black", "on a run that raised on a case", raising),
    ("conformance/outcome", "structural", "black", "as no producer writes", lambda _d, _f: None),
    ("conformance/assignment", "variant", "white", "pinning one variant only", one_pinned),
    ("conformance/assignment", "variant", "black", "at the default assignment", at_default),
    (
        "conformance/localization",
        "structural",
        "white",
        "at a node the capture lacks",
        lambda d, _f: d["localization"].update(node=10**6),
    ),
    (
        "conformance/localization",
        "structural",
        "white",
        "whose code is not the node s",
        lambda d, _f: d["localization"].update(code="aten.sum.default at mutants.py:3"),
    ),
    (
        "conformance/localization",
        "structural",
        "white",
        "with no localization",
        lambda d, _f: d.update(localization=None),
    ),
    (
        "conformance/localization",
        "structural",
        "white",
        "localized at no node",
        lambda d, _f: d["localization"].pop("node"),
    ),
    (
        "conformance/localization",
        "structural",
        "white",
        "naming no clause",
        lambda d, _f: d["localization"].pop("clause"),
    ),
    (
        "conformance/alternatives",
        "structural",
        "white",
        "naming a clause the spec lacks",
        lambda d, _f: d["localization"].update(alternatives=["rtp:grpo:c99"]),
    ),
    (
        "conformance/alternatives",
        "structural",
        "white",
        "naming its own clause",
        lambda d, _f: d["localization"].update(alternatives=[d["localization"]["clause"]]),
    ),
    (
        "conformance/contradiction",
        "structural",
        "white",
        "beside a consistent verdict of its capture",
        beside(consistent),
    ),
    (
        "conformance/contradiction",
        "consistent",
        "black",
        "beside an unsupported verdict of its run",
        beside(lambda d, _f: d.update(outcome="unsupported", tolerance=None, reason="none")),
    ),
    (
        "conformance/contradiction",
        "variant",
        "black",
        "beside another variant verdict at its assignment",
        beside(lambda d, _f: d.update(reason="a second reading")),
    ),
    (
        "conformance/contradiction",
        "unsupported",
        "white",
        "beside a structural verdict naming its capture",
        beside(
            lambda d, f: d.update(
                outcome="structural",
                reason=None,
                inputsHash=record(f, "capture"),
                tolerance={"source": "proved_bound", "id": conformance.PROVED},
            )
        ),
    ),
    ("conformance/tolerance", "consistent", "white", "with a proved bound", proved_bound),
    ("conformance/tolerance", "numerical", "white", "with an enclosure", enclosure),
    ("conformance/tolerance", "numerical", "white", "naming the graph's bound", graph_bound),
    ("conformance/tolerance", "numerical", "black", "naming a stated property", stated),
    (
        "conformance/tolerance",
        "numerical",
        "white",
        "naming the spec's first proved property",
        lambda _d, _f: None,
    ),
    (
        "conformance/tolerance",
        "numerical",
        "black",
        "naming the spec's first proved property",
        lambda _d, _f: None,
    ),
    ("conformance/tolerance", "variant", "white", "with a proved bound", graph_bound),
    ("conformance/tolerance", "variant", "black", "with a proved bound", graph_bound),
    (
        "conformance/tolerance",
        "consistent",
        "black",
        "with a tolerance naming another suite",
        other_suite,
    ),
    ("conformance/tolerance", "consistent", "black", "naming the graph's bound", graph_bound),
    (
        "conformance/tolerance",
        "consistent",
        "white",
        "resting on another theorem",
        lambda d, _f: d["tolerance"].update(theorem=conformance.PROVED),
    ),
    (
        "conformance/tolerance",
        "variant",
        "black",
        "with no width",
        lambda d, _f: d["tolerance"].pop("width"),
    ),
    (
        "conformance/tolerance",
        "consistent",
        "black",
        "with a width that is not the suite s",
        lambda d, _f: d["tolerance"].update(width="1"),
    ),
    ("conformance/tolerance", "structural", "white", "naming the evaluation s bound", evaluated),
    (
        "conformance/at",
        "consistent",
        "black",
        "judged at the default assignment",
        lambda d, f: d.update(at=defaults(f)),
    ),
    (
        "conformance/at",
        "consistent",
        "white",
        "judged at an assignment whose suite it does not judge",
        lambda d, f: d.update(at=doc_of(f / f"vectors.{suite(f, False)}.json")["assignment"]),
    ),
]


def test_the_committed_artifacts_raise_no_conformance_finding() -> None:
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        assert conformance.gate(bundle.load(ROOT, e)) == []


def test_the_fixtures_pass_every_gate_and_cover_every_outcome_rtp_conform_prints(
    tmp_path: Path,
) -> None:
    """Each made by rtp conform on a target of this repository at its current text, as the
    README says, beside the committed spec and suites; an outcome it does not print is
    relabelled."""
    folder = tree(tmp_path)
    b = bundle.load(tmp_path, entry())
    assert [f for g in store.GATES for f in g(b)] == []
    held = conformance.records(folder)
    note = (FIXTURES / "README.md").read_text(encoding="utf-8")
    seen, hidden = set(), False
    for name, doc in b.docs.items():
        if bundle.kind(name) == "verdict":
            v = contract.Verdict.model_validate(doc)
            hidden |= bool(v.localization and v.localization.alternatives)
            assert name.startswith(f"{store.STORE}/")
            assert f"{conformance.RECORD[v.mode]}.{v.inputsHash}.json" in held
            text = (ROOT / v.target.repository).read_bytes().decode("utf-8")
            assert v.target.commit == f"sha256:{hash.sha256(text)}"
            assert f"`verdict.{hash.hash_of(v)[:8]}`" in note
            seen.add((v.mode, v.outcome))
    assert all(f"`{n.split('.')[0]}.{n.split('.')[1][:8]}`" in note for n in held)
    assert seen | REFUSED.keys() == set(product(MODES, get_args(contract.Outcome)))
    assert not seen & REFUSED.keys()
    assert hidden  # a structural verdict naming the clauses computed inside its clause
    for p in FIXTURES.glob("*.json"):
        if p.name.split(".")[0] in ("spec", "vectors", "latest"):
            assert p.read_bytes() == (ROOT / "artifacts" / "grpo" / p.name).read_bytes()


@pytest.mark.parametrize(("mode", "outcome"), sorted(REFUSED))
def test_a_relabelled_fixture_is_refused_for_its_outcome(
    tmp_path: Path, mode: str, outcome: str
) -> None:
    folder = tree(tmp_path)
    verdict(mode, outcome, lambda _d, _f: None)(folder)
    found = gated(tmp_path)
    code = "conformance/tolerance" if outcome == "numerical" else "conformance/outcome"
    assert {f.code for f in found} == {code}
    assert any(f.message.startswith(f"a {mode} verdict is {outcome}: ") for f in found)
    assert doc_of(pick(folder, mode, outcome))["outcome"] == outcome


@pytest.mark.parametrize(
    ("code", "edit"),
    [
        pytest.param(code, verdict(mode, outcome, change), id=f"{outcome} {mode} {how}")
        for code, outcome, mode, how, change in TAMPERS
    ],
)
def test_conformance_tamper_raises_its_code(tmp_path: Path, code: str, edit: Edit) -> None:
    folder = tree(tmp_path)
    before = gated(tmp_path)
    edit(folder)
    found = gated(tmp_path)
    assert before == []
    assert code in {f.code for f in found}
    at = (f"{store.STORE}/verdict.", f"{bundle.CAPTURES}/")  # a record a tamper left unnamed
    assert all(f.path.startswith(tuple(f"artifacts/{folder.name}/{a}" for a in at)) for f in found)
    assert all(f.code in conformance.HINTS and f.message for f in found)


def test_every_conformance_code_has_a_hint_and_two_tampers() -> None:
    counts = Counter(code for code, _, _, _, _ in TAMPERS)
    assert set(counts) == set(conformance.HINTS)
    assert min(counts.values()) >= 2


def test_the_tamper_table_names_every_outcome_in_both_modes() -> None:
    named = {(mode, outcome) for _, outcome, mode, _, _ in TAMPERS}
    assert named == set(product(MODES, get_args(contract.Outcome)))


ODD: list[object] = [
    "a verdict is an object",
    {"mode": "grey", "outcome": "consistent"},
    {"mode": "white", "inputsHash": 5, "outcome": 5, "tolerance": "a tolerance is an object"},
    {"mode": "black", "outcome": "variant", "assignment": [], "tolerance": {"source": 1}},
    {"mode": "white", "outcome": "structural", "localization": {"node": True}, "inputsHash": HEX},
]


def test_a_document_of_any_shape_raises_no_conformance_exception(tmp_path: Path) -> None:
    folder = tree(tmp_path)
    for k, doc in enumerate(ODD):
        (folder / store.STORE / f"verdict.{str(k) * 64}.json").write_text(json.dumps(doc))
    (folder / bundle.CAPTURES / f"capture.{HEX}.json").write_bytes(b"\xff not utf-8")
    (folder / bundle.CAPTURES / "a folder").mkdir()
    found = gated(tmp_path)
    assert all(f.code in conformance.HINTS and f.message for f in found)
    assert {f.path.rpartition("/")[2] for f in found} <= {
        f"verdict.{str(k) * 64}.json" for k in range(5)
    } | {f"capture.{HEX}.json"}
    assert conformance.records(folder)[f"capture.{HEX}.json"][1] is None  # no document
    assert "a folder" not in conformance.records(folder)


def test_a_file_under_captures_that_is_no_record_a_verdict_names_is_evidence(
    tmp_path: Path,
) -> None:
    folder = tree(tmp_path)
    (folder / bundle.CAPTURES / "notes.txt").write_text("a note\n", encoding="utf-8")
    (folder / bundle.CAPTURES / f"capture.{HEX}.json").write_text("[]\n", encoding="utf-8")
    (folder / bundle.CAPTURES / f"run.{HEX}.json").write_text('{"a": 1}\n', encoding="utf-8")
    b = bundle.load(tmp_path, entry())
    found = conformance.gate(b)
    assert {f.code for f in found} == {"conformance/evidence"}
    cap, run = f"captures/capture.{HEX}.json", f"captures/run.{HEX}.json"
    notes = "captures/notes.txt"
    assert {(f.path, f.message) for f in found} == {
        (bundle.at(b, notes), f"{notes} is named as no capture or run record"),
        (bundle.at(b, notes), f"{notes} holds no record"),
        (bundle.at(b, notes), f"no verdict names {notes}"),
        (bundle.at(b, cap), f"{cap} holds no record"),
        (bundle.at(b, cap), f"no verdict names {cap}"),
        (bundle.at(b, run), f"no verdict names {run}"),
    }


def test_a_record_named_only_by_a_verdict_of_the_other_mode_is_evidence(tmp_path: Path) -> None:
    """a white verdict names a capture, not a run of the same digest"""
    folder = tree(tmp_path)
    h = record(folder, "capture")
    name = f"run.{h}.json"
    (folder / bundle.CAPTURES / name).write_text('{"a": 1}\n', encoding="utf-8")
    assert {f.message for f in gated(tmp_path)} == {f"no verdict names captures/{name}"}


def said(tmp_path: Path, mode: str, outcome: str, change: Change) -> set[str]:
    """the messages of one changed fixture verdict"""
    folder = tree(tmp_path)
    verdict(mode, outcome, change)(folder)
    return {f.message for f in gated(tmp_path)}


@pytest.mark.parametrize(
    ("mode", "outcome", "change", "message"),
    [
        (
            "white",
            "structural",
            lambda d, _f: d.update(captureHash=HEX),
            "is not the inputs hash",
        ),
        (
            "white",
            "numerical",
            lambda d, f: d.update(inputsHash=record(f, "capture", False)),
            "on a record that holds no graph or no output",
        ),
        (
            "black",
            "numerical",
            lambda d, f: d.update(inputsHash=unloaded(f)),
            "on a record that holds no graph or no output",
        ),
        (
            "white",
            "structural",
            lambda d, f: d.update(inputsHash=record(f, "capture", False)),
            "node 15 is no node of every graph of the capture",
        ),
        (
            "white",
            "structural",
            lambda d, _f: d.update(inputsHash=HEX),
            f"captures/ holds no capture of the inputs hash {HEX}",
        ),
        (
            "white",
            "variant",
            lambda d, f: d.update(tolerance={"source": "enclosure", "id": suite(f, True)}),
            "is no suite of the verdict's assignment",
        ),
        (
            "black",
            "variant",
            lambda d, _f: d["assignment"].update({"rtp:grpo:v:clip": "none"}),
            "is no suite of the verdict's assignment",
        ),
        (
            "black",
            "variant",
            lambda d, _f: d.update(tolerance={"source": "enclosure", "id": "a suite"}),
            "is no suite of the verdict's assignment",
        ),
        (
            "black",
            "variant",
            lambda d, _f: d.update(
                tolerance={"source": "proved_bound", "id": "Ieee.eval_contains"}
            ),
            "the bound Ieee.eval_contains is not RunThePaper.Conform.apart_sound",
        ),
        (
            "white",
            "numerical",
            lambda d, _f: d.update(
                tolerance={"source": "proved_bound", "id": "RunThePaper.Conform.anything"}
            ),
            "a white verdict is numerical: no theorem bounds the IEEE comparison",
        ),
        (
            "black",
            "numerical",
            graph_bound,
            "a black verdict is numerical: no theorem bounds the IEEE comparison",
        ),
        (
            "white",
            "structural",
            lambda d, _f: d.update(tolerance={"source": "proved_bound", "id": "rtp:grpo:p1"}),
            "the bound rtp:grpo:p1 is not RunThePaper.Conform.apart_sound",
        ),
        (
            "white",
            "structural",
            evaluated,
            "Ieee.eval_contains is not RunThePaper.Conform.apart_sound",
        ),
        (
            "white",
            "variant",
            lambda d, _f: d["tolerance"].update(theorem="RunThePaper.Conform.Ieee.eval_contains"),
            "rests on RunThePaper.Conform.Ieee.eval_contains, not RunThePaper.Conform.within_sound",
        ),
        (
            "black",
            "variant",
            lambda d, _f: d["tolerance"].pop("width"),
            "the width None is not the widest enclosure of a committed suite",
        ),
        (
            "white",
            "consistent",
            lambda d, _f: d["tolerance"].update(width="0"),
            "the width 0 is not the widest enclosure of a committed suite",
        ),
        (
            "white",
            "variant",
            lambda d, _f: d.update(tolerance={"source": "enclosure", "id": "ab" * 32}),
            "ababab is no suite of the verdict's assignment",
        ),
        (
            "black",
            "unsupported",
            beside(lambda d, _f: d.update(reason="another reason")),
            "of the same inputsHash",
        ),
        (
            "white",
            "variant",
            beside(lambda d, _f: d.update(captureHash=HEX)),
            "says variant of the same inputsHash",
        ),
        (
            "black",
            "consistent",
            graph_bound,
            "a black consistent verdict's tolerance is proved_bound, not enclosure",
        ),
        (
            "black",
            "structural",
            lambda _d, _f: None,
            "a black verdict is structural: with no graph a numerical difference looks alike",
        ),
        (
            "black",
            "consistent",
            raising,
            "a consistent verdict on a run whose target raised on case 1",
        ),
        (
            "white",
            "consistent",
            lambda d, _f: d.pop("runHash"),
            "captures/ holds no run of the run hash None",
        ),
        (
            "white",
            "variant",
            rerun(lambda r: r["target"].update(entry="another")),
            "names another target",
        ),
        (
            "white",
            "structural",
            rerun(lambda r: r["ports"].update(mask="weights")),
            "has another ports than the capture",
        ),
        (
            "white",
            "unsupported",
            rerun(lambda r: r.update(specHash=HEX)),
            "names another specHash",
        ),
    ],
    ids=[
        "a capture hash that is not the inputs hash",
        "a judged white verdict on a rejection",
        "a judged black verdict on a run with no outputs",
        "a localization in a capture with no graph",
        "a localization with no capture to read",
        "a variant enclosure that is the default suite",
        "a variant enclosure that is another assignment's suite",
        "a variant enclosure that is no digest",
        "a bound proved elsewhere",
        "a white numerical verdict, whatever bound it names",
        "a black numerical verdict naming the graph's bound",
        "a structural bound that is not the separation's",
        "a structural bound that is the graph evaluation's",
        "an enclosure resting on another theorem",
        "an enclosure with no width",
        "an enclosure narrower than its suite",
        "a variant enclosure no committed suite has",
        "two outcomes of one run",
        "a variant of one capture at its assignment, under another capture hash",
        "a black bound about a graph no run evaluates",
        "a black structural verdict",
        "a judged black verdict on a run that raised",
        "a white verdict naming no run",
        "a white verdict beside a run of another target",
        "a white verdict beside a run of other ports",
        "a white verdict beside a run of another spec",
    ],
)
def test_a_rule_the_tamper_table_does_not_reach_raises_its_finding(
    tmp_path: Path, mode: str, outcome: str, change: Change, message: str
) -> None:
    assert any(message in m for m in said(tmp_path, mode, outcome, change))


@pytest.mark.parametrize(
    ("alts", "clause", "message"),
    [
        (["rtp:grpo:c1", "rtp:grpo:c1"], True, "an alternative repeats"),
        ([], True, "the localization names no alternative"),
        ("rtp:grpo:c1", True, "the localization names no alternative"),
        (["rtp:grpo:c1"], False, "the localization names alternatives and no clause"),
    ],
)
def test_alternatives_are_clauses_named_once_beside_the_clause(
    tmp_path: Path, alts: object, clause: bool, message: str
) -> None:
    def change(d: dict[str, Any], _f: Path) -> None:
        d["localization"]["alternatives"] = alts
        if not clause:
            d["localization"].pop("clause")

    assert message in said(tmp_path, "white", "structural", change)


def test_alternatives_are_held_to_no_spec_when_the_folder_has_no_one_spec(tmp_path: Path) -> None:
    folder = tree(tmp_path)
    unknown = {"alternatives": ["rtp:grpo:c99"]}
    verdict("white", "structural", lambda d, _f: d["localization"].update(unknown))(folder)
    assert "rtp:grpo:c99 is no clause of the spec" in {f.message for f in gated(tmp_path)}
    (folder / f"spec.{HEX}.json").write_text("{}\n", encoding="utf-8")  # two specs: none to read
    assert not [f for f in gated(tmp_path) if f.code == "conformance/alternatives"]


@pytest.mark.parametrize("mode", MODES)
def test_a_verdict_re_pointed_at_another_suite_is_refused_by_the_default_suite_alone(
    tmp_path: Path, mode: str
) -> None:
    """its records and tolerance re-pointed with it, so no other rule sees it"""
    folder = tree(tmp_path)
    d, vh = suite(folder, True), suite(folder, False)
    verdict(mode, "consistent", repoint)(folder)
    (p,) = (
        q for q in (folder / store.STORE).glob("verdict.*.json") if doc_of(q)["vectorsHash"] == vh
    )
    path = f"artifacts/{folder.name}/{store.STORE}/{p.name}"
    says = f"the verdict judges the suite {vh}, not the default suite {d} latest.json names"
    assert {(f.code, f.message) for f in gated(tmp_path) if f.path == path} == {
        ("conformance/outcome", says)
    }


def test_every_verdict_is_refused_once_latest_json_names_another_suite(tmp_path: Path) -> None:
    """as when an engine change writes a new default suite under the same spec hash; every one
    judged at the default, as one judged at an assignment judges that assignment's suite"""
    folder = tree(tmp_path)
    d, vh = suite(folder, True), suite(folder, False)
    latest = doc_of(folder / bundle.LATEST)
    latest["vectors"] = f"vectors.{vh}.json"
    (folder / bundle.LATEST).write_text(hash.canonical(latest) + "\n", encoding="utf-8")
    verdicts = sorted(
        p for p in (folder / store.STORE).glob("verdict.*.json") if p != judged_at(folder)
    )
    found = [f for f in gated(tmp_path) if f.message.startswith("the verdict judges")]
    says = f"the verdict judges the suite {d}, not the default suite {vh} latest.json names"
    assert sorted(f.path for f in found) == [
        f"artifacts/{folder.name}/{store.STORE}/{p.name}" for p in verdicts
    ]
    assert {(f.code, f.message) for f in found} == {("conformance/outcome", says)}
    (folder / bundle.LATEST).write_text('{"spec": "a"}\n', encoding="utf-8")
    says = f"the verdict judges the suite {d}, not the default suite None latest.json names"
    assert {f.message for f in gated(tmp_path) if f.message.startswith("the verdict")} == {says}


def test_a_verdict_at_an_assignment_names_that_assignments_suite(tmp_path: Path) -> None:
    """the fixture made by rtp conform --at: its suite, and its records', is the committed suite
    of exactly its assignment and not the default one, so no rule refuses it; pointed at the
    default suite, it is refused by its own code alone"""
    folder = tree(tmp_path)
    p = judged_at(folder)
    d = doc_of(p)
    assert d["at"] != defaults(folder)
    assert d["vectorsHash"] != suite(folder, True)
    assert doc_of(folder / f"vectors.{d['vectorsHash']}.json")["assignment"] == d["at"]
    for key, of in (("inputsHash", "capture"), ("runHash", "run")):
        rec = doc_of(folder / bundle.CAPTURES / f"{of}.{d[key]}.json")
        assert rec["vectorsHash"] == d["vectorsHash"]
    assert gated(tmp_path) == []
    spec = doc_of(next(folder.glob("spec.*.json")))
    suites: dict[str | None, object] = {
        q.name.split(".")[1]: doc_of(q) for q in folder.glob("vectors.*.json")
    }
    assert conformance.at(d, spec, suites, "v") == []
    d["vectorsHash"] = suite(folder, True)
    says = f"the suite {d['vectorsHash']} is no committed suite of the assignment it is judged at"
    assert [(f.code, f.message) for f in conformance.at(d, spec, suites, "v")] == [
        ("conformance/at", says)
    ]


def test_tamper_a_verdicts_assignment_is_refused(tmp_path: Path) -> None:
    """the fixture judged at an assignment, its `at` altered: to the default, to another reading
    whose suite it does not judge, or dropped so it judges a suite other than the default"""
    tampers: list[tuple[Change, str, str]] = [
        (lambda d, f: d.update(at=defaults(f)), "conformance/at", "judged at the default"),
        (
            lambda d, _f: d["at"].update({next(iter(d["at"])): "another"}),
            "conformance/at",
            "is no committed suite of the assignment it is judged at",
        ),
        (lambda d, _f: d.pop("at"), "conformance/outcome", "not the default suite"),
    ]
    for change, code, message in tampers:
        folder = tree(tmp_path)
        p = judged_at(folder)
        doc = doc_of(p)
        p.unlink()
        change(doc, folder)
        name = write(folder, doc)
        found = [f for f in gated(tmp_path) if f.path.endswith(name)]
        assert any(f.code == code and message in f.message for f in found), found
        shutil.rmtree(tmp_path / "artifacts")


def test_a_suite_whose_bounds_do_not_pair_as_rationals_has_no_width() -> None:
    """so an enclosure naming it is refused, whatever width it names"""
    out = {"shape": [2], "lo": ["0", "1"], "hi": ["1/2", "1"]}
    assert conformance.width({"cases": [{"outputs": {"out": out}}, {"outputs": {}}]}) == "1/2"
    assert conformance.width({"cases": []}) == "0"
    for bad in ({**out, "hi": ["1/2"]}, {**out, "hi": ["0.5", "1"]}, {**out, "lo": [None, "1"]}):
        assert conformance.width({"cases": [{"outputs": {"out": bad}}]}) is None


def test_a_record_that_does_not_name_its_content_or_the_verdict_s_inputs_is_evidence(
    tmp_path: Path,
) -> None:
    folder = tree(tmp_path)
    p = folder / bundle.CAPTURES / f"run.{record(folder, 'run')}.json"
    doc = doc_of(p)
    p.write_text(json.dumps(dict(doc, specHash=HEX)) + "\n", encoding="utf-8")
    at = f"captures/{p.name}"
    found = [f for f in gated(tmp_path) if f.code == "conformance/evidence"]
    assert {f.message.split(" ")[1] for f in found} == {"hashes", "names"}
    assert f"{at} names another specHash" in {f.message for f in found}
    p.write_text("not json\n", encoding="utf-8")
    messages = {f.message for f in gated(tmp_path)}
    assert {f"{at} names another {k}" for k in ("specHash", "vectorsHash", "target")} <= messages


def test_a_variant_verdict_is_judged_only_against_one_spec_and_its_defaults(
    tmp_path: Path,
) -> None:
    folder = tree(tmp_path)
    (spec,) = folder.glob("spec.*.json")
    s = doc_of(spec)
    s["variants"][0]["default"] = None  # no default: no assignment is the default one
    spec.write_text(hash.canonical(s) + "\n", encoding="utf-8")
    verdict("black", "variant", at_default)(folder)
    assert "the assignment is the default" not in {f.message for f in gated(tmp_path)}
    (folder / f"spec.{HEX}.json").write_text("{}\n", encoding="utf-8")  # two specs: none to read
    assert not [f for f in gated(tmp_path) if f.code == "conformance/assignment"]


def test_a_numerical_bound_is_refused_with_no_one_spec_to_read(tmp_path: Path) -> None:
    folder = tree(tmp_path)
    verdict("black", "numerical", lambda _d, _f: None)(folder)
    (folder / f"spec.{HEX}.json").write_text("{}\n", encoding="utf-8")
    messages = {f.message for f in gated(tmp_path)}
    assert "a black verdict is numerical: no theorem bounds the IEEE comparison" in messages


GRPO = ROOT / "artifacts" / "grpo"
TARGETS = ROOT / "benchmark" / "targets" / "grpo"


def runs(
    file: str, entry: str, mode: str = "white"
) -> list[tuple[contract.Verdict, dict[str, Any]]]:
    """The committed verdicts of a benchmark target by its entry in a mode, each with the capture
    or the run record it judged, every one of the target's current text."""
    text = (TARGETS / file).read_bytes().decode("utf-8")
    out = []
    for p in sorted((GRPO / store.STORE).glob("verdict.*.json")):
        v = contract.Verdict.model_validate(doc_of(p))
        at = (v.target.repository, v.target.entry, v.mode)
        if at == (f"benchmark/targets/grpo/{file}", entry, mode):
            assert v.target.commit == f"sha256:{hash.sha256(text)}"
            name = f"{conformance.RECORD[v.mode]}.{v.inputsHash}.json"
            out.append((v, doc_of(GRPO / bundle.CAPTURES / name)))
    return out


def test_the_reference_is_consistent_within_the_suite_s_enclosure() -> None:
    """Its graph fits the suite's enclosures over the reals and in every binary64 execution."""
    ((v, _),) = runs("reference.py", "grpo_loss")
    assert (v.mode, v.outcome) == ("white", "consistent")
    assert v.vectorsHash is not None
    w = conformance.width(doc_of(GRPO / f"vectors.{v.vectorsHash}.json"))
    assert w is not None
    assert Fraction(w) > 0  # the suite's widest enclosure, which it doubles
    assert v.tolerance == contract.Tolerance(
        source="enclosure", id=v.vectorsHash, theorem=conformance.WITHIN, width=w
    )


def test_the_black_runs_are_committed_and_judged_by_the_suite_s_enclosure() -> None:
    """The reference consistent in binary64 and unsupported for want of a bound in binary32, the
    first mutant unsupported, never structural, Dr. GRPO a variant."""
    found = {r["format"]: v for v, r in runs("reference.py", "grpo_loss", "black")}
    assert found["binary64"].outcome == "consistent"
    assert found["binary32"].outcome == "unsupported"
    assert found["binary32"].reason == "no proved bound for the IEEE execution at binary32"
    ((v, _),) = runs("mutants.py", "c1", "black")
    assert (v.outcome, v.tolerance) == ("unsupported", None)
    assert v.reason == (
        "the run's value lies outside the suite and the spec's IEEE enclosure at binary64;"
        " without a graph a numerical and a structural difference look alike"
    )
    assert {v.outcome for v, _ in runs("drgrpo.py", "grpo_loss", "black")} == {"variant"}


def test_a_raise_on_a_case_the_suite_does_not_judge_is_no_finding(tmp_path: Path) -> None:
    folder = tree(tmp_path)
    p = pick(folder, "black", "consistent")
    d = doc_of(p)
    run = folder / bundle.CAPTURES / f"run.{d['inputsHash']}.json"
    doc = doc_of(run)
    cases = doc_of(folder / f"vectors.{doc['vectorsHash']}.json")["cases"]
    k = next(k for k, c in enumerate(cases) if not c["outputs"])
    doc["outputs"][k] = {"reason": "PermissionError: write refused"}
    h = hash.sha256(hash.canonical(doc))
    (folder / bundle.CAPTURES / f"run.{h}.json").write_text(
        hash.canonical(doc) + "\n", encoding="utf-8"
    )
    p.unlink()  # its run stays: the white verdict of its target names it
    write(folder, dict(d, inputsHash=h))
    assert gated(tmp_path) == []


MUTATED = {  # the operator and line of the mutated computation
    "c1": ("aten.div.Tensor", 17),
    "c2": ("aten.mean.default", 18),
    "c3": ("aten.div.Tensor", 20),
    "c4": ("aten.sub.Tensor", 21),
    "c5": ("aten.maximum.default", 24),
    "c6": ("aten.clamp.default", 24),
    "c7": ("aten.sub.Tensor", 26),
    "c8": ("aten.add.Tensor", 28),
    "c9": ("aten.mul.Tensor", 28),
    "c10": ("aten.div.Tensor", 32),
    "c11": ("aten.sum.default", 37),
    "c12": ("aten.div.Tensor", 34),
}


@pytest.mark.parametrize("clause", [f"c{k}" for k in range(1, 13)])
def test_each_mutant_is_structural_at_the_clause_and_the_line_it_mutates(clause: str) -> None:
    ((v, c),) = runs("mutants.py", clause)
    assert (v.mode, v.outcome) == ("white", "structural")
    assert v.localization is not None
    assert v.localization.clause == f"rtp:grpo:{clause}"
    text = (TARGETS / "mutants.py").read_text(encoding="utf-8")
    assert f'"""rtp:grpo:{clause}, ' in text
    aten, line = MUTATED[clause]
    assert v.localization.code == f"{aten} at benchmark/targets/grpo/mutants.py:{line}"
    assert all(g["nodes"][v.localization.node]["aten"] == aten for g in c["graphs"])


def test_the_dr_grpo_target_is_a_variant_without_length_or_std_normalization() -> None:
    found = runs("drgrpo.py", "grpo_loss")
    assert {v.outcome for v, _ in found} == {"variant"}
    pinned = [{k.rpartition(":")[2]: o for k, o in (v.assignment or {}).items()} for v, _ in found]
    assert all(a["lengthNorm"] == a["stdNorm"] == "false" and a["kl"] == "none" for a in pinned)
    assert sorted(a["stdSample"] for a in pinned) == ["false", "true"]  # no std to read


def test_log_softmax_is_unsupported_by_name_and_consistent_once_lowered() -> None:
    found = {tuple(c["lowered"]): v for v, c in runs("log_softmax.py", "grpo_loss")}
    assert sorted(found) == [(), ("log_softmax",)]
    assert found[()].outcome == "unsupported"
    assert "aten.log_softmax.int" in (found[()].reason or "")
    assert found["log_softmax",].outcome == "consistent"


def test_every_committed_verdict_names_a_committed_capture() -> None:
    """and every committed capture is named by a verdict, every white verdict its run too"""
    for e in contract.specs((ROOT / "specs.json").read_text(encoding="utf-8")):
        folder = ROOT / "artifacts" / e.id.removeprefix("rtp:")
        held = {p.name for p in (folder / bundle.CAPTURES).glob("*.json")}
        named = set()
        for p in (folder / store.STORE).glob("verdict.*.json"):
            v = contract.Verdict.model_validate(doc_of(p))
            named.add(f"{conformance.RECORD[v.mode]}.{v.inputsHash}.json")
            if v.mode == "white":
                assert v.runHash is not None
                named.add(f"run.{v.runHash}.json")
        assert named == held


def test_each_white_verdict_is_judged_beside_a_run_of_its_own_target() -> None:
    """of its capture's target, format and ports, so the graph gave what the code returns"""
    for p in sorted((GRPO / store.STORE).glob("verdict.*.json")):
        v = contract.Verdict.model_validate(doc_of(p))
        if v.mode == "white":
            cap = doc_of(GRPO / bundle.CAPTURES / f"capture.{v.inputsHash}.json")
            run = doc_of(GRPO / bundle.CAPTURES / f"run.{v.runHash}.json")
            assert {
                k: run[k] for k in ("target", "format", "ports", "specHash", "vectorsHash")
            } == {k: cap[k] for k in ("target", "format", "ports", "specHash", "vectorsHash")}
            assert run["outputs"] is not None
