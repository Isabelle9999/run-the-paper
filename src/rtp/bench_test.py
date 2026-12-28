import ast
import hashlib
import json
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from pydantic import ValidationError

from rtp import bench, check, contract, hash
from rtp.contract_test import verdict

ROOT = Path(__file__).resolve().parents[2]
DATASET = "UKPLab/scicoqa"
NOTICES = "THIRD_PARTY_NOTICES.md"
WHERE = {"node": 1, "clause": "rtp:grpo:c1", "code": "c"}
ALTS = ["rtp:grpo:c2"]
WHERE_ALTS = {**WHERE, "alternatives": ALTS}
AT = {"rtp:grpo:v:lengthNorm": "false", "rtp:grpo:v:clip": "1/5"}
P = {"source": "proved_bound", "id": "p"}  # the tolerance of `found`
PS = hash.canonical(P)
EARLIER = "1.4.0"  # a minor whose cases pin no node and no tolerance


def case(**over: object) -> dict[str, object]:
    """a white consistent case of `pkg/t.py::f` with these fields changed; an unsupported one
    expects the reason `r` unless it is given, and one of the current minor the tolerance `P` of
    each verdict it expects unless they are given"""
    unsupported = over.get("outcome") == "unsupported"
    why = {"reason": "r"} if unsupported else {}
    a = over.get("assignments")
    n = 0 if unsupported else len(a) if isinstance(a, list) and a else 1
    now = over.get("schemaVersion", contract.SCHEMA_VERSION) == contract.SCHEMA_VERSION
    return {
        "schemaVersion": contract.SCHEMA_VERSION,
        "spec": "rtp:grpo",
        "target": "pkg/t.py::f",
        "commit": "c",
        "mode": "white",
        "format": "binary64",
        "ports": {},
        "lower": [],
        "outcome": "consistent",
        "clause": None,
        "assignments": [],
        "source": "reference",
        **why,
        **({"tolerances": [P] * n} if now else {}),
        **over,
    }


def put(root: Path, version: str = contract.SCHEMA_VERSION, **cases: dict[str, object]) -> None:
    """case files of these changes to `case` at this schema version, each canonical, and the
    manifest pinning them; the commit is that of `pkg/t.py` where the project holds the file"""
    folder = root / bench.CASES
    folder.mkdir(parents=True, exist_ok=True)
    t = root / "pkg" / "t.py"
    at = {"commit": "sha256:" + hashlib.sha256(t.read_bytes()).hexdigest()} if t.is_file() else {}
    for name, over in cases.items():
        doc = case(**{"schemaVersion": version, **at, **over})
        text = bench.text(contract.BenchCase.model_validate(doc))
        (folder / f"{name}.json").write_text(text, encoding="utf-8", newline="\n")
    (root / bench.MANIFEST).write_text(bench.manifest(root), encoding="utf-8", newline="\n")


def refused(why: str, **over: object) -> None:
    with pytest.raises(ValidationError, match=why):
        contract.BenchCase.model_validate(case(**over))


def test_a_case_names_its_clause_exactly_when_it_is_white_structural() -> None:
    contract.BenchCase.model_validate(case(outcome="structural", clause="rtp:grpo:c1", node=1))
    refused("a black case is never structural", outcome="structural", mode="black")
    why = "names a clause exactly when it is white and structural"
    refused(why, outcome="structural")
    refused(why, clause="rtp:grpo:c1")
    refused(why, outcome="structural", mode="black", clause="rtp:grpo:c1")


def test_a_case_judged_at_an_assignment_names_it_of_its_spec_and_is_no_variant() -> None:
    c = contract.BenchCase.model_validate(case(at=AT))
    assert "at " + "clip=1/5,lengthNorm=false" in bench.expected(c)[0]
    why = "a case judged at an assignment names it, and is no variant"
    refused(why, at={})
    refused(why, at=AT, outcome="variant", assignments=[AT], tolerances=[P, P][:1])
    refused("is not of rtp:grpo", at={"rtp:dpo:v:beta": "1/2"})


def test_a_case_of_the_current_minor_names_its_node_with_its_clause() -> None:
    why = "a case names a node exactly when it names a clause"
    refused(why, outcome="structural", clause="rtp:grpo:c1")
    refused(why, node=1)
    refused(why, schemaVersion=EARLIER, node=1)
    c = contract.BenchCase.model_validate(
        case(schemaVersion=EARLIER, outcome="structural", clause="rtp:grpo:c1")
    )
    assert c.node is None
    assert "node" not in bench.text(c)
    alone = "a case names alternatives, at least one, only beside its node"
    refused(alone, alternatives=ALTS)
    refused(alone, outcome="structural", clause="rtp:grpo:c1", node=1, alternatives=[])
    old = {"schemaVersion": EARLIER, "outcome": "structural", "clause": "rtp:grpo:c1"}
    refused(alone, **old, alternatives=ALTS)
    s = contract.BenchCase.model_validate(case(outcome="structural", clause="rtp:grpo:c1", node=1))
    assert "alternatives" not in bench.text(s)


def test_a_case_of_the_current_minor_names_the_tolerance_of_each_verdict() -> None:
    why = "a case names one tolerance per verdict it expects, none if unsupported"
    two = [AT, {**AT, "rtp:grpo:v:clip": "none"}]
    refused(why, tolerances=None)
    refused(why, tolerances=[])
    refused(why, tolerances=[P, P])
    refused(why, outcome="variant", assignments=two, tolerances=[P])
    refused(why, outcome="unsupported", tolerances=[P])
    refused(why, schemaVersion=EARLIER, tolerances=[])
    enclosure = {"source": "enclosure", "id": "s", "theorem": "T"}
    refused("an enclosure names its theorem and its width together", tolerances=[enclosure])
    refused("a proved bound is the theorem its id names", tolerances=[{**P, "width": "1"}])
    c = contract.BenchCase.model_validate(case(schemaVersion=EARLIER))
    assert c.tolerances is None
    assert "tolerances" not in bench.text(c)
    none = contract.BenchCase.model_validate(case(outcome="unsupported"))
    assert '"tolerances":[]' in bench.text(none)


def test_a_case_names_its_reason_exactly_when_it_is_unsupported() -> None:
    c = contract.BenchCase.model_validate(case(outcome="unsupported", reason="no bound"))
    assert c.reason == "no bound"
    assert '"reason":"no bound"' in bench.text(c)
    assert "reason" not in bench.text(contract.BenchCase.model_validate(case()))
    why = "an unsupported case names the reason it expects, and only it"
    refused(why, outcome="unsupported", reason=None)
    refused(why, reason="no bound")
    refused(why, outcome="structural", clause="rtp:grpo:c1", reason="no bound")
    old = contract.BenchCase.model_validate(
        case(schemaVersion="1.2.0", outcome="unsupported", reason=None)
    )
    assert old.reason is None  # from 1.5.0 on, an unsupported case names it
    refused(why, schemaVersion="1.2.0", reason="no bound")


def test_a_case_names_distinct_assignments_exactly_when_it_is_a_variant() -> None:
    other = {**AT, "rtp:grpo:v:clip": "none"}
    contract.BenchCase.model_validate(case(outcome="variant", assignments=[AT, other]))
    refused("only a variant case names assignments", assignments=[AT])
    refused("names every assignment it expects", outcome="variant")
    refused("names every assignment it expects", outcome="variant", assignments=[AT, {}])
    refused("an assignment repeats", outcome="variant", assignments=[AT, dict(AT)])


def test_a_case_s_clause_and_variants_are_of_its_spec() -> None:
    why = "a clause or a variant is not of rtp:grpo"
    refused(why, outcome="structural", clause="rtp:dpo:c1", node=1)
    refused(why, outcome="variant", assignments=[{"rtp:dpo:v:beta": "1"}])
    wrong = {"spec": "rtp:grp", "outcome": "structural", "clause": "rtp:grpo:c1", "node": 1}
    refused("not of rtp:grp ", **wrong)
    refused(why, outcome="structural", clause="rtp:grpo:c1", node=1, alternatives=["rtp:dpo:c1"])
    refused("should match pattern", source="scicoqa:1234")
    contract.BenchCase.model_validate(case(source="scicoqa:0123abcd"))


def test_a_black_case_lowers_nothing() -> None:
    contract.BenchCase.model_validate(case(mode="black"))
    contract.BenchCase.model_validate(case(lower=["log_softmax"]))
    refused("a black case runs the code, so it lowers nothing", mode="black", lower=["log_softmax"])


def test_a_black_case_is_never_structural(tmp_path: Path) -> None:
    for outcome, over in [
        ("consistent", {}),
        ("numerical", {}),
        ("unsupported", {}),
        ("variant", {"assignments": [AT]}),
    ]:
        contract.BenchCase.model_validate(case(mode="black", outcome=outcome, **over))
    why = "a black case is never structural: no verdict over a run can be"
    refused(why, mode="black", outcome="structural")
    put(tmp_path, a={})
    doc = case(mode="black", outcome="structural")
    (tmp_path / bench.CASES / "a.json").write_text(hash.canonical(doc) + "\n", encoding="utf-8")
    (line, _) = bench.frozen(tmp_path)[1]
    assert line.startswith("case: a.json is no case: ")
    assert why in line


def test_frozen_reads_every_case_the_manifest_names(tmp_path: Path) -> None:
    put(tmp_path, b={"outcome": "unsupported"}, a={})
    cases, problems = bench.frozen(tmp_path)
    assert problems == []
    assert list(cases) == ["a.json", "b.json"]
    assert cases["b.json"] == contract.BenchCase.model_validate(case(outcome="unsupported"))


def lacking(root: Path) -> None:
    text = bench.text(contract.BenchCase.model_validate(case()))
    (root / bench.CASES / "c.json").write_text(text, encoding="utf-8", newline="\n")


def stray(root: Path) -> None:
    (root / bench.CASES / "a.json").unlink()


def edited(root: Path) -> None:
    c = contract.BenchCase.model_validate(case(outcome="unsupported"))
    (root / bench.CASES / "a.json").write_text(bench.text(c), encoding="utf-8", newline="\n")


def unpinned(root: Path) -> None:
    (root / bench.MANIFEST).unlink()


def unread(root: Path) -> None:
    (root / bench.MANIFEST).write_text('{"a.json":"x"}\n', encoding="utf-8")


A = bench.digest(bench.text(contract.BenchCase.model_validate(case())))
B = bench.digest(bench.text(contract.BenchCase.model_validate(case(outcome="unsupported"))))


@pytest.mark.parametrize(
    ("change", "lines"),
    [
        (lacking, ["manifest: benchmark/manifest.json names no case c.json"]),
        (stray, ["manifest: a.json names no case file under benchmark/cases"]),
        (edited, [f"manifest: a.json is {B}, the manifest pins {A}"]),
        (unpinned, ["manifest: benchmark/manifest.json is missing"]),
        (
            unread,
            ["manifest: benchmark/manifest.json is no object of case file names to digests"],
        ),
    ],
    ids=[
        "a case the manifest lacks",
        "a manifest entry with no case",
        "an edited case",
        "no manifest",
        "a manifest that is no object of digests",
    ],
)
def test_frozen_names_every_manifest_mismatch(
    tmp_path: Path, change: Callable[[Path], None], lines: list[str]
) -> None:
    put(tmp_path, a={}, b={})
    change(tmp_path)
    assert bench.frozen(tmp_path)[1] == lines


def test_frozen_names_a_manifest_it_cannot_read(tmp_path: Path) -> None:
    put(tmp_path, a={})
    m = tmp_path / bench.MANIFEST
    for text, why in [
        ("not json", "is no JSON with a canonical form"),
        ('{"a.json":"x","a.json":"y"}', "is no JSON with a canonical form: an object repeats"),
        ('{"\\ud800":"x"}', "is no JSON with a canonical form: a string holds a surrogate"),
        ('{"a.json":0.5}', "is no JSON with a canonical form: floats have no canonical form"),
        ("[]", "is no object of case file names to digests"),
        (json.dumps({"a.json": A}, indent=1) + "\n", "is not the canonical text"),
    ]:
        m.write_text(text, encoding="utf-8")
        (line,) = bench.frozen(tmp_path)[1]
        assert line.startswith(f"manifest: benchmark/manifest.json {why}")


def test_frozen_refuses_a_case_that_is_not_canonical_or_not_a_case(tmp_path: Path) -> None:
    put(tmp_path, a={}, b={}, c={}, d={})
    folder = tmp_path / bench.CASES
    (folder / "a.json").write_text(json.dumps(case(), indent=1) + "\n", encoding="utf-8")
    (folder / "b.json").write_text(json.dumps(case(outcome="nope")) + "\n", encoding="utf-8")
    (folder / "c.json").write_bytes(b"\xff\n")
    (folder / "d.json").write_text(json.dumps(case(target="\ud800")) + "\n", encoding="utf-8")
    cases, problems = bench.frozen(tmp_path)
    assert cases == {}
    said = [p for p in problems if p.startswith("case: ")]
    assert said[0] == "case: a.json is not its case's canonical text and one newline"
    assert [p.split(" is no case: ")[0] for p in said[1:]] == [
        "case: b.json",
        "case: c.json",
        "case: d.json",
    ]
    assert "\n" not in "".join(said)  # one line each
    assert len(problems) == 8  # every file differs from what the manifest pins, too


def test_manifest_is_the_digest_of_every_case_file(tmp_path: Path) -> None:
    put(tmp_path, b={"outcome": "unsupported"}, a={})
    text = bench.manifest(tmp_path)
    assert text == hash.canonical({"a.json": A, "b.json": B}) + "\n"
    for name, d in json.loads(text).items():
        written = (tmp_path / bench.CASES / name).read_text(encoding="utf-8")
        assert d == hash.sha256(written.removesuffix("\n"))  # the digest rtp_conform takes
    (tmp_path / bench.CASES / "a.json").write_text("{}\n", encoding="utf-8")
    with pytest.raises(ValueError, match=r"^a\.json is no case: "):
        bench.manifest(tmp_path)


def found(*over: dict[str, object]) -> list[contract.Verdict]:
    """verdicts of `t.py::f` at commit `c`, white, with these fields changed"""
    target = {
        "repository": "t.py",
        "commit": "c",
        "entry": "f",
        "framework": "torch",
        "version": "2",
    }
    proved = {"source": "proved_bound", "id": "p"}
    return [
        contract.Verdict.model_validate(
            verdict(**{"target": target, "captureHash": "0" * 64, "tolerance": proved, **o})
        )
        for o in over
    ]


VARIANT = case(outcome="variant", assignments=[AT, {**AT, "rtp:grpo:v:clip": "none"}])


def test_a_case_matches_its_expected_verdicts_in_any_order() -> None:
    c = contract.BenchCase.model_validate(VARIANT)
    other = {"rtp:grpo:v:clip": "none", "rtp:grpo:v:lengthNorm": "false"}
    vs = found(
        {"outcome": "variant", "assignment": other}, {"outcome": "variant", "assignment": AT}
    )
    assert bench.expected(c) == [
        f"variant clip=1/5,lengthNorm=false {PS}",
        f"variant clip=none,lengthNorm=false {PS}",
    ]
    assert bench.matches(c, vs)
    assert bench.matches(c, vs[::-1])
    s = contract.BenchCase.model_validate(case(outcome="structural", clause="rtp:grpo:c1", node=1))
    assert bench.expected(s) == [f"structural rtp:grpo:c1 node 1 {PS}"]
    assert bench.matches(s, found({"outcome": "structural", "localization": WHERE}))
    a = s.model_copy(update={"alternatives": ALTS})
    assert bench.expected(a) == [f"structural rtp:grpo:c1 or rtp:grpo:c2 node 1 {PS}"]
    assert bench.matches(a, found({"outcome": "structural", "localization": WHERE_ALTS}))
    assert bench.expected(contract.BenchCase.model_validate(case())) == [f"consistent {PS}"]
    old = contract.BenchCase.model_validate(case(schemaVersion=EARLIER))
    assert bench.expected(old) == ["consistent"]  # it pins no tolerance
    assert bench.matches(old, found({"tolerance": {**P, "id": "q"}}))


@pytest.mark.parametrize(
    ("over", "verdicts", "said"),
    [
        ({}, found({"outcome": "numerical"}), [f"numerical {PS}"]),
        (
            {"outcome": "structural", "clause": "rtp:grpo:c2", "node": 1},
            found({"outcome": "structural", "localization": WHERE}),
            [f"structural rtp:grpo:c1 node 1 {PS}"],
        ),
        (
            {"outcome": "structural", "clause": "rtp:grpo:c1", "node": 2},
            found({"outcome": "structural", "localization": WHERE}),
            [f"structural rtp:grpo:c1 node 1 {PS}"],
        ),
        (
            VARIANT,
            found(
                {"outcome": "variant", "assignment": AT},
                {"outcome": "variant", "assignment": {**AT, "rtp:grpo:v:clip": "1/10"}},
            ),
            [f"variant clip=1/5,lengthNorm=false {PS}", f"variant clip=1/10,lengthNorm=false {PS}"],
        ),
        (
            VARIANT,
            found({"outcome": "variant", "assignment": AT}),
            [f"variant clip=1/5,lengthNorm=false {PS}"],
        ),
        (
            {},
            found({"tolerance": {**P, "id": "q"}}),
            ['consistent {"id":"q","source":"proved_bound"}'],
        ),
        (
            {"outcome": "structural", "clause": "rtp:grpo:c1", "node": 1, "alternatives": ALTS},
            found({"outcome": "structural", "localization": WHERE}),
            [f"structural rtp:grpo:c1 node 1 {PS}"],
        ),
        (
            {"outcome": "structural", "clause": "rtp:grpo:c1", "node": 1},
            found({"outcome": "structural", "localization": WHERE_ALTS}),
            [f"structural rtp:grpo:c1 or rtp:grpo:c2 node 1 {PS}"],
        ),
        ({"commit": "d"}, found({}), [f"consistent {PS} target c"]),
        (
            {"mode": "black"},
            found({}),
            [f"consistent {PS} mode white"],
        ),
        ({}, "lake build M failed\nbuilt", ["failed: lake build M failed"]),
    ],
    ids=[
        "outcome",
        "clause",
        "node",
        "assignment",
        "a missing verdict",
        "tolerance",
        "alternatives stripped",
        "an alternative added",
        "target commit",
        "mode",
        "a failed run",
    ],
)
def test_a_case_names_what_differs(
    over: dict[str, object], verdicts: list[contract.Verdict] | str, said: list[str]
) -> None:
    c = contract.BenchCase.model_validate({**case(), **over})
    assert bench.observed(c, verdicts) == said
    assert not bench.matches(c, verdicts)


def test_an_unsupported_case_matches_only_its_reason() -> None:
    c = contract.BenchCase.model_validate(case(outcome="unsupported", reason="no bound"))
    assert bench.expected(c) == ["unsupported: no bound"]
    no = {"outcome": "unsupported", "tolerance": None}
    assert bench.matches(c, found({**no, "reason": "no bound"}))
    other = found({**no, "reason": "the capture refused an operator"})
    assert bench.observed(c, other) == ["unsupported: the capture refused an operator"]
    assert not bench.matches(c, other)
    assert not bench.matches(c, found({**no, "reason": "no bound at binary32"}))
    assert bench.observed(contract.BenchCase.model_validate(case()), other) == ["unsupported"]
    held = [
        contract.Verdict.model_validate_json(p.read_text(encoding="utf-8"))
        for p in sorted(ROOT.glob("artifacts/*/verdicts/verdict.*.json"))
    ]
    cases, _ = bench.frozen(ROOT)
    unsupported = {n: c for n, c in cases.items() if c.outcome == "unsupported"}
    assert sorted(unsupported) == [
        "cross-entropy-torch-lowered.json",
        "cross-entropy-torch.json",
        "dpo-upstream.json",
        "grpo-c1-black.json",
        "grpo-log-softmax.json",
        "grpo-off-by-one-black.json",
        "grpo-off-by-one.json",
        "grpo-reference-black-binary32.json",
        "kl-estimators-upstream-k2.json",
        "ppo-clip-upstream.json",
    ]
    for n, c in unsupported.items():
        mine = [v for v in held if f"{v.target.repository}::{v.target.entry}" == c.target]
        assert any(bench.matches(c, [v]) for v in mine), n  # the committed verdict's reason
        wrong = c.model_copy(update={"reason": "the capture refused an operator it does not know"})
        assert not any(bench.matches(wrong, [v]) for v in mine), n


def test_an_empty_failure_still_says_it_failed() -> None:
    assert bench.observed(contract.BenchCase.model_validate(case()), "") == ["failed: "]


def test_the_committed_cases_match_the_manifest() -> None:
    cases, problems = bench.frozen(ROOT)
    assert problems == []
    assert len(cases) == 85
    text = (ROOT / bench.MANIFEST).read_text(encoding="utf-8")
    assert text == bench.manifest(ROOT)  # what rtp bench --freeze writes


Key = tuple[str, str, str, str, tuple[str, ...]]
At = tuple[str, str]  # a spec's folder and a verdict's file name


def key(c: contract.BenchCase) -> Key:
    """the record a case is judged on: target, commit, mode, format, lowering"""
    return c.target, c.commit, c.mode, c.format, tuple(c.lower)


def keyed() -> dict[At, Key]:
    """the record each committed verdict of every spec is made on, by the spec's folder and the
    verdict's file name, as `key` names it"""
    out: dict[At, Key] = {}
    for p in sorted(ROOT.glob("artifacts/*/verdicts/verdict.*.json")):
        store = p.parent.parent
        v = contract.Verdict.model_validate_json(p.read_text(encoding="utf-8"))
        kind = "capture" if v.mode == "white" else "run"
        rec = json.loads((store / "captures" / f"{kind}.{v.inputsHash}.json").read_bytes())
        lowered = rec["lowered"] if v.mode == "white" else []  # a run lowers nothing
        at = f"{v.target.repository}::{v.target.entry}"
        out[store.name, p.name] = (at, v.target.commit, v.mode, rec["format"], tuple(lowered))
    return out


def test_a_case_covers_only_the_records_of_its_mode_and_format() -> None:
    ref = "benchmark/targets/grpo/reference.py::grpo_loss"
    held = sorted(k for k in keyed().values() if k[0] == ref)
    assert [k[2:4] for k in held] == [
        ("black", "binary32"),
        ("black", "binary64"),
        ("white", "binary64"),
    ]
    assert len({k[:2] + k[4:] for k in held}) == 1  # one target, commit and lowering
    cases, _ = bench.frozen(ROOT)
    white = [key(c) for c in cases.values() if c.target == ref and c.mode == "white"]
    assert white == [held[2]]
    assert [k for k in held if k not in white] == held[:2]


def test_every_target_has_a_committed_case() -> None:
    cases, _ = bench.frozen(ROOT)
    pinned = {key(c) for c in cases.values()}
    for name, k in keyed().items():
        assert k in pinned, name
    files = {c.target.partition("::")[0] for c in cases.values()}
    assert files == {
        p.relative_to(ROOT).as_posix() for p in (ROOT / "benchmark/targets").glob("*/*.py")
    }
    for c in cases.values():
        held = (ROOT / c.target.partition("::")[0]).read_bytes()
        assert c.commit == "sha256:" + hashlib.sha256(held).hexdigest()


# clauses that fix one option of the variant they name: every other reading of such a clause is
# another option of that variant, so its mutant is judged white `variant`, never structural
FIXES = {"rtp:kl-estimators:c6"}


def test_each_mutant_has_a_case_structural_at_its_clause() -> None:
    """a mutant per clause the paper settles, each judged structural at the clause it breaks, or,
    for a clause of `FIXES`, a variant at readings each moving all its variants off the default"""
    cases, _ = bench.frozen(ROOT)
    mutants = sorted((ROOT / "benchmark/targets").glob("*/mutants.py"))
    assert mutants
    seen: set[str] = set()
    for m in mutants:
        name = m.parent.name
        tree = ast.parse(m.read_text(encoding="utf-8"))
        defined = {d.name for d in tree.body if isinstance(d, ast.FunctionDef)}
        latest = json.loads((ROOT / "artifacts" / name / "latest.json").read_bytes())
        spec = contract.Spec.model_validate_json(
            (ROOT / "artifacts" / name / latest["spec"]).read_bytes()
        )
        assert spec.id == f"rtp:{name}"
        judged = [c.id for c in spec.clauses if c.evidence != "unresolved"]
        assert judged
        for cid in judged:
            k = cid.rpartition(":")[2]
            assert k in defined, cid
            assert f"{name}-{k}.json" in cases, cid
            c = cases[f"{name}-{k}.json"]
            assert c.target == f"benchmark/targets/{name}/mutants.py::{k}"
            got = (c.spec, c.mode, c.outcome, c.clause)
            if cid not in FIXES:
                assert got == (spec.id, "white", "structural", cid)
                continue
            assert got == (spec.id, "white", "variant", None)
            clause = next(x for x in spec.clauses if x.id == cid)
            default = {v.id: v.default for v in spec.variants}
            assert clause.variants
            assert c.assignments
            for a in c.assignments:
                assert all(a[v] != default[v] for v in clause.variants), (cid, a)
        seen |= set(judged)
    assert seen >= FIXES  # each a clause some mutant is judged at


def test_every_spec_has_its_reference_and_mutants() -> None:
    cases, _ = bench.frozen(ROOT)
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    assert entries
    for e in entries:
        folder = ROOT / "benchmark/targets" / e.id.removeprefix("rtp:")
        assert (folder / "reference.py").is_file(), e.id
        assert (folder / "mutants.py").is_file(), e.id
        assert any(c.spec == e.id for c in cases.values()), e.id


def stored(c: contract.BenchCase) -> list[contract.Verdict]:
    """the committed verdicts of the record a case is judged on"""
    return [
        contract.Verdict.model_validate_json(
            (ROOT / "artifacts" / folder / "verdicts" / n).read_text(encoding="utf-8")
        )
        for (folder, n), k in keyed().items()
        if k == key(c)
    ]


HIDDEN = {  # a case whose fault lies in a clause the code computes with no node of its own
    "cross-entropy-log-softmax-halved.json": "rtp:cross-entropy:c1",
    "dpo-softplus-steep.json": "rtp:dpo:c2",
    "grpo-beta-factored.json": "rtp:grpo:c9",
    "ppo-clip-c8-default.json": "rtp:ppo-clip:c8",
}


def test_a_hidden_fault_is_among_the_clause_and_its_alternatives() -> None:
    """the clause is where the separation is first explained, here a consumer of the clause that
    holds the fault, which the verdict names among its alternatives"""
    cases, _ = bench.frozen(ROOT)
    for name, fault in HIDDEN.items():
        c = cases[name]
        (v,) = [v for v in stored(c) if v.at == c.at]
        assert bench.matches(c, [v]), name
        assert v.localization is not None
        named = [v.localization.clause, *(v.localization.alternatives or [])]
        assert fault in named, name
        assert named[0] != fault, name  # the clause alone would blame the consumer


def alternated(vs: list[contract.Verdict], alts: list[str] | None) -> list[contract.Verdict]:
    """the verdicts with these alternatives in each localization"""
    return [
        v.model_copy(
            update={"localization": v.localization.model_copy(update={"alternatives": alts})}
        )
        if v.localization
        else v
        for v in vs
    ]


def test_a_committed_case_pins_the_alternatives_of_its_verdict() -> None:
    """each case whose verdict names alternatives pins them, and matches no verdict with them
    stripped or another clause's; a case that pins none matches no verdict that gains one"""
    cases, _ = bench.frozen(ROOT)
    pinned = {n for n, c in cases.items() if c.alternatives}
    assert pinned == {
        *HIDDEN,
        "cross-entropy-log-softmax-unsigned.json",
        "dpo-scaled-apart-one-minus.json",
        "ppo-clip-c4.json",
        "ppo-clip-c7.json",
    }
    for name, c in cases.items():
        vs = [v for v in stored(c) if v.at == c.at]
        held = [a for v in vs if v.localization for a in v.localization.alternatives or []]
        assert held == (c.alternatives or []), name
        if name in pinned:
            assert bench.matches(c, vs), name
            assert not bench.matches(c, alternated(vs, None)), name
            assert c.clause is not None
            assert not bench.matches(c, alternated(vs, [c.clause.rpartition(":")[0] + ":c99"]))
    c6 = cases["ppo-clip-c6.json"]
    vs = [v for v in stored(c6) if v.at == c6.at]
    assert bench.matches(c6, vs)
    assert not bench.matches(c6, alternated(vs, ["rtp:ppo-clip:c8"]))


def test_a_committed_case_pins_the_node_and_the_tolerance_of_each_verdict() -> None:
    """kl_old and kl_zero separate in one clause at different nodes; a variant's tolerances pair
    with its assignments in order"""
    cases, _ = bench.frozen(ROOT)
    assert {c.schemaVersion for c in cases.values()} == {contract.SCHEMA_VERSION}
    old, zero, dr = (cases[f"grpo-{n}.json"] for n in ("kl-old", "kl-zero", "drgrpo"))
    assert old.clause == zero.clause
    assert old.node != zero.node
    for c in (old, zero, dr):
        assert bench.matches(c, stored(c))
    for node in (55, zero.node):
        assert not bench.matches(old.model_copy(update={"node": node}), stored(old))
    other = contract.Tolerance(source="proved_bound", id="RunThePaper.Conform.within_sound")
    assert not bench.matches(old.model_copy(update={"tolerances": [other]}), stored(old))
    assert dr.tolerances is not None
    assert len({t.id for t in dr.tolerances}) == 2
    assert not bench.matches(dr.model_copy(update={"tolerances": dr.tolerances[::-1]}), stored(dr))
    earlier = {"schemaVersion": EARLIER, "node": None, "tolerances": None}
    assert bench.matches(old.model_copy(update=earlier), stored(old))


ID, ID2 = "0a1b2c3d", "4e5f6a7b"
SHA = "0123456789abcdef" * 2 + "01234567"
CODE = "https://example.org/code"
PAPER = "https://arxiv.org/abs/2402.03300"
SPECS = [
    {
        "id": f"rtp:{f}",
        "family": f,
        "title": f,
        "module": "RunThePaper.Spec.X",
        "declaration": "X.f",
        "papers": [{"title": f, "url": url, "version": "v1"}],
        "tags": [],
    }
    for f, url in [("grpo", PAPER), ("dpo", "https://example.org/q.pdf")]
]
CURATED = {
    "spec": "rtp:grpo",
    "entry": "pkg.loss:grpo",
    "mode": "white",
    "format": "binary64",
    "ports": {},
    "lower": [],
    "outcome": "structural",
    "clause": "rtp:grpo:c2",
    "node": 1,
    "assignments": [],
    "tolerances": [P],
}
OFF = ": not a change of the method's computation"
NO_PAPER = "its paper is no paper of a spec in specs.json"
OMITTED = "Paper Omission: the paper does not state what the code computes, so no clause can"
UNPINNED = "its code is not pinned at a full commit"
NO_ENTRY = "no curated entry point and expectation"
NOT_CITED = "a curated spec that does not cite its paper"


def row(**over: object) -> dict[str, object]:
    """a row of a loss differing from a GRPO paper in code pinned at a full commit"""
    return {
        "discrepancy_id": ID,
        "paper_url": PAPER,
        "paper_url_versioned": "https://arxiv.org/pdf/2402.03300v3.pdf",
        "code_url": CODE,
        "code_url_versioned": f"{CODE}/tree/{SHA}",
        "discrepancy_type": "Difference",
        "discrepancy_category": "Loss",
        "is_valid_discrepancy_gpt": "model-written, never read",
        **over,
    }


def parsed(**over: object) -> bench.Row:
    r = bench.row(json.dumps(row(**over)))
    assert r is not None
    return r


ENTRIES = [contract.SpecEntry.model_validate(e) for e in SPECS]


def dataset(root: Path, rows: list[dict[str, object]]) -> Path:
    data = root / "data.jsonl"
    data.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8", newline="\n")
    return data


def project(root: Path, rows: list[dict[str, object]], curated: object = None) -> Path:
    """a project of `SPECS` with no case, this curation and these rows as `data.jsonl`"""
    root.mkdir(parents=True, exist_ok=True)
    (root / "specs.json").write_text(json.dumps(SPECS), encoding="utf-8")
    (root / bench.CURATED).parent.mkdir(parents=True, exist_ok=True)
    cur = {ID: CURATED} if curated is None else curated
    (root / bench.CURATED).write_text(json.dumps(cur), encoding="utf-8")
    put(root)
    return dataset(root, rows)


def test_a_row_of_no_spec_s_paper_is_excluded_for_its_family() -> None:
    r = parsed(paper_url="https://doi.org/10.1/x", paper_url_versioned="https://example.org/x")
    assert bench.reasons(r, ENTRIES, {}) == [NO_PAPER, NO_ENTRY]
    assert bench.reasons(r, ENTRIES, {ID: CURATED}) == [NO_PAPER, NOT_CITED]
    assert bench.reasons(parsed(), [], {}) == [NO_PAPER, NO_ENTRY]
    q = parsed(paper_url="http://example.org/q.pdf", paper_url_versioned=None)
    assert bench.reasons(q, ENTRIES, {ID: {**CURATED, "spec": "rtp:dpo"}}) == []
    gone = {"paper_url": None, "paper_url_versioned": None, "code_url": None}
    every = parsed(**gone, discrepancy_type="Paper Omission", discrepancy_category="Data")
    assert bench.reasons(every, ENTRIES, {ID: CURATED}) == [
        NO_PAPER,
        OMITTED,
        f"Data{OFF}",
        UNPINNED,
        NOT_CITED,
    ]
    every = parsed(**gone, discrepancy_type=None, discrepancy_category=None)
    assert bench.reasons(every, ENTRIES, {}) == [
        NO_PAPER,
        "no discrepancy type",
        "no category",
        UNPINNED,
        NO_ENTRY,
    ]


def test_an_arxiv_paper_matches_at_any_version_and_form() -> None:
    for url in [
        PAPER,
        "https://arxiv.org/abs/2402.03300v1",
        "http://arxiv.org/pdf/2402.03300",
        "https://arxiv.org/pdf/2402.03300v3.pdf",
    ]:
        assert bench.paper(url) == "arxiv:2402.03300"
        r = parsed(paper_url=url, paper_url_versioned=None)
        assert bench.reasons(r, ENTRIES, {ID: CURATED}) == []
    assert bench.paper("https://arxiv.org/abs/2402.0330") == "arxiv:2402.0330"
    assert bench.paper("https://arxiv.org/abs/hep-th/9901001v2") == "arxiv:hep-th/9901001"
    assert bench.paper("https://doi.org/10.1/x") == "doi.org/10.1/x"
    assert bench.paper(None) is None
    r = parsed(paper_url="https://arxiv.org/abs/2402.03301", paper_url_versioned=None)
    assert bench.reasons(r, ENTRIES, {})[0] == NO_PAPER


@pytest.mark.parametrize(
    ("overs", "curated", "said"),
    [
        ([{"discrepancy_type": "Paper Omission"}], {ID: CURATED}, [OMITTED]),
        ([{"discrepancy_category": "Data"}], {ID: CURATED}, [f"Data{OFF}"]),
        ([{"discrepancy_category": "Evaluation"}], {ID: CURATED}, [f"Evaluation{OFF}"]),
        ([{"discrepancy_category": "Training"}], {ID: CURATED}, [f"Training{OFF}"]),
        (
            [{"discrepancy_type": None, "discrepancy_category": None}],
            {ID: CURATED},
            ["no discrepancy type", "no category"],
        ),
        (
            [
                {"code_url_versioned": f"{CODE}/tree/main"},
                {"code_url_versioned": f"{CODE}/tree/{SHA[:7]}"},
                {"code_url_versioned": f"{CODE}/tree/{SHA}0"},
                {"code_url_versioned": f"https://example.org/fork/tree/{SHA}"},
                {"code_url_versioned": None},
                {"code_url": None},
            ],
            {ID: CURATED},
            [UNPINNED],
        ),
        ([{}], {ID2: CURATED}, [NO_ENTRY]),
    ],
    ids=[
        "a paper omission",
        "a data discrepancy",
        "an evaluation discrepancy",
        "a training discrepancy",
        "no type or category",
        "code not pinned",
        "no curated entry",
    ],
)
def test_a_row_is_excluded_for_every_reason_that_applies(
    overs: list[dict[str, object]], curated: dict[str, Any], said: list[str]
) -> None:
    assert bench.reasons(parsed(), ENTRIES, {ID: CURATED}) == []
    for o in overs:
        assert bench.reasons(parsed(**o), ENTRIES, curated) == said


def test_a_row_is_admitted_only_by_a_type_and_a_category_the_allow_lists_name() -> None:
    for kind in bench.KINDS:
        for cat in bench.COMPUTED:
            r = parsed(discrepancy_type=kind, discrepancy_category=cat)
            assert bench.reasons(r, ENTRIES, {ID: CURATED}) == []


def test_a_row_of_an_unknown_type_is_excluded_with_its_reason() -> None:
    r = parsed(discrepancy_type="Code Drift")
    said = ["type Code Drift is not one a spec can judge"]
    assert bench.reasons(r, ENTRIES, {ID: CURATED}) == said


def test_a_row_of_an_unknown_category_is_excluded_with_its_reason() -> None:
    r = parsed(discrepancy_category="Inference")
    said = ["category Inference is not the method's computation"]
    assert bench.reasons(r, ENTRIES, {ID: CURATED}) == said


def test_a_curated_row_is_written_as_a_case_with_the_ground_truth_as_expectation(
    tmp_path: Path,
) -> None:
    data = project(tmp_path, [row()])
    code, lines = bench.scicoqa(tmp_path, data)
    assert (code, lines[0]) == (0, f"{ID} included: benchmark/cases/scicoqa-{ID}.json")
    cases, problems = bench.frozen(tmp_path)
    assert problems == []
    want = case(
        target=f"{CODE}@{SHA}::pkg.loss:grpo",
        commit=SHA,
        outcome="structural",
        clause="rtp:grpo:c2",
        node=1,
        source=f"scicoqa:{ID}",
    )
    assert cases == {f"scicoqa-{ID}.json": contract.BenchCase.model_validate(want)}


def refusal(root: Path, curated: dict[str, object]) -> list[str]:
    """what the import of a row so curated and of another says; it writes nothing"""
    data = project(root, [row(), row(discrepancy_id=ID2)], {ID: curated, ID2: CURATED})
    code, lines = bench.scicoqa(root, data)
    assert code == 1
    assert lines[1] == f"{ID2} included: benchmark/cases/scicoqa-{ID2}.json"
    assert list((root / bench.CASES).iterdir()) == []
    assert (root / bench.MANIFEST).read_text(encoding="utf-8") == "{}\n"
    return lines


def test_a_curated_expectation_that_is_no_departure_is_refused(tmp_path: Path) -> None:
    for outcome in ["consistent", "numerical", "unsupported"]:
        lines = refusal(tmp_path / outcome, {**CURATED, "outcome": outcome, "clause": None})
        why = f"a curated outcome {outcome}: the ground truth is that the code departs"
        assert lines[0] == f"{ID} refused: {why}"


def test_a_curated_entry_that_makes_no_case_is_refused(tmp_path: Path) -> None:
    made: list[tuple[dict[str, object], str]] = [
        ({"entry": "pkg/loss.py::grpo"}, "a curated entry is no <module>:<function>"),
        ({"entry": 1}, "a curated entry is no <module>:<function>"),
        ({"clause": None}, "no case: 1 validation error for BenchCase"),
        ({"mode": "grey"}, "no case: 1 validation error for BenchCase mode"),
    ]
    for i, (over, why) in enumerate(made):
        lines = refusal(tmp_path / str(i), {**CURATED, **over})
        assert lines[0].startswith(f"{ID} refused: {why}")
        assert "\n" not in lines[0]


def test_a_curated_spec_that_does_not_cite_the_row_s_paper_is_refused(tmp_path: Path) -> None:
    for spec in ["rtp:dpo", "rtp:nope"]:
        assert bench.reasons(parsed(), ENTRIES, {ID: {**CURATED, "spec": spec}}) == [NOT_CITED]
    data = project(tmp_path, [row()], {ID: {**CURATED, "spec": "rtp:dpo"}})
    assert bench.scicoqa(tmp_path, data)[1][0] == f"{ID} excluded: {NOT_CITED}"
    assert list((tmp_path / bench.CASES).iterdir()) == []


def test_the_import_never_overwrites_a_frozen_case(tmp_path: Path) -> None:
    data = project(tmp_path, [row()])
    assert bench.scicoqa(tmp_path, data)[0] == 0
    p = tmp_path / bench.CASES / f"scicoqa-{ID}.json"
    held = p.read_bytes()
    code, lines = bench.scicoqa(tmp_path, data)
    assert (code, lines[0]) == (0, f"{ID} included: benchmark/cases/scicoqa-{ID}.json")
    other = {ID: {**CURATED, "clause": "rtp:grpo:c3"}}
    (tmp_path / bench.CURATED).write_text(json.dumps(other), encoding="utf-8")
    code, lines = bench.scicoqa(tmp_path, data)
    why = (
        f"benchmark/cases/scicoqa-{ID}.json holds other text, and a frozen case is not overwritten"
    )
    assert (code, lines[0]) == (1, f"{ID} refused: {why}")
    assert p.read_bytes() == held


def test_the_import_adds_the_pin_of_a_case_it_writes_and_changes_no_other(tmp_path: Path) -> None:
    data = project(tmp_path, [row(discrepancy_type="Paper Omission")])
    put(tmp_path, a={})
    m = tmp_path / bench.MANIFEST
    held = m.read_text(encoding="utf-8")
    assert bench.scicoqa(tmp_path, data)[0] == 0
    assert m.read_text(encoding="utf-8") == held
    dataset(tmp_path, [row()])
    assert bench.scicoqa(tmp_path, data)[0] == 0
    p = tmp_path / bench.CASES / f"scicoqa-{ID}.json"
    want = {"a.json": A, p.name: bench.digest(p.read_text(encoding="utf-8"))}
    assert m.read_text(encoding="utf-8") == hash.canonical(want) + "\n"
    assert bench.frozen(tmp_path)[1] == []


def edited_case(root: Path) -> list[str]:
    edited(root)
    return [f"manifest: a.json is {B}, the manifest pins {A}"]


def broken_manifest(root: Path) -> list[str]:
    (root / bench.MANIFEST).write_text("held\n", encoding="utf-8")
    return ["manifest: benchmark/manifest.json is no JSON with a canonical form"]


def no_case(root: Path) -> list[str]:
    (root / bench.CASES / "x.json").write_text("{}\n", encoding="utf-8")
    return ["case: x.json is no case: ", "manifest: benchmark/manifest.json names no case x.json"]


@pytest.mark.parametrize(
    "spoil",
    [edited_case, broken_manifest, no_case],
    ids=["an edited case", "a manifest that does not read", "a file that is no case"],
)
def test_the_import_refuses_frozen_cases_that_do_not_hold_and_writes_nothing(
    tmp_path: Path, spoil: Callable[[Path], list[str]]
) -> None:
    data = project(tmp_path, [row()])
    put(tmp_path, a={})
    said = spoil(tmp_path)
    before = {p: p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()}
    code, lines = bench.scicoqa(tmp_path, data)
    assert code == 1
    assert len(lines) == len(said)
    assert all(line.startswith(s) for line, s in zip(lines, said, strict=True))
    assert {p: p.read_bytes() for p in tmp_path.rglob("*") if p.is_file()} == before
    assert not (tmp_path / bench.CASES / f"scicoqa-{ID}.json").exists()


def test_the_import_prints_the_subset_size_and_the_dataset_digest(tmp_path: Path) -> None:
    data = project(tmp_path, [row(discrepancy_id=ID2, discrepancy_category="Training"), row()])
    d = hashlib.sha256(data.read_bytes()).hexdigest()
    assert bench.scicoqa(tmp_path, data) == (
        0,
        [
            f"{ID2} excluded: Training{OFF}; {NO_ENTRY}",
            f"{ID} included: benchmark/cases/scicoqa-{ID}.json",
            f"subset 1 of 2 rows, data.jsonl sha256 {d}",
        ],
    )


def test_the_import_refuses_a_line_that_is_not_a_row(tmp_path: Path) -> None:
    data = project(tmp_path, [])
    good = json.dumps(row(discrepancy_id=ID2))
    lacking = {k: v for k, v in row().items() if k != "code_url"}
    for bad in [
        "not json",
        "[]",
        "",
        json.dumps(lacking),
        json.dumps(row(paper_url=1)),
        json.dumps(row(discrepancy_id="0A1B2C3D")),
        json.dumps(row(discrepancy_id=None)),
        f'{{"discrepancy_id":"{ID}","discrepancy_id":"{ID}"}}',
        good,
    ]:
        data.write_text(f"{good}\n{bad}\n", encoding="utf-8", newline="\n")
        why = "data.jsonl line 2 is no row of the dataset with an id of its own"
        assert bench.scicoqa(tmp_path, data) == (1, [why])
    data.write_bytes(b"\xff\n")
    (line,) = bench.scicoqa(tmp_path, data)[1]
    assert line.startswith("data.jsonl cannot be read: ")
    (line,) = bench.scicoqa(tmp_path, tmp_path / "gone.jsonl")[1]
    assert line.startswith("gone.jsonl cannot be read: ")
    assert list((tmp_path / bench.CASES).iterdir()) == []


def test_the_import_refuses_a_curation_it_cannot_read(tmp_path: Path) -> None:
    data = project(tmp_path, [row()])
    cur = tmp_path / bench.CURATED
    shape = f"{bench.CURATED} is no object of discrepancy ids to partial cases of "
    for text, why in [
        ("not json", f"{bench.CURATED} is no JSON: "),
        (f'{{"{ID}":{{}},"{ID}":{{}}}}', f"{bench.CURATED} is no JSON: an object repeats a key"),
        ("[]", shape),
        (json.dumps({"xyz": CURATED}), shape),
        (json.dumps({ID: []}), shape),
        (json.dumps({ID: {**CURATED, "source": "reference"}}), shape),
        (json.dumps({ID: {k: v for k, v in CURATED.items() if k != "lower"}}), shape),
    ]:
        cur.write_text(text, encoding="utf-8")
        (line,) = bench.scicoqa(tmp_path, data)[1]
        assert line.startswith(why)
    cur.unlink()
    (line,) = bench.scicoqa(tmp_path, data)[1]
    assert line.startswith(f"{bench.CURATED} is no JSON: ")


def test_the_import_script_prints_the_record_of_the_rows_it_reads(tmp_path: Path) -> None:
    data = tmp_path / "rows.jsonl"
    r = row(paper_url="https://example.org/p", paper_url_versioned=None)
    data.write_text(json.dumps(r) + "\n", encoding="utf-8", newline="\n")
    d = hashlib.sha256(data.read_bytes()).hexdigest()
    script = str(ROOT / "benchmark/import/scicoqa.py")
    usage = "usage: uv run python benchmark/import/scicoqa.py [<dataset.jsonl>]"
    record = [
        f"{ID} excluded: {NO_PAPER}; {NO_ENTRY}",
        f"subset 0 of 1 rows, rows.jsonl sha256 {d}",
    ]
    gone = str(tmp_path / "gone.jsonl")
    for args, code, out in [([str(data)], 0, record), (["a", "b"], 2, [usage]), ([gone], 1, None)]:
        p = subprocess.run(
            [sys.executable, script, *args],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            cwd=tmp_path,
        )
        assert (p.returncode, p.stderr) == (code, "")
        assert out is None or p.stdout.splitlines() == out
    assert list(tmp_path.iterdir()) == [data]


def test_a_committed_file_naming_the_dataset_comes_with_the_dataset_s_notice() -> None:
    code, listing = check.git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    files = [f for f in listing.split("\0") if f and f != NOTICES and (ROOT / f).is_file()]
    assert code == 0
    assert files
    pattern = f"{bench.CASES}/scicoqa-*.json"
    named = [
        f
        for f in files
        if Path(f).match(pattern) or DATASET in (ROOT / f).read_bytes().decode("utf-8", "replace")
    ]
    cases, _ = bench.frozen(ROOT)
    if named or any(c.source.startswith("scicoqa:") for c in cases.values()):
        notices = (ROOT / NOTICES).read_text(encoding="utf-8")
        data = notices.partition("\n## Data\n")[2].partition("\n## ")[0]
        for s in [
            f"https://huggingface.co/datasets/{DATASET}",
            "CC-BY-4.0",
            "https://creativecommons.org/licenses/by/4.0/",
            "docs/adr/0008-benchmark-subset.md",
            pattern,
        ]:
            assert s in data


def test_every_upstream_excerpt_names_its_source_and_carries_its_notice() -> None:
    """read as text, never imported or run"""
    notices = (ROOT / NOTICES).read_text(encoding="utf-8")
    adapted = notices.partition("\n## Adapted code\n")[2].partition("\n## ")[0]
    targets = sorted((ROOT / "benchmark/targets").glob("*/upstream.py"))
    assert targets
    for t in targets:
        head = t.read_text(encoding="utf-8")
        repo = re.search(r"https://github\.com/[\w.-]+/[\w.-]+", head)
        pin = re.search(r"commit ([0-9a-f]{40}), path (\S+),(?: |\n# )lines (\d+)-(\d+)", head)
        sha = re.search(r"^# sha256 ([0-9a-f]{64})$", head, re.MULTILINE)
        whole = re.search(r"^# file sha256 ([0-9a-f]{64})$", head, re.MULTILINE)
        assert repo, t
        assert pin, t
        assert sha, t
        assert whole, t
        held = t.with_name("upstream.txt").read_bytes()
        assert hashlib.sha256(held).hexdigest() == whole[1], t  # the wrapper's lines too
        lines = t.with_name("upstream.txt").read_text(encoding="utf-8").split("\n")
        body = lines[lines.index("# begin excerpt") + 1 : lines.index("# end excerpt")]
        assert len(body) == int(pin[4]) - int(pin[3]) + 1, t
        text = "".join(x + "\n" for x in body)
        assert hashlib.sha256(text.encode("utf-8")).hexdigest() == sha[1], t
        txt = t.with_name("upstream.txt").relative_to(ROOT).as_posix()
        for s in [txt, repo[0], pin[1], pin[2]]:
            assert s in adapted, (t, s)
