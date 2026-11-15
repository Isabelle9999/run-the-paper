import hashlib
import json
from collections.abc import Callable
from pathlib import Path

import pytest
from pydantic import ValidationError

from rtp import bench, contract, hash
from rtp.contract_test import verdict

ROOT = Path(__file__).resolve().parents[2]
WHERE = {"node": 1, "clause": "rtp:grpo:c1", "code": "c"}
AT = {"rtp:grpo:v:lengthNorm": "false", "rtp:grpo:v:clip": "1/5"}


def case(**over: object) -> dict[str, object]:
    """a white consistent case of `t.py::f` with these fields changed"""
    return {
        "schemaVersion": contract.SCHEMA_VERSION,
        "spec": "rtp:grpo",
        "target": "t.py::f",
        "commit": "c",
        "mode": "white",
        "format": "binary64",
        "ports": {},
        "lower": [],
        "outcome": "consistent",
        "clause": None,
        "assignments": [],
        "source": "reference",
        **over,
    }


def put(root: Path, **cases: dict[str, object]) -> None:
    """case files of these changes to `case`, each canonical, and the manifest pinning them"""
    folder = root / bench.CASES
    folder.mkdir(parents=True, exist_ok=True)
    for name, over in cases.items():
        text = bench.text(bench.Case.model_validate(case(**over)))
        (folder / f"{name}.json").write_text(text, encoding="utf-8", newline="\n")
    (root / bench.MANIFEST).write_text(bench.manifest(root), encoding="utf-8", newline="\n")


def refused(why: str, **over: object) -> None:
    with pytest.raises(ValidationError, match=why):
        bench.Case.model_validate(case(**over))


def test_a_case_names_its_clause_exactly_when_it_is_white_structural() -> None:
    bench.Case.model_validate(case(outcome="structural", clause="rtp:grpo:c1"))
    bench.Case.model_validate(case(outcome="structural", mode="black"))
    why = "names a clause exactly when it is white and structural"
    refused(why, outcome="structural")
    refused(why, clause="rtp:grpo:c1")
    refused(why, outcome="structural", mode="black", clause="rtp:grpo:c1")


def test_a_case_names_distinct_assignments_exactly_when_it_is_a_variant() -> None:
    other = {**AT, "rtp:grpo:v:clip": "none"}
    bench.Case.model_validate(case(outcome="variant", assignments=[AT, other]))
    refused("only a variant case names assignments", assignments=[AT])
    refused("names every assignment it expects", outcome="variant")
    refused("names every assignment it expects", outcome="variant", assignments=[AT, {}])
    refused("an assignment repeats", outcome="variant", assignments=[AT, dict(AT)])


def test_a_case_s_clause_and_variants_are_of_its_spec() -> None:
    why = "a clause or a variant is not of rtp:grpo"
    refused(why, outcome="structural", clause="rtp:dpo:c1")
    refused(why, outcome="variant", assignments=[{"rtp:dpo:v:beta": "1"}])
    refused("not of rtp:grp ", spec="rtp:grp", outcome="structural", clause="rtp:grpo:c1")
    refused("should match pattern", source="scicoqa:1234")
    bench.Case.model_validate(case(source="scicoqa:0123abcd"))


def test_a_black_case_lowers_nothing() -> None:
    bench.Case.model_validate(case(mode="black"))
    bench.Case.model_validate(case(lower=["log_softmax"]))
    refused("a black case runs the code, so it lowers nothing", mode="black", lower=["log_softmax"])


def test_frozen_reads_every_case_the_manifest_names(tmp_path: Path) -> None:
    put(tmp_path, b={"outcome": "unsupported"}, a={})
    cases, problems = bench.frozen(tmp_path)
    assert problems == []
    assert list(cases) == ["a.json", "b.json"]
    assert cases["b.json"] == bench.Case.model_validate(case(outcome="unsupported"))


def lacking(root: Path) -> None:
    text = bench.text(bench.Case.model_validate(case()))
    (root / bench.CASES / "c.json").write_text(text, encoding="utf-8", newline="\n")


def stray(root: Path) -> None:
    (root / bench.CASES / "a.json").unlink()


def edited(root: Path) -> None:
    c = bench.Case.model_validate(case(outcome="unsupported"))
    (root / bench.CASES / "a.json").write_text(bench.text(c), encoding="utf-8", newline="\n")


def unpinned(root: Path) -> None:
    (root / bench.MANIFEST).unlink()


def unread(root: Path) -> None:
    (root / bench.MANIFEST).write_text('{"a.json":"x"}\n', encoding="utf-8")


A = bench.digest(bench.text(bench.Case.model_validate(case())))
B = bench.digest(bench.text(bench.Case.model_validate(case(outcome="unsupported"))))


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
    c = bench.Case.model_validate(VARIANT)
    other = {"rtp:grpo:v:clip": "none", "rtp:grpo:v:lengthNorm": "false"}
    vs = found(
        {"outcome": "variant", "assignment": other}, {"outcome": "variant", "assignment": AT}
    )
    assert bench.expected(c) == [
        "variant clip=1/5,lengthNorm=false",
        "variant clip=none,lengthNorm=false",
    ]
    assert bench.matches(c, vs)
    assert bench.matches(c, vs[::-1])
    s = bench.Case.model_validate(case(outcome="structural", clause="rtp:grpo:c1"))
    assert bench.expected(s) == ["structural rtp:grpo:c1"]
    assert bench.matches(s, found({"outcome": "structural", "localization": WHERE}))
    assert bench.expected(bench.Case.model_validate(case())) == ["consistent"]


@pytest.mark.parametrize(
    ("over", "verdicts", "said"),
    [
        ({}, found({"outcome": "numerical"}), ["numerical"]),
        (
            {"outcome": "structural", "clause": "rtp:grpo:c2"},
            found({"outcome": "structural", "localization": WHERE}),
            ["structural rtp:grpo:c1"],
        ),
        (
            VARIANT,
            found(
                {"outcome": "variant", "assignment": AT},
                {"outcome": "variant", "assignment": {**AT, "rtp:grpo:v:clip": "1/10"}},
            ),
            ["variant clip=1/5,lengthNorm=false", "variant clip=1/10,lengthNorm=false"],
        ),
        (
            VARIANT,
            found({"outcome": "variant", "assignment": AT}),
            ["variant clip=1/5,lengthNorm=false"],
        ),
        ({"commit": "d"}, found({}), ["consistent target c"]),
        (
            {"mode": "black"},
            found({}),
            ["consistent mode white"],
        ),
        ({}, "lake build M failed\nbuilt", ["failed: lake build M failed"]),
    ],
    ids=[
        "outcome",
        "clause",
        "assignment",
        "a missing verdict",
        "target commit",
        "mode",
        "a failed run",
    ],
)
def test_a_case_names_what_differs(
    over: dict[str, object], verdicts: list[contract.Verdict] | str, said: list[str]
) -> None:
    c = bench.Case.model_validate({**case(), **over})
    assert bench.observed(c, verdicts) == said
    assert not bench.matches(c, verdicts)


def test_an_empty_failure_still_says_it_failed() -> None:
    assert bench.observed(bench.Case.model_validate(case()), "") == ["failed: "]


def test_the_committed_cases_match_the_manifest() -> None:
    cases, problems = bench.frozen(ROOT)
    assert problems == []
    assert len(cases) == 23
    text = (ROOT / bench.MANIFEST).read_text(encoding="utf-8")
    assert text == bench.manifest(ROOT)  # what rtp bench --freeze writes


def test_every_grpo_target_has_a_committed_case() -> None:
    cases, _ = bench.frozen(ROOT)
    pinned = {(c.target, c.commit, tuple(c.lower)) for c in cases.values()}
    store = ROOT / "artifacts" / "grpo"
    for p in sorted((store / "verdicts").glob("verdict.*.json")):
        v = contract.Verdict.model_validate_json(p.read_text(encoding="utf-8"))
        lowered: list[str] = []
        if v.mode == "white":  # a black run record lowers nothing
            cap = store / "captures" / f"capture.{v.inputsHash}.json"
            lowered = json.loads(cap.read_text(encoding="utf-8"))["lowered"]
        at = f"{v.target.repository}::{v.target.entry}"
        assert (at, v.target.commit, tuple(lowered)) in pinned, p.name
    files = {c.target.partition("::")[0] for c in cases.values()}
    assert files == {
        p.relative_to(ROOT).as_posix() for p in (ROOT / "benchmark/targets/grpo").glob("*.py")
    }
    for c in cases.values():
        held = (ROOT / c.target.partition("::")[0]).read_bytes()
        assert c.commit == "sha256:" + hashlib.sha256(held).hexdigest()
