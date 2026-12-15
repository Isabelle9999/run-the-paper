"""The KL estimators' committed suites against a reference implementation and its mutants.

The reference computes the estimates of `lean/RunThePaper/Spec/KL.lean` in plain Python over
floats, at the assignment it is given, which defaults to the spec's default; each mutant is the
reference held at one variant's other reading whatever the suite asks. The reference passes every
suite; a mutant fails the default suite and passes the suite of its own reading. The clamps differ
only on the case whose log ratio is past them.
"""

import json
import math
from collections.abc import Mapping
from fractions import Fraction
from functools import partial
from pathlib import Path

from rtp import contract, hash, migrate
from rtp.vectors import check

ROOT = Path(__file__).resolve().parents[3]
FOLDER = ROOT / "artifacts" / "kl-estimators"
DEFAULT: Mapping[str, str] = {"estimator": "3", "clamp": "false"}
MUTANTS = {
    "the naive estimator": ("estimator", "1"),
    "the squared log ratio": ("estimator", "2"),
    "the clamped estimate": ("clamp", "true"),
}
Rows = list[list[Fraction]]


def estimate(logp: float, ref: float, at: Mapping[str, str]) -> float:
    """one token's estimate at an assignment, by variant name"""
    d = ref - logp
    if at["estimator"] == "1":
        return logp - ref
    if at["estimator"] == "2":
        return 0.5 * d * d
    if at["clamp"] == "true":
        d = min(20.0, max(-20.0, d))
        return min(10.0, max(-10.0, math.exp(d) - d - 1))
    return math.exp(d) - d - 1


def reference(*, logp: Rows, logpRef: Rows, at: Mapping[str, str] = DEFAULT) -> list[list[float]]:
    """the estimate of every token at an assignment, by variant name, over floats"""
    return [
        [estimate(float(p), float(r), at) for p, r in zip(ps, rs, strict=True)]
        for ps, rs in zip(logp, logpRef, strict=True)
    ]


def short(v: contract.Vectors) -> dict[str, str]:
    """a suite's assignment by variant name"""
    return {i.rpartition(":")[2]: o for i, o in v.assignment.items()}


def suites() -> dict[Path, dict[str, str]]:
    """every committed suite of the KL estimators and its assignment"""
    return {p: short(check.load(p)) for p in sorted(FOLDER.glob("vectors.*.json"))}


def at(name: str, option: str) -> Path:
    """the committed suite of the default assignment with one variant read another way"""
    want = {**DEFAULT, name: option}
    return next(p for p, a in suites().items() if a == want)


def default() -> Path:
    return next(p for p, a in suites().items() if a == DEFAULT)


def spec() -> contract.Spec:
    latest = json.loads((FOLDER / "latest.json").read_text(encoding="utf-8"))
    return migrate.load(FOLDER / latest["spec"], contract.Spec)


def test_every_committed_kl_suite_passes_the_reference() -> None:
    assert len(suites()) == 6  # the default, its three deviations and two judged readings
    for p, a in suites().items():
        r = check.run(p, partial(reference, at=a))
        assert r.code == 0, p.name
        assert {j.status for j in r.cases} == {"inside"}  # every case has a value
    assert check.run(default(), reference).code == 0  # the default reading needs no assignment


def test_a_kl_mutant_fails_the_default_suite() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(default(), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 1, how
        assert [j for j in r.cases if j.status == "outside"], how
    clamped = partial(reference, at={**DEFAULT, "clamp": "true"})
    out = [j.singular for j in check.run(default(), clamped).cases if j.status == "outside"]
    assert out == ["a log ratio past the clamp"]


def test_a_kl_mutant_passes_the_suite_of_its_reading() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(at(name, option), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 0, how


def test_the_kl_suites_are_the_default_its_deviations_and_the_judged_readings() -> None:
    """the judged readings: k1 and k2 clamped, where the committed verdicts of k1 and k2 land"""
    s = spec()
    assert {v.id.rpartition(":")[2]: v.default for v in s.variants} == DEFAULT
    want = [dict(DEFAULT)] + [
        {**DEFAULT, v.id.rpartition(":")[2]: o}
        for v in s.variants
        for o in v.options
        if o != v.default
    ]
    want += [{"estimator": e, "clamp": "true"} for e in ("1", "2")]
    got = list(suites().values())
    assert len(got) == len(want)
    assert all(a in got for a in want)
    assert {check.load(p).specHash for p in suites()} == {hash.hash_of(s)}
    latest = json.loads((FOLDER / "latest.json").read_text(encoding="utf-8"))
    assert latest == {"spec": f"spec.{hash.hash_of(s)}.json", "vectors": default().name}
