"""PPO-clip's committed suites against a reference implementation and its mutants.

The reference computes the objective of `lean/RunThePaper/Spec/PPO.lean` in plain Python over
floats, at the assignment it is given, which defaults to the spec's default; each mutant is the
reference held at one variant's other reading whatever the suite asks. The reference passes every
suite; a mutant fails the default suite and passes the suite of its own reading. A suite that
normalizes the advantages writes no value for one sample, whose sample standard deviation divides
by zero.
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
FOLDER = ROOT / "artifacts" / "ppo-clip"
DEFAULT: Mapping[str, str] = {
    "clip": "1/5",
    "vfCoef": "1",
    "normAdv": "false",
    "valueClip": "false",
}
MUTANTS = {
    "the smaller clip": ("clip", "1/10"),
    "the larger clip": ("clip", "3/10"),
    "half the value loss": ("vfCoef", "1/2"),
    "a quarter of the value loss": ("vfCoef", "1/4"),
    "normalized advantages": ("normAdv", "true"),
    "the clipped value loss": ("valueClip", "true"),
}


def reference(
    *,
    advantage: list[Fraction],
    ratio: list[Fraction],
    value: list[Fraction],
    valueOld: list[Fraction],
    returns: list[Fraction],
    at: Mapping[str, str] = DEFAULT,
) -> float:
    """the objective of one batch at an assignment, by variant name, over floats"""
    e = float(Fraction(at["clip"]))
    c = float(Fraction(at["vfCoef"]))
    a = [float(x) for x in advantage]
    n = len(a)
    if at["normAdv"] == "true":
        m = sum(a) / n
        s = math.sqrt(sum((x - m) * (x - m) for x in a) / (n - 1))
        a = [(x - m) / (s + 1e-8) for x in a]
    out = 0.0
    for ai, r, v, vo, rt in zip(a, ratio, value, valueOld, returns, strict=True):
        surr = min(float(r) * ai, min(1 + e, max(1 - e, float(r))) * ai)
        d = float(v) - float(rt)
        loss = d * d
        if at["valueClip"] == "true":
            k = float(vo) + min(e, max(-e, float(v) - float(vo))) - float(rt)
            loss = max(loss, k * k)
        out += surr - c * loss
    return out / n


def short(v: contract.Vectors) -> dict[str, str]:
    """a suite's assignment by variant name"""
    return {i.rpartition(":")[2]: o for i, o in v.assignment.items()}


def suites() -> dict[Path, dict[str, str]]:
    """every committed suite of PPO-clip and its assignment"""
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


def test_every_committed_ppo_clip_suite_passes_the_reference() -> None:
    assert len(suites()) == 8  # the default, six deviations, the upstream variant verdict's suite
    for p, a in suites().items():
        r = check.run(p, partial(reference, at=a))
        assert r.code == 0, p.name
        unjudged = [j.singular for j in r.cases if j.status == "unjudged"]
        assert unjudged == (["one sample"] if a["normAdv"] == "true" else []), p.name
        assert {j.status for j in r.cases} - {"unjudged"} == {"inside"}
    assert check.run(default(), reference).code == 0  # the default reading needs no assignment


def test_a_ppo_clip_mutant_fails_the_default_suite() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(default(), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 1, how
        assert [j for j in r.cases if j.status == "outside"], how


def test_a_ppo_clip_mutant_passes_the_suite_of_its_reading() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(at(name, option), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 0, how


def test_the_ppo_clip_suites_are_the_default_and_each_single_variant_deviation() -> None:
    s = spec()
    assert {v.id.rpartition(":")[2]: v.default for v in s.variants} == DEFAULT
    want = [dict(DEFAULT)] + [
        {**DEFAULT, v.id.rpartition(":")[2]: o}
        for v in s.variants
        for o in v.options
        if o != v.default
    ]
    got = list(suites().values())
    assert len(got) == len(want) + 1  # and the suite the upstream variant verdict names
    assert all(a in got for a in want)
    assert {check.load(p).specHash for p in suites()} == {hash.hash_of(s)}
    latest = json.loads((FOLDER / "latest.json").read_text(encoding="utf-8"))
    assert latest == {"spec": f"spec.{hash.hash_of(s)}.json", "vectors": default().name}
