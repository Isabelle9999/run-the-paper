"""The cross-entropy's committed suites against a reference implementation and its mutants.

The reference computes the loss of `lean/RunThePaper/Spec/CrossEntropy.lean` in plain Python over
floats, at the assignment it is given, which defaults to the spec's default; each mutant is the
reference held at one variant's other reading whatever the suite asks. The reference passes every
suite; a mutant fails the default suite and passes the suite of its own reading.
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
FOLDER = ROOT / "artifacts" / "cross-entropy"
DEFAULT: Mapping[str, str] = {"smoothing": "1/10", "others": "false", "mean": "true"}
MUTANTS = {
    "no smoothing": ("smoothing", "0"),
    "the mass over the other classes": ("others", "true"),
    "the batch sum": ("mean", "false"),
}
Rows = list[list[Fraction]]


def row(z: list[float], q: list[float], at: Mapping[str, str]) -> float:
    """one row's loss at an assignment, by variant name"""
    eps = float(Fraction(at["smoothing"]))
    c = len(z)
    s = sum(math.exp(x) for x in z)
    u = [(1 - y) / (c - 1) if at["others"] == "true" else 1 / c for y in q]
    terms = zip(z, q, u, strict=True)
    return -sum(((1 - eps) * y + eps * w) * math.log(math.exp(x) / s) for x, y, w in terms)


def reference(*, logits: Rows, target: Rows, at: Mapping[str, str] = DEFAULT) -> float:
    """the loss of a batch at an assignment, by variant name, over floats"""
    rows = [
        row([float(x) for x in z], [float(y) for y in q], at)
        for z, q in zip(logits, target, strict=True)
    ]
    return sum(rows) / len(rows) if at["mean"] == "true" else sum(rows)


def short(v: contract.Vectors) -> dict[str, str]:
    """a suite's assignment by variant name"""
    return {i.rpartition(":")[2]: o for i, o in v.assignment.items()}


def suites() -> dict[Path, dict[str, str]]:
    """every committed suite of the cross-entropy and its assignment"""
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


def test_every_committed_cross_entropy_suite_passes_the_reference() -> None:
    assert len(suites()) == 4  # the default and its three deviations
    for p, a in suites().items():
        r = check.run(p, partial(reference, at=a))
        assert r.code == 0, p.name
        assert {j.status for j in r.cases} == {"inside"}  # every case has a value
    assert check.run(default(), reference).code == 0  # the default reading needs no assignment


def test_a_cross_entropy_mutant_fails_the_default_suite() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(default(), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 1, how
        assert [j for j in r.cases if j.status == "outside"], how


def test_a_cross_entropy_mutant_passes_the_suite_of_its_reading() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(at(name, option), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 0, how


def test_the_cross_entropy_suites_are_the_default_and_each_single_variant_deviation() -> None:
    s = spec()
    assert {v.id.rpartition(":")[2]: v.default for v in s.variants} == DEFAULT
    want = [dict(DEFAULT)] + [
        {**DEFAULT, v.id.rpartition(":")[2]: o}
        for v in s.variants
        for o in v.options
        if o != v.default
    ]
    got = list(suites().values())
    assert len(got) == len(want)
    assert all(a in got for a in want)
    assert {check.load(p).specHash for p in suites()} == {hash.hash_of(s)}
    latest = json.loads((FOLDER / "latest.json").read_text(encoding="utf-8"))
    assert latest == {"spec": f"spec.{hash.hash_of(s)}.json", "vectors": default().name}
