"""GRPO's committed suites against a reference implementation and its mutants.

The reference computes the objective of `lean/RunThePaper/Spec/GRPO.lean` in plain Python over
floats, at the assignment it is given, which defaults to the spec's default; each mutant is the
reference held at one reading whatever the suite asks. The reference passes every suite; a mutant
fails the suite whose reading it contradicts and passes the one it matches, and a failing case
names no clause. Two mutants misread the mask: one divides by the sequence length instead of the
mask's sum, one ignores the mask; the partial-mask case fails both.
"""

import json
import math
from collections.abc import Callable, Mapping
from fractions import Fraction
from functools import partial
from pathlib import Path

import pytest

from rtp import contract, hash, migrate
from rtp.vectors import check

ROOT = Path(__file__).resolve().parents[3]
FOLDER = ROOT / "artifacts" / "grpo"
DEFAULT: Mapping[str, str] = {
    "lengthNorm": "true",
    "stdNorm": "true",
    "stdSample": "false",
    "clip": "1/5",
    "kl": "1/25",
}
CLAUSES = {  # the clauses of each variant, in the order GRPO.lean declares them
    "lengthNorm": ["rtp:grpo:c10", "rtp:grpo:c12"],
    "stdNorm": ["rtp:grpo:c3"],
    "stdSample": ["rtp:grpo:c2"],
    "clip": ["rtp:grpo:c5", "rtp:grpo:c6"],
    "kl": ["rtp:grpo:c8", "rtp:grpo:c9"],
}
MUTANTS = {
    "no length normalization": ("lengthNorm", "false"),
    "no standard-deviation normalization": ("stdNorm", "false"),
    "the sample standard deviation": ("stdSample", "true"),
    "no clipping": ("clip", "none"),
    "no KL term": ("kl", "none"),
}
Rows = list[list[Fraction]]


def reference(
    *,
    logp: Rows,
    logpOld: Rows,
    logpRef: Rows,
    reward: list[Fraction],
    mask: Rows,
    at: Mapping[str, str] = DEFAULT,
    tokens: bool = False,
) -> float:
    """the objective of one group at an assignment, by variant name, over floats; `tokens`
    divides by the sequence length instead of the mask's sum"""
    r = [float(x) for x in reward]
    g = len(r)
    m = sum(r) / g
    out = 0.0
    for i in range(g):
        a = r[i] - m
        if at["stdNorm"] == "true":
            n = g - 1 if at["stdSample"] == "true" else g
            a /= math.sqrt(sum((x - m) * (x - m) for x in r) / n)
        s = 0.0
        for j, k in enumerate(mask[i]):
            ratio = math.exp(float(logp[i][j]) - float(logpOld[i][j]))
            term = ratio * a
            if at["clip"] != "none":
                e = float(Fraction(at["clip"]))
                term = min(term, min(1 + e, max(1 - e, ratio)) * a)
            if at["kl"] != "none":
                d = float(logpRef[i][j]) - float(logp[i][j])
                term -= float(Fraction(at["kl"])) * (math.exp(d) - d - 1)
            s += float(k) * term
        length = float(len(mask[i]) if tokens else sum(mask[i]))
        out += s / length if at["lengthNorm"] == "true" else s
    return out / g


def unmasked(
    *,
    logp: Rows,
    logpOld: Rows,
    logpRef: Rows,
    reward: list[Fraction],
    mask: Rows,
    at: Mapping[str, str] = DEFAULT,
) -> float:
    """the reference with every token counted, whatever the mask says"""
    ones = [[Fraction(1)] * len(r) for r in mask]
    return reference(logp=logp, logpOld=logpOld, logpRef=logpRef, reward=reward, mask=ones, at=at)


def short(v: contract.Vectors) -> dict[str, str]:
    """a suite's assignment by variant name"""
    return {i.rpartition(":")[2]: o for i, o in v.assignment.items()}


def suites() -> dict[Path, dict[str, str]]:
    """every committed suite of GRPO and its assignment"""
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


def test_every_committed_suite_passes_the_reference_implementation() -> None:
    assert len(suites()) == 8  # the default, its five deviations, the two variant verdicts' suites
    for p, a in suites().items():
        r = check.run(p, partial(reference, at=a))
        assert r.code == 0, p.name
        assert {j.status for j in r.cases} - {"unjudged"} == {"inside"}  # which: the next test
    assert check.run(default(), reference).code == 0  # the default reading needs no assignment


def test_every_singular_case_without_a_value_is_counted_unjudged(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for p, a in suites().items():
        v = check.load(p)
        r = check.run(p, partial(reference, at=a))
        unjudged = [j.singular for j in r.cases if j.status == "unjudged"]
        assert unjudged == [check.singular(v, i) for i, c in enumerate(v.cases) if not c.outputs]
        expected = ["zero mask"] if a["lengthNorm"] == "true" else []  # a length of zero
        expected += ["equal rewards"] if a["stdNorm"] == "true" else []  # a deviation of zero
        assert unjudged == expected, p.name
        assert f" unjudged {len(expected)} outside 0 " in capsys.readouterr().out


def test_a_mutant_fails_the_suite_whose_reading_it_contradicts(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(default(), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 1, how
        assert [j for j in r.cases if j.status == "outside"], how
        assert "clauses" not in capsys.readouterr().out  # the default deviates on nothing


def test_a_mutant_of_the_mask_fails_on_the_partial_mask(
    capsys: pytest.CaptureFixture[str],
) -> None:
    mutants: dict[str, Callable[..., float]] = {
        "length is t": partial(reference, tokens=True),
        "mask ignored": unmasked,
    }
    for p, a in suites().items():
        for how, fn in mutants.items():
            r = check.run(p, partial(fn, at=a))
            bad = [j.singular for j in r.cases if j.status == "outside"]
            if how == "length is t" and a["lengthNorm"] == "false":
                assert (r.code, bad) == (0, []), p.name  # no length to divide by
                continue
            assert r.code == 1, (how, p.name)
            assert "partial mask" in bad, (how, p.name)
            assert set(bad) <= {"partial mask", "zero mask"}, (how, p.name)
    assert "case 8 partial mask: out: entry 0 is " in capsys.readouterr().out


def test_a_mutant_passes_the_suite_whose_reading_it_matches() -> None:
    for how, (name, option) in MUTANTS.items():
        r = check.run(at(name, option), partial(reference, at={**DEFAULT, name: option}))
        assert r.code == 0, how


def test_the_summary_names_the_clauses_of_its_suite_s_deviation_once(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for name, option in MUTANTS.values():
        r = check.run(at(name, option), reference)  # the default reading, against a deviation
        assert r.code == 1
        assert [j for j in r.cases if j.status == "outside"]
        out = capsys.readouterr().out
        assert out.count("clauses") == 1, name
        assert out.endswith(f" deviates on clauses {' '.join(CLAUSES[name])}\n"), name


def test_the_suites_are_the_default_assignment_and_each_single_variant_deviation() -> None:
    s = spec()
    assert {v.id.rpartition(":")[2]: v.default for v in s.variants} == DEFAULT
    want = [dict(DEFAULT)] + [
        {**DEFAULT, v.id.rpartition(":")[2]: o}
        for v in s.variants
        for o in v.options
        if o != v.default
    ]
    got = list(suites().values())
    assert len(got) == len(want) + 2  # and the suites the two variant verdicts name
    assert all(a in got for a in want)
    assert {check.load(p).specHash for p in suites()} == {hash.hash_of(s)}


def test_latest_names_the_suite_of_the_default_assignment() -> None:
    latest = json.loads((FOLDER / "latest.json").read_text(encoding="utf-8"))
    assert set(latest) == {"spec", "vectors"}
    assert latest["vectors"] == default().name
    assert latest["spec"] == f"spec.{check.load(default()).specHash}.json"
