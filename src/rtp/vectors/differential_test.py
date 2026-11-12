"""The Lean engine against Python's rationals: the exact cases Engines.lean pins, recomputed here.

The check module pins under `#guard_msgs` the cases the exact engine writes for a masked mean, so
the build fails when the engine's arithmetic moves; this test reads that pinned text, computes the
same mean over `fractions.Fraction` from the pinned inputs, and holds the two byte for byte. The
same file pins what the engines give a definition with a transcendental, which is held here too:
the exact engine refuses it, and the enclosed engine's widest bound is wider than a point.
"""

import json
import re
from fractions import Fraction
from pathlib import Path

from rtp import contract, hash
from rtp.vectors import check

ROOT = Path(__file__).resolve().parents[3]
ENGINES = ROOT / "lean/RunThePaper/Checks/Engines.lean"


def pinned(call: str) -> str:
    """The message a `#guard_msgs` block pins for the `#eval` whose line starts with this call."""
    text = ENGINES.read_text(encoding="utf-8")
    m = re.search(r"/--\s*info: (.*?)\s*-/\n#guard_msgs in\n#eval IO\.println " + call, text)
    assert m, call
    return m.group(1)


def mean(case: contract.Case) -> Fraction:
    """the mean of x over the entries its mask keeps, in exact arithmetic"""
    xs = [Fraction(v) for v in case.inputs["x"].data]
    ms = [Fraction(v) for v in case.inputs["mask"].data]
    return sum((m * x for m, x in zip(ms, xs, strict=True)), Fraction(0)) / sum(ms, Fraction(0))


def cases() -> list[contract.Case]:
    return [contract.Case.model_validate(c) for c in json.loads(pinned(EXACT))]


EXACT = re.escape("(match exactSuite maskedMeanInputs [] with")


def test_the_pinned_exact_cases_are_what_python_computes() -> None:
    read = cases()
    assert len(read) == 3  # the two grid cases and the half masked one
    ours = [
        {
            "inputs": {n: t.model_dump(mode="json") for n, t in c.inputs.items()},
            "outputs": {"out": {"shape": [], "lo": [str(mean(c))], "hi": [str(mean(c))]}},
        }
        for c in read
    ]
    assert hash.canonical(ours) == pinned(EXACT)


def test_the_checker_finds_every_pinned_case_inside_at_width_zero() -> None:
    for c in cases():
        assert check.judge(c, mean(c)) == [check.Out("out", True, Fraction(0), None)]
        assert not check.judge(c, mean(c) + Fraction(1, 2**32))[0].inside  # a point, not a range


def test_the_exact_engine_refuses_a_definition_with_a_transcendental() -> None:
    refused = pinned(re.escape("(match exactSuite GRPO.vectors paperReading with"))
    assert re.fullmatch(r"grid case \d+: the definition determines no exact value", refused)
    text = ENGINES.read_text(encoding="utf-8")
    assert (
        "def grpoEnclosed : Except String Suite := enclosedSuite GRPO.vectors paperReading" in text
    )
    widest = Fraction(pinned(re.escape("(match grpoEnclosed.map maxWidth with")))
    assert widest > 0  # the same reading, enclosed: bounds, not points
