from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from unittest.mock import Mock

import pytest

from rtp import contract, hash
from rtp.contract_test import H, spec
from rtp.vectors import check


def row(data: list[str], lo: str, hi: str) -> dict[str, object]:
    """one case: one input row and the enclosure of the sum of it"""
    return {
        "inputs": {"logp": {"shape": [len(data)], "data": data}},
        "outputs": {"loss": {"shape": [], "lo": [lo], "hi": [hi]}},
    }


def suite(cases: list[dict[str, object]], **over: object) -> dict[str, object]:
    doc: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "assignment": {"rtp:grpo:v:lengthNorm": "token"},
        "format": "exact",
        "cases": cases,
        "generator": {"grid": "g", "singular": [], "seed": 1},
        "engine": "lean_exact",
    }
    doc.update(over)
    return doc


def written(folder: Path, doc: dict[str, object]) -> Path:
    """one suite as a producer writes it: canonical text plus one newline, named by its hash"""
    v = contract.Vectors.model_validate(doc)
    p = folder / f"vectors.{hash.hash_of(v)}.json"
    p.write_text(hash.canonical(v.model_dump(mode="json")) + "\n", encoding="utf-8", newline="\n")
    return p


def total(logp: object) -> object:
    """the implementation under test: the sum of one row, in the arithmetic it was fed"""
    assert isinstance(logp, list)
    xs: list[Fraction | float] = logp
    return sum(xs)


def gives(got: object) -> Callable[..., object]:
    """an implementation that gives the same value for every case"""

    def fn(**_ins: object) -> object:
        return got

    return fn


def test_a_suite_loads_only_under_the_hash_its_name_gives(tmp_path: Path) -> None:
    p = written(tmp_path, suite([row(["1/2"], "1/2", "1/2")]))
    assert check.load(p).engine == "lean_exact"
    assert check.load(str(p)).format == "exact"  # a string path too
    moved = p.rename(tmp_path / f"vectors.{'a' * 64}.json")
    with pytest.raises(ValueError, match=f"{moved.name} holds the suite {p.name}"):
        check.load(moved)
    plain = tmp_path / "suite.json"
    plain.write_text(moved.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="holds the suite"):
        check.load(plain)


def test_every_case_of_an_exact_suite_passes_its_own_values(tmp_path: Path) -> None:
    cases = [row(["1/3", "1/6"], "1/2", "1/2"), row(["-7/3", "1/3"], "-2", "-2")]
    r = check.run(written(tmp_path, suite(cases)), total)
    assert r.code == 0
    assert [(j.case, j.status, j.width, j.reason) for j in r.cases] == [
        (0, "inside", Fraction(0), None),
        (1, "inside", Fraction(0), None),
    ]


def test_a_value_outside_the_enclosure_fails_with_its_case_and_width(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    cases = [row(["1/2"], "0", "1/4"), row(["1/2"], "0", "1")]
    r = check.run(written(tmp_path, suite(cases)), total)
    assert r.code == 1
    first = r.cases[0]
    assert (first.status, first.width) == ("outside", Fraction(1, 4))
    assert first.reason == "loss: entry 0 is 1/2, outside [0, 1/4]"
    assert r.cases[1].status == "inside"
    assert "case 0: loss: entry 0 is 1/2, outside [0, 1/4]\n" in capsys.readouterr().out


def test_the_report_names_the_singular_case_the_generator_lists(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    cases = [row(["1/2"], "1/2", "1/2"), row(["0"], "1", "1")]
    doc = suite(cases, generator={"grid": "g", "singular": ["zero mask"], "seed": 1})
    r = check.run(written(tmp_path, doc), total)
    assert [(j.case, j.singular, j.status) for j in r.cases] == [
        (0, None, "inside"),
        (1, "zero mask", "outside"),
    ]
    assert "case 1 zero mask: loss: entry 0 is 0, outside [1, 1]\n" in capsys.readouterr().out


def test_a_case_with_no_expected_output_is_counted_unjudged(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blank: dict[str, object] = {
        "inputs": {"logp": {"shape": [1], "data": ["1/2"]}},
        "outputs": {},
    }
    seen: list[object] = []

    def fed(logp: object) -> object:
        seen.append(logp)
        return total(logp)

    one = {"grid": "g", "singular": ["one token"], "seed": 1}
    r = check.run(written(tmp_path, suite([row(["1/3"], "1/3", "1/3"), blank], generator=one)), fed)
    assert r.code == 0
    assert [(j.status, j.reason, j.width) for j in r.cases] == [
        ("inside", None, Fraction(0)),
        ("unjudged", None, Fraction(0)),
    ]
    assert seen == [[Fraction(1, 3)]]  # the unjudged case feeds nothing
    assert "judged 1 unjudged 1 outside 0" in capsys.readouterr().out


def test_a_case_left_without_its_output_is_unjudged_and_fails_the_run(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blank: dict[str, object] = {
        "inputs": {"logp": {"shape": [1], "data": ["1/2"]}},
        "outputs": {},
    }
    one = {"grid": "g", "singular": ["one token"], "seed": 1}
    p = written(tmp_path, suite([row(["1/3"], "1/3", "1/3"), blank, blank], generator=one))
    r = check.run(p, total)
    assert r.code == 1
    assert [(j.case, j.singular, j.status) for j in r.cases] == [
        (0, None, "inside"),
        (1, None, "unjudged"),
        (2, "one token", "unjudged"),
    ]
    assert capsys.readouterr().out == (  # the singular case prints nothing, the summary last
        "case 1 has no expected output\n"
        f"{p.name} lengthNorm=token certified judged 1 unjudged 2 outside 0 width 0\n"
    )


def test_the_float_formats_feed_floats_and_compare_them_exactly(tmp_path: Path) -> None:
    kinds: list[str] = []

    def fed(logp: object) -> object:
        assert isinstance(logp, list)
        kinds.extend(type(x).__name__ for x in logp)
        return total(logp)

    # a quarter is a float exactly; a tenth is not, and the comparison says so
    cases = [row(["1/4", "1/4"], "1/2", "1/2"), row(["1/10"], "1/10", "1/10")]
    for fmt in ("binary32", "binary64"):
        doc = suite(cases, format=fmt, engine="lean_interval")
        r = check.run(written(tmp_path, doc), fed)
        assert r.code == 1
        assert r.cases[0].status == "inside"
        assert r.cases[1].reason == (
            "loss: entry 0 is 3602879701896397/36028797018963968, outside [1/10, 1/10]"
        )
    assert kinds == ["float"] * 6


def leaves(rows: object) -> list[object]:
    return [x for r in rows for x in leaves(r)] if isinstance(rows, list) else [rows]


class Arr:
    """an array library's constructor: like `torch.tensor` it infers a dtype only from floats and
    ints, and refuses a `Fraction`"""

    def __init__(self, rows: object) -> None:
        bad = [x for x in leaves(rows) if type(x) not in (float, int)]
        if bad:
            raise TypeError(f"could not infer dtype of {type(bad[0]).__name__}")
        self.rows = rows


def asarray(rows: object) -> object:
    """`numpy.asarray(rows, dtype=float)`, as far as nested rows go: every entry read as a float"""
    if isinstance(rows, list):
        return [asarray(r) for r in rows]
    assert isinstance(rows, Fraction | int | float)
    return float(rows)


def test_an_adapter_builds_the_arrays_the_function_takes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    def fed(logp: object) -> object:
        assert isinstance(logp, Arr)
        return total(logp.rows)

    p = written(tmp_path, suite([row(["1/4", "1/4"], "1/2", "1/2")]))
    r = check.run(p, fed, adapt=Arr)  # an exact suite feeds fractions, which the library refuses
    assert (r.code, r.cases[0].reason) == (1, "TypeError: could not infer dtype of Fraction")
    assert "case 0: TypeError: could not infer dtype of Fraction\n" in capsys.readouterr().out
    r = check.run(p, fed, adapt=lambda r: Arr(asarray(r)))  # the documented adapter
    assert (r.code, r.cases[0].status) == (0, "inside")


def test_the_inputs_arrive_as_nested_rows_in_row_major_order(tmp_path: Path) -> None:
    case: dict[str, object] = {
        "inputs": {
            "logp": {"shape": [2, 2], "data": ["1", "2", "3", "4"]},
            "mask": {"shape": [], "data": ["1/2"]},
            "none": {"shape": [0, 2], "data": []},
        },
        "outputs": {"loss": {"shape": [0], "lo": [], "hi": []}},
    }
    seen: dict[str, object] = {}

    def fed(**ins: object) -> object:
        seen.update(ins)
        return []

    r = check.run(written(tmp_path, suite([case])), fed)
    assert (r.code, r.cases[0].status, r.cases[0].width) == (0, "inside", Fraction(0))
    assert seen == {
        "logp": [[Fraction(1), Fraction(2)], [Fraction(3), Fraction(4)]],
        "mask": Fraction(1, 2),
        "none": [],
    }


def test_an_output_of_another_shape_fails_its_case(tmp_path: Path) -> None:
    case: dict[str, object] = {
        "inputs": {"logp": {"shape": [2], "data": ["1", "2"]}},
        "outputs": {"loss": {"shape": [2, 1], "lo": ["1", "2"], "hi": ["1", "2"]}},
    }
    p = written(tmp_path, suite([case]))
    for got in (3, [[1], [2], [3]], [[1], [2, 2]], [1, 2]):
        r = check.run(p, gives(got))
        assert r.code == 1
        assert r.cases[0].reason == "loss: no value of shape [2, 1]"
    assert check.run(p, gives([[1], [2]])).code == 0


def test_a_function_that_raises_fails_its_case_with_the_reason(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    def broken(**_ins: object) -> object:
        raise ValueError("no sum here")

    r = check.run(written(tmp_path, suite([row(["1/2"], "0", "1")])), broken)
    assert r.code == 1
    assert (r.cases[0].reason, r.cases[0].width) == ("ValueError: no sum here", Fraction(0))
    assert "case 0: ValueError: no sum here\n" in capsys.readouterr().out


def test_the_summary_line_reports_the_level_and_the_maximal_width(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blank: dict[str, object] = {"inputs": {}, "outputs": {}}
    cases = [row(["1/2"], "0", "1"), row(["1/2"], "1/4", "1/2"), blank]
    doc = suite(
        cases,
        engine="lean_interval",
        assignment={"rtp:grpo:v:lengthNorm": "token", "rtp:grpo:v:clip": "none"},
        generator={"grid": "g", "singular": ["one token"], "seed": 1},
    )
    p = written(tmp_path, doc)
    assert check.run(p, total).code == 0
    assert capsys.readouterr().out == (
        f"{p.name} clip=none,lengthNorm=token enclosed judged 2 unjudged 1 outside 0 width 1\n"
    )
    exact = written(tmp_path, suite([row(["1/2"], "1/2", "1/2")]))
    assert check.run(exact, total).code == 0
    assert "lengthNorm=token certified judged 1" in capsys.readouterr().out


def spec_beside(folder: Path) -> tuple[Path, str]:
    """the spec a suite can name, where a client reads it: beside the suite, named by its hash"""
    s = spec()
    h = hash.hash_of(s)
    p = folder / f"spec.{h}.json"
    p.write_text(hash.canonical(s.model_dump(mode="json")) + "\n", encoding="utf-8", newline="\n")
    return p, h


def test_the_summary_names_the_clauses_of_the_variants_the_assignment_deviates_on(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _, h = spec_beside(tmp_path)
    cases = [row(["1/2"], "0", "1/4"), row(["1/2"], "0", "1")]
    off = suite(cases, specHash=h, assignment={"rtp:grpo:v:lengthNorm": "none"})
    p = written(tmp_path, off)
    assert check.run(p, total).code == 1
    out = capsys.readouterr().out
    assert "case 0: loss: entry 0 is 1/2, outside [0, 1/4]\n" in out  # a case names no clause
    assert out.endswith(
        f"{p.name} lengthNorm=none certified judged 2 unjudged 0 outside 1 width 1"
        " deviates on clauses rtp:grpo:c1\n"
    )
    assert check.run(p, gives(Fraction(1, 8))).code == 0  # a passing run names them too
    assert capsys.readouterr().out.endswith(" deviates on clauses rtp:grpo:c1\n")


def test_the_default_suite_names_no_clause(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    at, h = spec_beside(tmp_path)
    cases = [row(["1/2"], "0", "1/4"), row(["1/2"], "0", "1")]
    paper = suite(cases, specHash=h, assignment={"rtp:grpo:v:lengthNorm": "token"})
    none = suite(cases, specHash=h, assignment={})  # a suite that assigns no variant
    for doc in (paper, none):
        assert check.run(written(tmp_path, doc), total, spec=at).code == 1
        out = capsys.readouterr().out
        assert "case 0: loss: entry 0 is 1/2, outside [0, 1/4]\n" in out
        assert "clauses" not in out


def test_a_suite_with_no_expected_output_fails_the_run(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blank: dict[str, object] = {
        "inputs": {"logp": {"shape": [1], "data": ["1/2"]}},
        "outputs": {},
    }

    broken = Mock(side_effect=ValueError("no sum here"))  # it raises on every case
    doc = suite([blank, blank], generator={"grid": "g", "singular": ["zero mask"], "seed": 1})
    for fn in (total, broken):
        r = check.run(written(tmp_path, doc), fn)
        assert r.code == 1
        assert [(j.singular, j.status) for j in r.cases] == [
            (None, "unjudged"),
            ("zero mask", "unjudged"),
        ]
        out = capsys.readouterr().out
        assert out.endswith(
            "judged 0 unjudged 2 outside 0 width 0\nno case of this suite has an expected output\n"
        )
    assert not broken.called
    r = check.run(written(tmp_path, suite([])), total)  # no case at all
    assert r.code == 1
    assert "no case of this suite has an expected output\n" in capsys.readouterr().out


def test_a_failure_names_no_clause_without_a_spec_document(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    off = suite([row(["1/2"], "0", "1/4")], assignment={"rtp:grpo:v:lengthNorm": "none"})
    r = check.run(written(tmp_path, off), total)
    assert r.code == 1
    assert "clauses" not in capsys.readouterr().out


def test_a_spec_that_is_not_the_one_the_suite_names_is_refused(tmp_path: Path) -> None:
    at, _ = spec_beside(tmp_path)
    p = written(tmp_path, suite([row(["1/2"], "0", "1")]))  # its specHash is another spec's
    with pytest.raises(ValueError, match="is not the spec"):
        check.run(p, total, spec=at)


def test_two_outputs_are_read_by_name_and_a_bare_value_judges_neither(tmp_path: Path) -> None:
    case: dict[str, object] = {
        "inputs": {"logp": {"shape": [1], "data": ["1/2"]}},
        "outputs": {
            "loss": {"shape": [], "lo": ["1/2"], "hi": ["1/2"]},
            "kl": {"shape": [], "lo": ["0"], "hi": ["0"]},
        },
    }
    p = written(tmp_path, suite([case]))

    def both(logp: object) -> object:
        return {"loss": total(logp), "kl": 0}

    assert check.run(p, both).code == 0
    r = check.run(p, total)  # one value where the case has two outputs
    assert r.code == 1
    assert r.cases[0].reason == (
        "kl: nothing came back under this name; loss: nothing came back under this name"
    )


def test_a_scalar_of_an_array_library_and_a_value_that_is_no_number(tmp_path: Path) -> None:
    class Cell:
        """what an array library gives for one entry: the number behind `item`"""

        def item(self) -> object:
            return 0.25

    p = written(tmp_path, suite([row(["1/4"], "1/4", "1/4")]))
    assert check.run(p, gives(Cell())).code == 0
    r = check.run(p, gives("a quarter"))
    assert r.cases[0].reason == "loss: no value of shape []"
