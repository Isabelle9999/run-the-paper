from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from pydantic import ValidationError

from rtp import contract, hash
from rtp.contract_test import H, spec, vectors
from rtp.run import record
from rtp.run.child_test import request, result

TARGET = contract.Target(
    repository="pkg/t.py", commit="sha256:" + H, entry="f", framework="torch", version="2.14.1"
)


def suite(n: int = 2) -> contract.Vectors:
    """a suite of `n` cases of the spec of `contract_test`"""
    doc = vectors()
    cases = doc["cases"]
    assert isinstance(cases, list)
    return contract.Vectors.model_validate(
        {**doc, "specHash": hash.hash_of(spec()), "cases": cases * n}
    )


def run(raw: dict[str, Any], fmt: str = "binary64") -> record.Run:
    return record.record(spec(), suite(), TARGET, raw, fmt, {"x": "a", "y": "b"})


def outputs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, function: str, **over: object
) -> list[record.Output]:
    """what the child gave for one target function, as the run records it"""
    r = run(result(monkeypatch, request(tmp_path, function, **over), []))
    assert r.outputs is not None
    assert r.reason is None
    return r.outputs


def test_each_output_is_recorded_as_the_exact_rational_of_its_float(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    one, two = outputs(tmp_path, monkeypatch, "f")
    s = str(Fraction(0.1 + 0.2))
    assert s == "1351079888211149/4503599627370496"  # not 3/10: the float the code computed
    assert one == record.Output(value=contract.Tensor(shape=[], data=[s]))
    assert two == record.Output(value=contract.Tensor(shape=[2], data=["1", "-5/4"]))
    r = run({"outputs": [{"shape": [], "data": [s]}] * 2}, "binary32")
    assert r.format == "binary32"
    assert (r.specHash, r.vectorsHash) == (hash.hash_of(spec()), hash.hash_of(suite()))
    assert r.ports == {"x": "a", "y": "b"}
    assert r.target == TARGET


def test_a_non_finite_output_is_recorded_without_a_number(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    one, _ = outputs(tmp_path, monkeypatch, "odd")
    assert one == record.Output(notFinite="entry 1 is inf")  # the first that is not finite
    assert one.model_dump(mode="json") == {"notFinite": "entry 1 is inf"}
    with pytest.raises(ValidationError):  # a float is no entry of a run
        run({"outputs": [{"shape": [], "data": [0.5]}] * 2})


def test_a_case_whose_target_raises_records_the_reason(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert outputs(tmp_path, monkeypatch, "bad") == [record.Output(reason="ValueError: no")] * 2
    missing = outputs(tmp_path, monkeypatch, "f", ports={"x": "a", "z": "b"})
    assert missing == [record.Output(reason="KeyError: 'z'")] * 2  # a port the case lacks
    shapeless = outputs(tmp_path, monkeypatch, "f", ports={"x": "a", "y": "c"})
    assert shapeless[0].reason is not None
    assert shapeless[0].reason.startswith("TypeError:")  # a parameter the function lacks


def test_a_target_that_cannot_load_records_the_reason_once(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    for function, file, why in (
        ("g", "t.py", "AttributeError: module 'target' has no attribute 'g'"),
        ("f", "t.txt", "ImportError: no module at"),
    ):
        req = request(tmp_path, function)
        req["file"] = str(tmp_path / "pkg" / file)
        (tmp_path / "pkg" / file).write_text("def f(a, b):\n    return a\n", encoding="utf-8")
        r = run(result(monkeypatch, req, []))
        assert r.outputs is None
        assert r.reason is not None
        assert r.reason.startswith(why)


def test_a_run_record_is_named_by_its_hash_under_captures(tmp_path: Path) -> None:
    r = run({"outputs": [{"shape": [], "data": ["1/2"]}, {"reason": "ValueError: no"}]})
    p = record.write(tmp_path, r)
    assert p == tmp_path / "captures" / f"run.{hash.hash_of(r)}.json"
    assert p.read_bytes() == (hash.canonical(r.model_dump(mode="json")) + "\n").encode()
    assert record.Run.model_validate_json(p.read_text(encoding="utf-8")) == r
    assert record.write(tmp_path, r) == p  # again: the same name, the same bytes


def test_a_run_refuses_what_its_rules_refuse() -> None:
    other = contract.Vectors.model_validate({**vectors(), "specHash": H})
    with pytest.raises(ValueError, match="another spec"):
        record.record(spec(), other, TARGET, {"reason": "r"}, "binary64", {})
    with pytest.raises(ValueError, match="1 outputs for 2 cases"):
        run({"outputs": [{"reason": "r"}]})
    with pytest.raises(ValidationError):
        run({"reason": "r"}, "exact")
    r = run({"reason": "r"})
    neither_or_both: list[dict[str, Any]] = [{"reason": None}, {"outputs": []}]
    for over in neither_or_both:
        with pytest.raises(ValidationError):
            record.Run.model_validate({**r.model_dump(mode="json"), **over})
    for bad in ({}, {"reason": "r", "notFinite": "entry 0 is nan"}):
        with pytest.raises(ValidationError):
            record.Output.model_validate(bad)
