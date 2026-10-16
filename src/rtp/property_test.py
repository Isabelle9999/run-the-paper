"""Property-based tests of the hash and the contract; left out of mutation runs for time."""

import json
from fractions import Fraction

import pytest
from hypothesis import given
from hypothesis import strategies as st
from pydantic import ValidationError

from rtp import contract, hash

SCALARS = st.none() | st.booleans() | st.integers(-hash.LIMIT, hash.LIMIT) | st.text()


def json_values(
    keys: st.SearchStrategy[str], leaves: st.SearchStrategy[object]
) -> st.SearchStrategy[object]:
    return st.recursive(
        leaves, lambda inner: st.lists(inner) | st.dictionaries(keys, inner), max_leaves=20
    )


def floats_in(value: object) -> bool:
    if isinstance(value, list):
        return any(floats_in(v) for v in value)
    if isinstance(value, dict):
        return any(floats_in(v) for v in value.values())
    return isinstance(value, float)


@given(json_values(st.text(), SCALARS))
def test_canonical_text_parses_back_to_the_value(value: object) -> None:
    assert json.loads(hash.canonical(value)) == value


@given(st.dictionaries(st.text(), SCALARS))
def test_canonical_text_ignores_insertion_order(d: dict[str, object]) -> None:
    assert hash.canonical(dict(reversed(list(d.items())))) == hash.canonical(d)


@given(json_values(st.text(st.characters(max_codepoint=127)), SCALARS))
def test_canonical_text_is_sorted_compact_json_when_keys_are_ascii(value: object) -> None:
    expected = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert hash.canonical(value) == expected


@given(json_values(st.text(), SCALARS | st.floats()))
def test_a_float_anywhere_is_refused(value: object) -> None:
    if floats_in(value):
        with pytest.raises(TypeError, match="floats"):
            hash.canonical(value)
    else:
        hash.canonical(value)


@given(st.fractions(), st.integers(2, 10**6))
def test_each_rational_has_exactly_one_spelling(f: Fraction, k: int) -> None:
    assert contract.Tensor(shape=[1], data=[str(f)]).data == [str(f)]
    with pytest.raises(ValidationError, match="lowest terms"):
        contract.Tensor(shape=[1], data=[f"{f.numerator * k}/{f.denominator * k}"])
