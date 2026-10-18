"""Property-based tests of the hash and the contract; left out of mutation runs for time."""

import json
import unicodedata
from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st
from pydantic import ValidationError

from rtp import contract, hash
from rtp.contract_test import CARD, vectors

settings.register_profile("check", deadline=None, derandomize=True, database=None)
settings.load_profile("check")  # same draws every run

SCALARS = st.none() | st.booleans() | st.integers(-hash.LIMIT, hash.LIMIT) | st.text()
SURROGATES = st.text(st.characters(categories=["Cs"]))  # st.text() never draws them
ANY_TEXT = st.builds(lambda a, b, c: a + b + c, st.text(), SURROGATES, st.text())
EDGE_INTS = st.integers(-hash.LIMIT - 1, hash.LIMIT + 1)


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


@given(ANY_TEXT)
def test_a_string_hashes_exactly_when_it_has_no_surrogate(s: str) -> None:
    if any(unicodedata.category(c) == "Cs" for c in s):
        with pytest.raises(ValueError, match="surrogate"):
            hash.canonical(s)
    else:
        assert json.loads(hash.canonical(s)) == s


@given(ANY_TEXT, EDGE_INTS)
def test_every_artifact_the_models_accept_hashes(text: str, n: int) -> None:
    gen = {"grid": text, "singular": [], "seed": n}
    docs: list[tuple[type[contract.Artifact], dict[str, object]]] = [
        (contract.Card, {**CARD, "summary": text, "variantNotes": {"rtp:g:v:a": text}}),
        (contract.Vectors, {**vectors(), "generator": gen}),
    ]
    for model, doc in docs:
        try:
            artifact = model.model_validate(doc)
        except ValidationError:
            continue
        assert len(hash.hash_of(artifact)) == 64
