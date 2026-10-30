import json
from pathlib import Path

import pytest

from rtp import contract, hash

FIXTURES = sorted((Path(__file__).resolve().parents[2] / "schema" / "fixtures").glob("*.json"))


@pytest.mark.parametrize("path", FIXTURES, ids=[p.stem for p in FIXTURES])
def test_fixture_digests_match_the_independent_oracle(path: Path) -> None:
    doc = json.loads(path.read_text(encoding="utf-8"))
    text = hash.canonical(doc["value"])
    assert text == doc["canonical"]
    assert hash.sha256(text) == doc["sha256"]


def test_keys_sort_by_utf16_code_units() -> None:
    # the astral smiley sorts before the hebrew letter: d83d < fb33 as code units
    keys = ["\ufb33", "\U0001f602", "\u20ac", "\r", "1", "\u0080", "\u00f6"]
    text = hash.canonical(dict.fromkeys(keys, 0))
    assert text == '{"\\r":0,"1":0,"\u0080":0,"\u00f6":0,"\u20ac":0,"\U0001f602":0,"\ufb33":0}'


def test_floats_and_big_integers_are_refused() -> None:
    with pytest.raises(TypeError, match="floats"):
        hash.canonical({"x": 0.5})
    for big in [2**53, -(2**53)]:
        with pytest.raises(ValueError, match="2\\^53 - 1"):
            hash.canonical([big])
    assert hash.canonical([2**53 - 1, -(2**53 - 1)]) == "[9007199254740991,-9007199254740991]"


def test_unknown_types_are_refused() -> None:
    with pytest.raises(TypeError, match="no canonical form"):
        hash.canonical({"x": object()})


def test_object_keys_are_strings() -> None:
    with pytest.raises(TypeError, match="keys are strings"):
        hash.canonical({1: 0, "1": 1})


def test_strings_escape_like_json_stringify() -> None:
    assert hash.canonical('a"b\\c\n\t\u0001/<>\u2028') == '"a\\"b\\\\c\\n\\t\\u0001/<>\u2028"'


def test_surrogate_code_points_are_refused_and_their_neighbours_kept() -> None:
    for lone in [chr(0xD800), chr(0xDFFF), chr(0xD83D) + chr(0xDE02)]:
        with pytest.raises(ValueError, match="surrogate code point"):
            hash.canonical("a" + lone)
        with pytest.raises(ValueError, match="surrogate code point"):
            hash.canonical({lone: 0})
    for edge in [chr(0xD7FF), chr(0xE000), json.loads(json.dumps(chr(0x1F602)))]:
        assert hash.canonical(edge) == '"' + edge + '"'


def test_scalars_and_nesting() -> None:
    assert hash.canonical(None) == "null"
    assert hash.canonical(True) == "true"
    assert hash.canonical((1, [2, {"b": 1, "a": 2}])) == '[1,[2,{"a":2,"b":1}]]'


def test_hash_of_a_model_is_the_hash_of_its_canonical_dump() -> None:
    doc = json.loads((FIXTURES[0].parent / "minimal.json").read_text(encoding="utf-8"))
    spec = contract.Spec.model_validate(doc["value"])
    assert hash.hash_of(spec) == doc["sha256"]
