"""Canonical JSON and SHA-256: the one content hash every artifact and client uses.

Canonical form: object keys, which are strings, sorted by UTF-16 code units,
no whitespace, strings escaped the way JSON.stringify does and free of
surrogate code points, integers within the I-JSON safe range +-(2^53 - 1),
which a reader that parses numbers as IEEE 754 doubles keeps exact, and no
floats at all. The same text comes out of every implementation that follows
these rules, so a hash computed by a client equals the one a producer stored.
"""

import hashlib
import json
from typing import Any

from pydantic import BaseModel

LIMIT = 2**53 - 1  # the I-JSON safe range


def canonical(value: Any) -> str:
    if value is None or isinstance(value, bool):
        return json.dumps(value)
    if isinstance(value, int):
        if abs(value) > LIMIT:
            raise ValueError(f"integer {value} is outside +-(2^53 - 1); store it as a string")
        return str(value)
    if isinstance(value, float):
        raise TypeError("floats have no canonical form; artifacts carry rationals as strings")
    if isinstance(value, str):
        if any(0xD800 <= ord(c) <= 0xDFFF for c in value):
            raise ValueError("a string holds a surrogate code point, which utf-8 cannot encode")
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, list | tuple):
        return "[" + ",".join(canonical(v) for v in value) + "]"
    if isinstance(value, dict):
        if not all(isinstance(k, str) for k in value):
            raise TypeError("object keys are strings")
        keys = sorted(value, key=lambda k: str(k).encode("utf-16-be", "surrogatepass"))
        return "{" + ",".join(canonical(k) + ":" + canonical(value[k]) for k in keys) + "}"
    raise TypeError(f"no canonical form for {type(value).__name__}")


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def hash_of(model: BaseModel) -> str:
    """The content hash of an artifact: SHA-256 of its canonical JSON."""
    return sha256(canonical(model.model_dump(mode="json")))
