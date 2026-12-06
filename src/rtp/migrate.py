"""Schema versions and migrations: every reader goes through `load`.

`SCHEMA_VERSION` is semver. A reader accepts the current major and the one
before it; a document from the previous major is migrated through the chain
before validation. Migrations are code, in order, one per major bump. A minor bump only adds, so
its migration is none: a document of an earlier minor of the current major validates as written,
such as a white verdict of 1.2.0, which names no run beside its capture, or a benchmark case of
1.4.0, which pins no node and no tolerance.
"""

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

from rtp import contract

Migration = Callable[[dict[str, Any]], dict[str, Any]]

# (from major, to major, migration); empty until the first breaking change
MIGRATIONS: list[tuple[int, int, Migration]] = []


def major(version: str) -> int:
    head, _, _ = version.partition(".")
    if not head.isdigit():
        raise ValueError(f"not a semver version: {version!r}")
    return int(head)


def migrate(doc: dict[str, Any]) -> dict[str, Any]:
    """Bring a document to the current major, or raise when it is too old or too new."""
    current = major(contract.SCHEMA_VERSION)
    have = major(str(doc.get("schemaVersion", "")))
    if have == current:
        return doc
    if have == current - 1:
        for src, dst, step in MIGRATIONS:
            if src == have:
                doc = step(doc)
                doc["schemaVersion"] = f"{dst}.0.0"
                have = dst
        if have != current:
            raise ValueError(f"no migration from major {have} to {current}")
        return doc
    raise ValueError(f"schema major {have} is not readable by {contract.SCHEMA_VERSION}")


def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """An object whose keys repeat has no single reading: parsers keep the first or the last."""
    doc = dict(pairs)
    if len(doc) != len(pairs):
        raise ValueError("an object repeats a key")
    return doc


def load[M: contract.Base](source: str | Path, model: type[M]) -> M:
    """Parse one artifact from JSON text or a path, migrating a previous major first."""
    text = source.read_text(encoding="utf-8") if isinstance(source, Path) else source
    doc = json.loads(text, object_pairs_hook=unique)
    if not isinstance(doc, dict):
        raise TypeError("an artifact is a JSON object")
    return model.model_validate(migrate(doc))
