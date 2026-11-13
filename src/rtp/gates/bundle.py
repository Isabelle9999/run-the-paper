"""The findings and the bundle every gate reads: one spec's artifacts folder, as it is on disk.

A bundle keeps each document twice, as the raw text its file holds and as the object that text
parses to; a text that is no JSON object has no entry in `docs`. Gates read the objects, never a
model, so a document the models refuse is still judged and a hand-edited artifact gets a located
finding instead of a validation traceback. The readers below take a key of a document of any
shape and give an object, a list or a string, so a missing field and a field of the wrong type
raise no exception and no finding of a rule that is not about them.
"""

import contextlib
import json
import re
from pathlib import Path
from typing import NamedTuple

from rtp import contract, migrate

LATEST = "latest.json"
NAMED = re.compile(r"(spec|vectors|verdict|card)\.[0-9a-f]{64}\.json")
STORE = "verdicts"  # a spec's runs: the gate's reports and the conformance checker's verdicts
STORED = re.compile(STORE + r"/verdict\.[0-9a-f]{64}\.json")
CAPTURES = "captures"  # the captures and run records a verdict judged


class Finding(NamedTuple):
    """One thing a gate found: its code, the file it is in, and what is wrong."""

    code: str
    path: str
    message: str


class Bundle(NamedTuple):
    """The documents of one spec, with the names of the top-level files that name no kind."""

    id: str
    entry: contract.SpecEntry
    folder: Path
    texts: dict[str, str]
    docs: dict[str, object]
    unknown: list[str]


def kind(name: str) -> str | None:
    """The kind a file name names: latest, spec, vectors, verdict, card, or none of them."""
    named = NAMED.fullmatch(name)
    if name == LATEST:
        return "latest"
    if STORED.fullmatch(name):
        return "verdict"
    return named.group(1) if named else None


def at(b: Bundle, name: str) -> str:
    """The repository-relative path of one file of a bundle's folder."""
    return f"artifacts/{b.folder.name}/{name}"


def load(root: Path, entry: contract.SpecEntry) -> Bundle:
    """The bundle of one spec: every top-level document of its folder and every verdict of its
    store, each keyed by its name relative to the folder. Other subfolders and the store's gate
    reports are ignored; any other file of the store is a name that names no kind.

    A folder that does not exist gives an empty bundle; a repeated key leaves the text without a
    document, since an object whose keys repeat has no single reading.
    """
    folder = root / "artifacts" / entry.id.removeprefix("rtp:")
    texts: dict[str, str] = {}
    docs: dict[str, object] = {}
    unknown: list[str] = []
    stored = [p for p in sorted((folder / STORE).glob("*")) if not p.name.startswith("gate.")]
    for p in sorted(folder.glob("*.json")) + stored:
        if not p.is_file():  # a folder named like a document
            continue
        name = p.relative_to(folder).as_posix()
        if kind(name) is None:
            unknown.append(name)
            continue
        with p.open(encoding="utf-8", newline="") as f:  # the file's own newlines survive
            texts[name] = f.read()
        with contextlib.suppress(ValueError):  # the schema gate reports what does not parse
            docs[name] = json.loads(texts[name], object_pairs_hook=migrate.unique)
    return Bundle(entry.id, entry, folder, texts, docs, unknown)


def obj(doc: object, key: str) -> dict[str, object]:
    """The object at a key, empty when the key is missing or holds anything else."""
    at_key = doc.get(key) if isinstance(doc, dict) else None
    return at_key if isinstance(at_key, dict) else {}


def lst(doc: object, key: str) -> list[object]:
    """The list at a key, empty when the key is missing or holds anything else."""
    at_key = doc.get(key) if isinstance(doc, dict) else None
    return at_key if isinstance(at_key, list) else []


def txt(doc: object, key: str) -> str | None:
    """The string at a key, none when the key is missing or holds anything else."""
    at_key = doc.get(key) if isinstance(doc, dict) else None
    return at_key if isinstance(at_key, str) else None
