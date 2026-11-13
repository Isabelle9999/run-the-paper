"""The schema gate: a folder with one spec, every file in it naming a kind its model accepts.

This is the exporter's own reading of an artifact, re-done over the raw document: the text parses
to one object, the name says which model to read it with, and `migrate.load` is that model's
reader, so a schema major this version cannot read is a finding like any other.
"""

import json

from rtp import contract, hash, migrate
from rtp.gates import bundle
from rtp.gates.bundle import Finding

HINTS = {
    "schema/json": "write one JSON object per file, no key twice; regenerate it instead of editing",
    "schema/invalid": "the document is not what its model takes: export it again",
    "schema/kind": "name a document <kind>.<content hash>.json, or remove it",
    "schema/missing": "run `uv run rtp export <id>`: it writes the one spec of this folder",
}


def why(text: str) -> str:
    """What the parser says about a text that is not one JSON object."""
    try:
        doc = json.loads(text, object_pairs_hook=migrate.unique)
    except ValueError as x:
        return str(x)
    return f"a json {type(doc).__name__} is not an artifact"


def gate(b: bundle.Bundle) -> list[Finding]:
    folder = f"artifacts/{b.folder.name}"
    if not b.folder.is_dir():
        return [Finding("schema/missing", folder, f"{b.id} has no artifacts folder")]
    out = [
        Finding("schema/kind", bundle.at(b, name), "the name names no artifact kind")
        for name in b.unknown
    ]
    specs = [name for name in b.texts if bundle.kind(name) == "spec"]
    if len(specs) != 1:  # the other gates read the one spec of a folder, or none of it
        out.append(
            Finding("schema/missing", folder, f"{b.id} has {len(specs)} spec documents, not one")
        )
    for name in sorted(b.texts):
        if not isinstance(b.docs.get(name), dict):
            out.append(Finding("schema/json", bundle.at(b, name), why(b.texts[name])))
            continue
        try:  # latest.json too, which has no model
            hash.canonical(b.docs[name])
        except (TypeError, ValueError) as x:
            out.append(Finding("schema/invalid", bundle.at(b, name), str(x)))
            continue
        model = contract.MODELS.get(bundle.kind(name) or "")  # latest.json has no model
        if model is None:
            continue
        try:
            migrate.load(b.texts[name], model)
        except (ValueError, TypeError) as x:
            out.append(Finding("schema/invalid", bundle.at(b, name), str(x)))
    return out
