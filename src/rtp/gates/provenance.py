"""The provenance gate: what a spec claims about the kernel and about this repository holds here.

The exporter reads the axioms of the definition and of every theorem from the kernel, the module a
declaration lives in from the environment, and the version pins from three files of this
repository; in the artifact all four are only text. This gate reads those files again and
re-applies the rules the exporter applied, so a spec whose axioms, whose declaration or whose pins
no longer match the tree it was exported from is a finding instead of a claim nothing supports.
"""

import json
import tomllib
from pathlib import Path

from rtp import contract
from rtp.gates import bundle
from rtp.gates.bundle import Finding

ROOT = Path(__file__).resolve().parents[3]

HINTS = {
    "provenance/axioms": "prove it from the kernel's three axioms, or state the property instead",
    "provenance/proof": "name the lean theorem, or state the property instead of proving it",
    "provenance/definition": "export the spec again, or correct its entry in specs.json",
    "provenance/versions": "export the spec again, against the pins this repository holds",
}

CLAIMED = ("proved", "refuted")  # a status that claims a theorem and its axioms


def pins(root: Path) -> dict[str, str]:
    """The four pins of a repository: the toolchain, the two locked revisions, this version."""
    manifest = json.loads((root / "lean" / "lake-manifest.json").read_text(encoding="utf-8"))
    rev = {p["name"]: p["rev"] for p in manifest["packages"]}
    project = tomllib.loads((root / "pyproject.toml").read_text(encoding="utf-8"))
    return {
        "lean": (root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "torchlean": rev["TorchLean"],
        "floatlib": rev["floatlib"],
        "rtp": project["project"]["version"],
    }


def beyond(doc: object) -> list[str]:
    """The axioms a record names that are not the kernel's standard three."""
    return [a for a in bundle.lst(doc, "axioms") if isinstance(a, str) and a not in contract.AXIOMS]


def definition(spec: object, entry: contract.SpecEntry, path: str) -> list[Finding]:
    """The definition the spec names is the one its entry in `specs.json` names."""
    lean = bundle.obj(spec, "lean")
    out = [Finding("provenance/axioms", path, f"the definition names {a}") for a in beyond(lean)]
    for key, held in (("module", entry.module), ("declaration", entry.declaration)):
        says = bundle.txt(lean, key)
        if says != held:
            out.append(Finding("provenance/definition", path, f"the {key} is {says}, not {held}"))
    return out


def properties(spec: object, path: str) -> list[Finding]:
    """A proved or refuted property names its theorem and the axioms that theorem used."""
    out = []
    for p in bundle.lst(spec, "properties"):
        status = bundle.txt(p, "status")
        if status not in CLAIMED:
            continue
        i = bundle.txt(p, "id") or "a property"
        out += [
            Finding("provenance/axioms", path, f"{i} is {status} and names {a}") for a in beyond(p)
        ]
        if bundle.txt(p, "lean") is None:
            out.append(Finding("provenance/proof", path, f"{i} is {status} and names no theorem"))
    return out


def versions(spec: object, path: str) -> list[Finding]:
    """Every version the spec records is the pin this repository holds."""
    recorded = bundle.obj(spec, "versions")
    return [
        Finding(
            "provenance/versions",
            path,
            f"{key} is {bundle.txt(recorded, key)}, this repository pins {held}",
        )
        for key, held in pins(ROOT).items()
        if bundle.txt(recorded, key) != held
    ]


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    if len(specs) != 1:  # the schema and the binding gate judge a folder without one spec
        return []
    spec, path = b.docs[specs[0]], bundle.at(b, specs[0])
    return definition(spec, b.entry, path) + properties(spec, path) + versions(spec, path)
