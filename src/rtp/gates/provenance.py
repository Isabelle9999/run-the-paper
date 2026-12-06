"""The provenance gate: what a spec claims about the kernel and about this repository holds here.

The exporter reads the axioms of the definition and of every theorem from the kernel, the module a
declaration lives in from the environment, and the version pins from three files of this
repository; in the artifact all four are only text. This gate judges that text: every record names
an axiom list and names no axiom beyond the kernel's three, a claimed property names its theorem,
the spec, the module and the declaration are the ones `specs.json` names, and the recorded
versions are the pins this repository holds, read from the same three files. A folder is found
from its entry's id, so without the first of those a document describing another spec would sit
in it unchallenged and a report would stamp it with this entry's id. Whether a named theorem
exists and which axioms it really used is the kernel's answer, which the `export` check re-reads
by exporting the spec again; this gate never runs Lean.
"""

import json
import tomllib
from pathlib import Path

from rtp import contract
from rtp.gates import bundle
from rtp.gates.bundle import Finding

ROOT = Path(__file__).resolve().parents[3]

HINTS = {
    "provenance/axioms": "list the axioms it used, the kernel's three, or state it instead",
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


def unlisted(doc: object) -> bool:
    """The record names no axiom list: no `axioms` key, or one holding anything but strings."""
    axioms = doc.get("axioms") if isinstance(doc, dict) else None
    return not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms)


def definition(spec: object, entry: contract.SpecEntry, path: str) -> list[Finding]:
    """The spec and the definition it names are the ones its entry in `specs.json` names.

    The id and the family identify the spec; a title or a paper that drifted from the entry is a
    difference about how the spec reads, which the `export` check catches by exporting it again.
    """
    lean = bundle.obj(spec, "lean")
    out = [Finding("provenance/axioms", path, f"the definition names {a}") for a in beyond(lean)]
    if unlisted(lean):
        out.append(Finding("provenance/axioms", path, "the definition names no axiom list"))
    named = (
        ("id", spec, entry.id),
        ("family", spec, entry.family),
        ("module", lean, entry.module),
        ("declaration", lean, entry.declaration),
    )
    for key, doc, held in named:
        says = bundle.txt(doc, key)
        if says != held:
            out.append(Finding("provenance/definition", path, f"the {key} is {says}, not {held}"))
    return out


def properties(spec: object, path: str) -> list[Finding]:
    """A proved or refuted property names its theorem and a list of the axioms it used."""
    out = []
    for p in bundle.lst(spec, "properties"):
        status = bundle.txt(p, "status")
        if status not in CLAIMED:
            continue
        i = bundle.txt(p, "id") or "a property"
        out += [
            Finding("provenance/axioms", path, f"{i} is {status} and names {a}") for a in beyond(p)
        ]
        if unlisted(p):
            out.append(
                Finding("provenance/axioms", path, f"{i} is {status} and names no axiom list")
            )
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
    if len(specs) != 1:  # the schema gate reports a folder without one spec
        return []
    spec, path = b.docs[specs[0]], bundle.at(b, specs[0])
    return definition(spec, b.entry, path) + properties(spec, path) + versions(spec, path)
