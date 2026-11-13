"""The verdict store: the gates one spec runs, the hint of a finding code, and a run's report.

A gate run is evidence like the artifacts it judges, so it is written the same way: the report
names every file the gates judge, the top-level files, the store's verdicts and the captures and
run records, by the hash of what that file holds, and is itself
named by the hash of that list, so a run over an edited artifact lands under another name instead
of over the earlier one. The report is no entry of `contract.MODELS`: it carries no number of the
method and no verdict about an implementation, only what a mechanical check read and found.
"""

import hashlib
from collections.abc import Callable
from pathlib import Path

from rtp import contract, hash
from rtp.gates import binding, bundle, conformance, corpus, provenance, schema, structure, vectors
from rtp.gates.bundle import Finding

Gate = Callable[[bundle.Bundle], list[Finding]]

GATES: tuple[Gate, ...] = (
    schema.gate,
    structure.gate,
    provenance.gate,
    binding.gate,
    vectors.gate,
    conformance.gate,
)
HINTS = (
    schema.HINTS
    | structure.HINTS
    | provenance.HINTS
    | binding.HINTS
    | vectors.HINTS
    | conformance.HINTS
    | corpus.HINTS
)
STORE = bundle.STORE  # a spec's runs; the conformance checker writes its verdicts beside them


class Found(contract.Base):
    """One finding as a report holds it: the gate's three fields and the hint of its code."""

    code: str
    path: str
    message: str
    hint: str


class Report(contract.Base):
    """One run of the gates over one spec's folder: what it judged, by hash, and what it found."""

    schemaVersion: contract.Version
    id: contract.SpecId
    specHash: contract.Hex64 | None
    inputsHash: contract.Hex64
    judged: dict[str, contract.Hex64]
    findings: list[Found]


def hint(code: str) -> str:
    """The repair hint of one finding code; every code of every gate above has one."""
    return HINTS[code]


def files(folder: Path) -> dict[str, str]:
    """Every file the gates judge, by its name relative to the spec's folder and the SHA-256 of
    the bytes it holds: the top-level files, the store's verdicts and every file of `captures/`.
    """
    found = sorted(folder.glob("*")) + sorted(folder.glob(f"{STORE}/verdict.*.json"))
    return {
        p.relative_to(folder).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in found + sorted((folder / bundle.CAPTURES).glob("*"))
        if p.is_file()  # a subfolder is judged by no gate, and a report does not judge itself
    }


def report(b: bundle.Bundle, findings: list[Finding]) -> Report:
    """The report of one run: the spec judged, the files read, and the findings with their hints."""
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    judged = files(b.folder)
    return Report(
        schemaVersion=contract.SCHEMA_VERSION,
        id=b.id,
        specHash=binding.content(b.docs[specs[0]]) if len(specs) == 1 else None,
        inputsHash=hash.sha256(hash.canonical(judged)),
        judged=judged,
        findings=[
            Found(code=f.code, path=f.path, message=f.message, hint=hint(f.code)) for f in findings
        ],
    )


def write(b: bundle.Bundle, findings: list[Finding]) -> Path:
    """One run's report, under `artifacts/<name>/verdicts/gate.<inputs hash>.json`.

    The spec's earlier report is removed, the way the exporter removes its earlier artifact; every
    other file of that folder is left alone.
    """
    r = report(b, findings)
    folder = b.folder / STORE
    folder.mkdir(parents=True, exist_ok=True)
    for old in folder.glob("gate.*.json"):
        old.unlink()
    path = folder / f"gate.{r.inputsHash}.json"
    text = hash.canonical(r.model_dump(mode="json")) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return path
