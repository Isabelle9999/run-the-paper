"""The benchmark: frozen cases with the verdicts expected of them, pinned by a manifest.

A case names one target of `rtp conform` with its options and what the verdicts of a fresh run
are expected to say: the outcome, the clause a white structural verdict is localized at, and the
assignments a variant matches. Every case file is its canonical text and one newline, and the
manifest pins each file by the digest of that text without its final newline, the digest
`rtp_conform` takes of a record, so a case is changed only with the manifest written again.
"""

import json
import re
from pathlib import Path
from typing import Annotated, Literal, Self

from pydantic import Field, model_validator

from rtp import contract, hash, migrate

CASES = "benchmark/cases"
MANIFEST = "benchmark/manifest.json"


class Case(contract.Base):
    """One target of `rtp conform` and the verdicts a run of it is expected to print."""

    schemaVersion: contract.Version
    spec: contract.SpecId
    target: str
    commit: str
    mode: Literal["white", "black"]
    format: Literal["binary32", "binary64"]
    ports: dict[contract.Name, str]
    lower: list[Literal["log_softmax"]]
    outcome: contract.Outcome
    clause: contract.ClauseId | None
    assignments: list[contract.ByVariant]
    source: Annotated[str, Field(pattern=r"^(reference|mutant|scicoqa:[0-9a-f]{8})$")]

    @model_validator(mode="after")
    def expects_what_a_verdict_says(self) -> Self:
        localized = self.outcome == "structural" and self.mode == "white"
        if (self.clause is not None) != localized:
            raise ValueError("a case names a clause exactly when it is white and structural")
        if self.outcome != "variant" and self.assignments:
            raise ValueError("only a variant case names assignments")
        if self.outcome == "variant" and not all(self.assignments or [{}]):
            raise ValueError("a variant case names every assignment it expects, none empty")
        seen = [hash.canonical(a) for a in self.assignments]
        if len(set(seen)) != len(seen):
            raise ValueError("an assignment repeats")
        ids = [k for a in self.assignments for k in a] + ([self.clause] if self.clause else [])
        if not all(i.startswith(self.spec + ":") for i in ids):
            raise ValueError(f"a clause or a variant is not of {self.spec}")
        if self.mode == "black" and self.lower:
            raise ValueError("a black case runs the code, so it lowers nothing")
        return self


def text(c: Case) -> str:
    """a case's canonical text and one newline, the only text a case file holds"""
    return hash.canonical(c.model_dump(mode="json")) + "\n"


def digest(t: str) -> str:
    """the digest of a file's text without its final newline"""
    return hash.sha256(t.removesuffix("\n"))


def read(p: Path) -> Case | str:
    """the case a file holds, or why it holds none"""
    try:
        t = p.read_text(encoding="utf-8")
        c = migrate.load(t, Case)
        canon = text(c)
    except (ValueError, TypeError) as x:
        return f"{p.name} is no case: {' '.join(str(x).split())}"
    if t != canon:
        return f"{p.name} is not its case's canonical text and one newline"
    return c


def pins(root: Path) -> dict[str, str] | str:
    """the digest the manifest pins per case file, or why it pins none"""
    try:
        t = (root / MANIFEST).read_text(encoding="utf-8")
    except OSError:
        return f"{MANIFEST} is missing"
    try:
        doc = json.loads(t, object_pairs_hook=migrate.unique)
        canon = hash.canonical(doc) + "\n"
    except (ValueError, TypeError) as x:
        return f"{MANIFEST} is no JSON with a canonical form: {x}"
    if not isinstance(doc, dict) or not all(
        isinstance(d, str) and re.fullmatch(r"[0-9a-f]{64}", d) for d in doc.values()
    ):
        return f"{MANIFEST} is no object of case file names to digests"
    if t != canon:
        return f"{MANIFEST} is not the canonical text rtp bench --freeze writes"
    return doc


def frozen(root: Path) -> tuple[dict[str, Case], list[str]]:
    """Every case by its file name, and every problem of the cases and the manifest."""
    cases: dict[str, Case] = {}
    problems: list[str] = []
    files = sorted((root / CASES).glob("*.json"))
    for p in files:
        c = read(p)
        if isinstance(c, str):
            problems.append(f"case: {c}")
        else:
            cases[p.name] = c
    pinned = pins(root)
    if isinstance(pinned, str):
        return cases, [*problems, f"manifest: {pinned}"]
    for p in files:
        d = digest(p.read_bytes().decode("utf-8", "replace"))
        if p.name not in pinned:
            problems.append(f"manifest: {MANIFEST} names no case {p.name}")
        elif pinned[p.name] != d:
            problems.append(f"manifest: {p.name} is {d}, the manifest pins {pinned[p.name]}")
    gone = sorted(set(pinned) - {p.name for p in files})
    return cases, problems + [f"manifest: {n} names no case file under {CASES}" for n in gone]


def manifest(root: Path) -> str:
    """The manifest of every case file, its canonical text and one newline; a file that is not
    a canonical case raises `ValueError` naming it."""
    cases = {p.name: read(p) for p in sorted((root / CASES).glob("*.json"))}
    bad = [c for c in cases.values() if isinstance(c, str)]
    if bad:
        raise ValueError(bad[0])
    pinned = {n: digest(text(c)) for n, c in cases.items() if isinstance(c, Case)}
    return hash.canonical(pinned) + "\n"


def summary(outcome: str, clause: str | None, assignment: dict[str, str]) -> str:
    """what one verdict says, in the one spelling expected and observed share"""
    at = ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in sorted(assignment.items()))
    return " ".join(s for s in (outcome, clause or "", at) if s)


def expected(c: Case) -> list[str]:
    """the verdicts a case expects, one summary each"""
    return [summary(c.outcome, c.clause, a) for a in c.assignments or [{}]]


def observed(c: Case, verdicts: list[contract.Verdict] | str) -> list[str]:
    """the verdicts a run printed, one summary each, or the step that failed"""
    if isinstance(verdicts, str):
        return [f"failed: {(verdicts.splitlines() or [''])[0]}"]
    out = []
    for v in verdicts:
        at = v.localization.clause if v.localization else None
        s = summary(v.outcome, at, v.assignment or {})
        s += f" mode {v.mode}" if v.mode != c.mode else ""
        s += f" target {v.target.commit}" if v.target.commit != c.commit else ""
        out.append(s)
    return out


def matches(c: Case, verdicts: list[contract.Verdict] | str) -> bool:
    """whether a run printed the verdicts a case expects, in any order"""
    return sorted(expected(c)) == sorted(observed(c, verdicts))
