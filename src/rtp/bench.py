"""The benchmark: frozen cases with the verdicts expected of them, pinned by a manifest.

A case names one target of `rtp conform` with its options and what the verdicts of a fresh run
are expected to say: the outcome, the clause and the node a white structural verdict is localized
at, the assignments a variant matches, the reason an unsupported verdict names and each judged
verdict's tolerance, the node, the reason and the tolerances pinned from schema 1.5.0 on, and
beside the node the clauses a verdict names as alternatives, none where it names none; a black
case is never structural, since the conformance gate refuses every black structural verdict. A
case may name an assignment it is judged at (`at`, from schema 1.6.0), which `rtp bench` passes
as `rtp conform --at` would, and every verdict must name the same. The
case model is `contract.BenchCase`. Every case file is
its canonical text and one newline, and the manifest pins each file by the digest of that text
without its final newline, the digest `rtp_conform` takes of a record, so a case is changed
only with the manifest written again.

`scicoqa` imports the executable subset of the public discrepancy dataset: the rows whose human
finding is a computable change of a method a spec states, each with a curated entry point and
expectation, written as cases; every other row with the reasons it is none.
"""

import hashlib
import json
import re
from pathlib import Path
from typing import Any

from rtp import contract, hash, migrate

CASES = "benchmark/cases"
MANIFEST = "benchmark/manifest.json"
CURATED = "benchmark/import/scicoqa.json"
FIELDS = (
    "discrepancy_id",
    "paper_url",
    "paper_url_versioned",
    "code_url",
    "code_url_versioned",
    "discrepancy_type",
    "discrepancy_category",
)  # the human fields; the model-written ones are never read
KINDS = ("Difference", "Code Omission")  # the types a spec can judge
COMPUTED = ("Algorithm", "Loss", "Model")  # the method's computation
KEYS = {
    "spec",
    "entry",
    "mode",
    "format",
    "ports",
    "lower",
    "outcome",
    "clause",
    "node",
    "assignments",
    "tolerances",
}
ID = r"[0-9a-f]{8}"
Row = dict[str, str | None]


def text(c: contract.BenchCase) -> str:
    """a case's canonical text and one newline, the only text a case file holds"""
    return hash.canonical(c.model_dump(mode="json")) + "\n"


def digest(t: str) -> str:
    """the digest of a file's text without its final newline"""
    return hash.sha256(t.removesuffix("\n"))


def read(p: Path) -> contract.BenchCase | str:
    """the case a file holds, or why it holds none"""
    try:
        t = p.read_text(encoding="utf-8")
        c = migrate.load(t, contract.BenchCase)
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


def frozen(root: Path) -> tuple[dict[str, contract.BenchCase], list[str]]:
    """Every case by its file name, and every problem of the cases and the manifest."""
    cases: dict[str, contract.BenchCase] = {}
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
    pinned = {n: digest(text(c)) for n, c in cases.items() if isinstance(c, contract.BenchCase)}
    return hash.canonical(pinned) + "\n"


def summary(
    outcome: str,
    clause: str | None,
    assignment: dict[str, str],
    reason: str | None = None,
    node: int | None = None,
    tolerance: contract.Tolerance | None = None,
    reading: dict[str, str] | None = None,
    alts: list[str] | None = None,
) -> str:
    """what one verdict says, in the one spelling expected and observed share; a tolerance in
    its canonical form, the assignment judged at after `at`, and each alternative after the
    clause and `or`, as `rtp conform` prints it"""
    clause = (clause or "") + "".join(f" or {a}" for a in alts or [])
    at = ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in sorted(assignment.items()))
    where = "" if node is None else f"node {node}"
    tol = "" if tolerance is None else hash.canonical(tolerance.model_dump(mode="json"))
    on = ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in sorted((reading or {}).items()))
    s = " ".join(s for s in (outcome, clause, where, at, tol, f"at {on}" if on else "") if s)
    return s if reason is None else f"{s}: {reason}"


def expected(c: contract.BenchCase) -> list[str]:
    """the verdicts a case expects, one summary each, each with its tolerance where the case
    pins them"""
    tols: list[contract.Tolerance | None] = [*(c.tolerances or [])]
    tols = tols or [None] * len(c.assignments or [{}])
    return [
        summary(c.outcome, c.clause, a, c.reason, c.node, t, c.at, c.alternatives)
        for a, t in zip(c.assignments or [{}], tols, strict=True)
    ]


def observed(c: contract.BenchCase, verdicts: list[contract.Verdict] | str) -> list[str]:
    """the verdicts a run printed, one summary each, with a verdict's reason, node with its
    alternatives and tolerance where the case pins them, or the step that failed"""
    if isinstance(verdicts, str):
        return [f"failed: {(verdicts.splitlines() or [''])[0]}"]
    out = []
    for v in verdicts:
        at = v.localization.clause if v.localization else None
        why = v.reason if c.reason is not None else None
        node = v.localization.node if v.localization and c.node is not None else None
        alts = v.localization.alternatives if v.localization and c.node is not None else None
        tol = v.tolerance if c.tolerances is not None else None
        s = summary(v.outcome, at, v.assignment or {}, why, node, tol, v.at, alts)
        s += f" mode {v.mode}" if v.mode != c.mode else ""
        s += f" target {v.target.commit}" if v.target.commit != c.commit else ""
        out.append(s)
    return out


def matches(c: contract.BenchCase, verdicts: list[contract.Verdict] | str) -> bool:
    """whether a run printed the verdicts a case expects, in any order"""
    return sorted(expected(c)) == sorted(observed(c, verdicts))


def paper(url: str | None) -> str | None:
    """a paper as it is compared: its arXiv identifier, or its url without the scheme"""
    if url is None:
        return None
    m = re.fullmatch(r"https?://arxiv\.org/(?:abs|pdf)/(.+?)(?:v\d+)?(?:\.pdf)?", url)
    return f"arxiv:{m[1]}" if m else re.sub(r"^[a-z][a-z0-9+.-]*://", "", url)


def cites(e: contract.SpecEntry, r: Row) -> bool:
    """whether a spec cites a row's paper, at either of the row's urls"""
    at = {paper(r["paper_url"]), paper(r["paper_url_versioned"])} - {None}
    return bool(at & {paper(p.url) for p in e.papers})


def pinned(r: Row) -> str:
    """the full commit a row's code is pinned at, or nothing"""
    code, at = r["code_url"], r["code_url_versioned"]
    if code is None or at is None:
        return ""
    m = re.fullmatch(re.escape(code) + "/tree/([0-9a-f]{40})", at)
    return m[1] if m else ""


def reasons(r: Row, entries: list[contract.SpecEntry], curated: dict[str, Any]) -> list[str]:
    """every reason a row is no case of the subset, in a fixed order; none when it is one; a
    type outside `KINDS` or a category outside `COMPUTED` is one, with its own words where the
    real file holds it"""
    kind, cat = r["discrepancy_type"], r["discrepancy_category"]
    c = curated.get(str(r["discrepancy_id"]))
    spec = next((e for e in entries if c and e.id == c["spec"]), None)
    kinds: dict[str | None, str] = {
        None: "no discrepancy type",
        "Paper Omission": "Paper Omission: the paper does not state what the code computes,"
        " so no clause can",
    }
    cats: dict[str | None, str] = {
        None: "no category",
        **{
            k: f"{k}: not a change of the method's computation"
            for k in ("Data", "Evaluation", "Training")
        },
    }
    return [
        why
        for bad, why in [
            (
                not any(cites(e, r) for e in entries),
                "its paper is no paper of a spec in specs.json",
            ),
            (
                kind not in KINDS,
                kinds.get(kind, f"type {kind} is not one a spec can judge"),
            ),
            (
                cat not in COMPUTED,
                cats.get(cat, f"category {cat} is not the method's computation"),
            ),
            (not pinned(r), "its code is not pinned at a full commit"),
            (c is None, "no curated entry point and expectation"),
            (
                c is not None and not (spec and cites(spec, r)),
                "a curated spec that does not cite its paper",
            ),
        ]
        if bad
    ]


def row(line: str) -> Row | None:
    """the human fields of one dataset line, or none when the line is no row"""
    try:
        doc = json.loads(line, object_pairs_hook=migrate.unique)
    except ValueError:
        return None
    if not isinstance(doc, dict) or not all(
        k in doc and (doc[k] is None or isinstance(doc[k], str)) for k in FIELDS
    ):
        return None
    return {k: doc[k] for k in FIELDS} if re.fullmatch(ID, doc[FIELDS[0]] or "") else None


def curation(root: Path) -> dict[str, Any] | str:
    """the curated partial case per discrepancy id, or why there is none"""
    try:
        doc = json.loads(
            (root / CURATED).read_text(encoding="utf-8"), object_pairs_hook=migrate.unique
        )
    except (OSError, ValueError) as x:
        return f"{CURATED} is no JSON: {x}"
    if not isinstance(doc, dict) or not all(
        re.fullmatch(ID, k) and isinstance(v, dict) and set(v) == KEYS for k, v in doc.items()
    ):
        return f"{CURATED} is no object of discrepancy ids to partial cases of {sorted(KEYS)}"
    return doc


def made(r: Row, c: dict[str, Any]) -> contract.BenchCase | str:
    """the case of a row in the subset, or why its curated fields make none"""
    if c["outcome"] not in ("structural", "variant"):
        return f"a curated outcome {c['outcome']}: the ground truth is that the code departs"
    entry = c["entry"]
    if not isinstance(entry, str) or not re.fullmatch(r"[A-Za-z_][\w.]*:[A-Za-z_]\w*", entry):
        return "a curated entry is no <module>:<function>"
    at = pinned(r)
    doc = {k: v for k, v in c.items() if k != "entry"}
    try:
        return contract.BenchCase.model_validate(
            {
                **doc,
                "schemaVersion": contract.SCHEMA_VERSION,
                "target": f"{r['code_url']}@{at}::{entry}",
                "commit": at,
                "source": f"scicoqa:{r['discrepancy_id']}",
            }
        )
    except ValueError as x:
        return f"no case: {' '.join(str(x).split())}"


def scicoqa(root: Path, dataset: Path) -> tuple[int, list[str]]:
    """The import of the dataset's executable subset into the cases under `root`, and its record.

    One line per row, excluded with its reasons or included as its case file, then the subset's
    size and the dataset's digest. A case or manifest problem of the frozen cases, a line that is
    no row, a curated case refused or a frozen case whose text differs exits 1 and writes nothing;
    a case written adds its pin to the manifest and changes no other.
    """
    _, problems = frozen(root)
    held = pins(root)
    if problems or isinstance(held, str):  # a manifest pins nothing only with a problem
        return 1, problems
    try:
        data = dataset.read_bytes()
        lines = data.decode("utf-8").removesuffix("\n").split("\n")
    except (OSError, ValueError) as x:
        return 1, [f"{dataset.name} cannot be read: {x}"]
    cur = curation(root)
    if isinstance(cur, str):
        return 1, [cur]
    entries = contract.specs((root / "specs.json").read_text(encoding="utf-8"))
    rows: dict[str, Row] = {}
    for n, line in enumerate(lines, 1):
        r = row(line)
        if r is None or str(r["discrepancy_id"]) in rows:
            return 1, [f"{dataset.name} line {n} is no row of the dataset with an id of its own"]
        rows[str(r["discrepancy_id"])] = r
    out: list[str] = []
    new: dict[Path, str] = {}
    kept = refused = 0
    for i, r in rows.items():
        why = reasons(r, entries, cur)
        if why:
            out.append(f"{i} excluded: {'; '.join(why)}")
            continue
        name = f"{CASES}/scicoqa-{i}.json"
        p = root / name
        c = made(r, cur[i])
        if isinstance(c, str):
            why = [c]
        elif p.exists() and p.read_bytes() != text(c).encode("utf-8"):
            why = [f"{name} holds other text, and a frozen case is not overwritten"]
        else:
            out.append(f"{i} included: {name}")
            new |= {} if p.exists() else {p: text(c)}
            kept += 1
            continue
        out.append(f"{i} refused: {why[0]}")
        refused += 1
    sha = hashlib.sha256(data).hexdigest()
    out.append(f"subset {kept} of {len(rows)} rows, {dataset.name} sha256 {sha}")
    if refused:
        return 1, out
    if new:
        m = hash.canonical({**held, **{p.name: digest(t) for p, t in new.items()}}) + "\n"
        for p, t in new.items():
            p.write_text(t, encoding="utf-8", newline="\n")
        (root / MANIFEST).write_text(m, encoding="utf-8", newline="\n")
    return 0, out
