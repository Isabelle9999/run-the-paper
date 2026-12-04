"""The structure gate: the parts of a spec belong to it, resolve, and are reachable from it.

The rules the elaborator applies to a clause before it records it (a locator, a quote of the
paper, the variant an open reading chooses, the one definition a delegated clause names) are
re-expressed here over the raw documents, and
extended to what the other documents say about a spec: an assignment names declared variants and
one of their options, a suite one option for every declared variant, a verdict localizes at a
clause the spec has, and a card's prose carries no number and no reference the spec cannot
resolve. One rule is about the spec as a whole rather than its parts: a spec declares at least one
clause, since an export that traces nothing to a paper satisfies every other rule here vacuously.
"""

import re
import unicodedata

from rtp import contract, hash
from rtp.gates import bundle
from rtp.gates.bundle import Finding

HINTS = {
    "structure/empty": "declare with rtp_clause what the definition takes from the paper",
    "structure/id": "every part id is <spec id>:... and names one part",
    "structure/variant": "declare the variant in the spec, or name a declared one",
    "structure/orphan": "name the variant in the clause it decides, or drop the variant",
    "structure/option": "assign every variant one of its options, and default to one of them",
    "structure/source": "give the clause a locator, and quote the paper where the paper states it",
    "structure/evidence": (
        "an open reading names its variant; an unresolved clause has no lean; "
        "a delegated one names its lean and no variant"
    ),
    "structure/reference": "point at a part the spec declares, or export the spec again",
    "structure/prose": "a number or a reference belongs in a {clause:...} template, not in prose",
}

EMPTY = hash.sha256("")  # the quote hash of a clause that quotes nothing
QUOTING = ("paper_supported", "ambiguous")
CHOOSING = ("ambiguous", "inferred")


def part_ids(spec: object, key: str) -> list[str]:
    """The ids of one list of parts, a part without a string id skipped."""
    return [i for p in bundle.lst(spec, key) if (i := bundle.txt(p, "id")) is not None]


def options(spec: object) -> dict[str, list[str]]:
    """The options of every declared variant, by variant id."""
    out = {}
    for v in bundle.lst(spec, "variants"):
        i = bundle.txt(v, "id")
        if i is not None:
            out[i] = [o for o in bundle.lst(v, "options") if isinstance(o, str)]
    return out


def named(clause: object) -> list[str]:
    """The variants one clause names."""
    return [v for v in bundle.lst(clause, "variants") if isinstance(v, str)]


def ids(spec: object, path: str) -> list[Finding]:
    """Every part id belongs to the spec and names one part."""
    spec_id = bundle.txt(spec, "id")
    parts = [i for key in ("variants", "clauses", "properties") for i in part_ids(spec, key)]
    out = [
        Finding("structure/id", path, f"{i} does not belong to {spec_id}")
        for i in parts
        if spec_id is not None and not i.startswith(spec_id + ":")
    ]
    return out + [
        Finding("structure/id", path, f"{i} names more than one part")
        for i in sorted({i for i in parts if parts.count(i) > 1})
    ]


def clauses(spec: object, path: str) -> list[Finding]:
    """Every clause names declared variants, a locator, a quote and the variant it decides."""
    out = []
    declared = options(spec)
    for c in bundle.lst(spec, "clauses"):
        i = bundle.txt(c, "id") or "a clause"
        out += [
            Finding("structure/variant", path, f"{i} names {v}, which is not declared")
            for v in named(c)
            if v not in declared
        ]
        evidence = bundle.txt(c, "evidence")
        source = bundle.obj(c, "source")
        locator = bundle.txt(source, "locator")
        if evidence in CHOOSING and not named(c):
            out.append(
                Finding("structure/evidence", path, f"{i} is {evidence} and names no variant")
            )
        if evidence == "unresolved" and bundle.txt(c, "lean") is not None:
            out.append(
                Finding("structure/evidence", path, f"{i} is unresolved and has a lean term")
            )
        if evidence == "delegated" and bundle.txt(c, "lean") is None:
            out.append(
                Finding("structure/evidence", path, f"{i} is delegated and has no lean term")
            )
        if evidence == "delegated" and named(c):
            out.append(Finding("structure/evidence", path, f"{i} is delegated and names a variant"))
        if locator is not None and not locator.strip():
            out.append(Finding("structure/source", path, f"{i} has an empty locator"))
        if evidence in QUOTING and bundle.txt(source, "quoteHash") == EMPTY:
            out.append(Finding("structure/source", path, f"{i} is {evidence} and quotes nothing"))
    return out


def orphans(spec: object, path: str) -> list[Finding]:
    """Every declared variant is named by a clause or by a property's statement.

    A statement names a variant by its whole id, so no short name of a pretty-printed term
    passes for a mention.
    """
    said = " ".join(bundle.txt(p, "statement") or "" for p in bundle.lst(spec, "properties"))
    used = {v for c in bundle.lst(spec, "clauses") for v in named(c)}
    return [
        Finding("structure/orphan", path, f"{v} is named by no clause and no property")
        for v in options(spec)
        if v not in used and not re.search(re.escape(v) + r"(?![A-Za-z0-9])", said)
    ]


def defaults(spec: object, path: str) -> list[Finding]:
    """Every variant's default is one of its options."""
    declared = options(spec)
    return [
        Finding("structure/option", path, f"{i} defaults to {bundle.txt(v, 'default')}")
        for v in bundle.lst(spec, "variants")
        if (i := bundle.txt(v, "id")) is not None
        and bundle.txt(v, "default") is not None
        and bundle.txt(v, "default") not in declared[i]
    ]


def assignment(doc: object, spec: object, path: str, every: bool) -> list[Finding]:
    """An assignment names declared variants and one of each variant's options.

    A vector suite pins every declared variant: its expected enclosures are the values of one
    reading, so a variant it leaves open is a number no reading of the spec determines.
    """
    out = []
    declared = options(spec)
    assigned = bundle.obj(doc, "assignment")
    for v, value in assigned.items():
        if v not in declared:
            out.append(Finding("structure/variant", path, f"{v} is assigned and is not declared"))
        elif isinstance(value, str) and value not in declared[v]:
            out.append(Finding("structure/option", path, f"{v} is assigned {value}"))
    return out + [
        Finding("structure/option", path, f"{v} is declared and is not assigned")
        for v in declared
        if every and v not in assigned
    ]


def prose(doc: object, spec: object, path: str) -> list[Finding]:
    """A card points at parts the spec declares and keeps numbers out of its prose."""
    notes = bundle.obj(doc, "variantNotes")
    known = {
        "variant": set(options(spec)),
        "clause": set(part_ids(spec, "clauses")),
        "prop": set(part_ids(spec, "properties")),
    }
    out = [
        Finding("structure/reference", path, f"{v} has a note and is not declared")
        for v in notes
        if v not in known["variant"]
    ]
    texts = [bundle.txt(doc, "summary"), bundle.txt(doc, "readingGuide")]
    texts += [v for v in notes.values() if isinstance(v, str)]
    for text in [t for t in texts if t is not None]:
        out += [
            Finding("structure/reference", path, f"the prose names {m.group(1).partition(':')[2]}")
            for m in re.finditer(contract.TEMPLATE, text)
            if m.group(1).partition(":")[2] not in known[m.group(1).partition(":")[0]]
        ]
        rest = re.sub(contract.TEMPLATE, "", text)
        if re.search(r"\{(clause|variant|prop):", rest):
            out.append(Finding("structure/prose", path, "a template is malformed"))
        if any(unicodedata.category(ch).startswith("N") for ch in rest):
            out.append(Finding("structure/prose", path, "the prose holds a number"))
    return out


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    if len(specs) != 1:  # the schema gate reports a folder without one spec
        return []
    spec = b.docs[specs[0]]
    where = bundle.at(b, specs[0])
    out = ids(spec, where) + clauses(spec, where) + orphans(spec, where) + defaults(spec, where)
    if not part_ids(spec, "clauses"):  # traceability is the claim: a spec traces at least one
        out.append(Finding("structure/empty", where, "the spec declares no clause"))
    for name in sorted(b.docs):
        doc, path, of = b.docs[name], bundle.at(b, name), bundle.kind(name)
        if of in ("vectors", "verdict"):
            out += assignment(doc, spec, path, of == "vectors")
        if of == "verdict":
            clause = bundle.txt(bundle.obj(doc, "localization"), "clause")
            if clause is not None and clause not in part_ids(spec, "clauses"):
                out.append(
                    Finding("structure/reference", path, f"the verdict localizes at {clause}")
                )
        if of == "card":
            out += prose(doc, spec, path)
    return out
