"""The binding gate: every file names its content, and every document the spec it was made from.

A content hash is the only thing that holds a bundle together: a file is named by the hash of what
it holds, a vector suite, a verdict and a card name the spec they were made from, a verdict names
the suite it ran, a reviewed card names the card a person read, and `latest.json`
names the files a reader starts at. Rehashing each document is the whole of this gate, so an
edited artifact stops binding and no reader follows a name to content that is not what it names.
"""

from rtp import contract, hash
from rtp.gates import bundle
from rtp.gates.bundle import Finding

HINTS = {
    "binding/spec-hash": "make the document from the current spec again, against its hash",
    "binding/vectors-hash": "name a vector suite of this folder, or run the vectors again",
    "binding/content": "write the canonical form plus one newline, in a file named by its hash",
    "binding/latest": "name the current spec, and under each key a document of that kind",
    "binding/review": "review the prose again: it changed since the review",
}

BOUND = ("vectors", "verdict", "card")  # the kinds that name the spec they were made from


def content(doc: object) -> str | None:
    """The content hash of a document, none when the document has no canonical form."""
    try:
        return hash.sha256(hash.canonical(doc))
    except (TypeError, ValueError):  # the schema gate reports a float, a surrogate, a wide integer
        return None


def differs(doc: object, key: str, of_spec: str | None) -> bool:
    """The document names at a key a hash other than the spec's, there being a spec to hash."""
    return of_spec is not None and bundle.txt(doc, key) != of_spec


def latest(b: bundle.Bundle, doc: object, path: str) -> list[Finding]:
    """`latest.json` names per key a file of this folder of that kind, the current spec among them.

    A client starts at a key, so a key naming a document of another kind hands it the wrong one.
    """
    named: list[tuple[str, object]] = list(doc.items()) if isinstance(doc, dict) else []
    out = []
    for key, value in named:
        if key not in contract.MODELS:
            out.append(Finding("binding/latest", path, f"{key} is no kind of artifact"))
        elif not isinstance(value, str) or value not in b.texts:
            out.append(Finding("binding/latest", path, f"{key} names {value}, no document here"))
        elif bundle.kind(value) != key:
            says = bundle.kind(value)
            out.append(Finding("binding/latest", path, f"{key} names {value}, a {says} document"))
    if not isinstance(doc, dict) or "spec" not in doc:
        out.append(Finding("binding/latest", path, "no spec document is named"))
    return out


def gate(b: bundle.Bundle) -> list[Finding]:
    specs = [name for name in sorted(b.docs) if bundle.kind(name) == "spec"]
    of_spec = content(b.docs[specs[0]]) if len(specs) == 1 else None
    suites = {content(b.docs[n]) for n in b.docs if bundle.kind(n) == "vectors"}
    out: list[Finding] = []
    if b.texts and bundle.LATEST not in b.texts:  # a client starts there
        where = bundle.at(b, bundle.LATEST)
        out.append(Finding("binding/latest", where, "the folder names no latest document"))
    for name in sorted(b.docs):
        doc, path, of = b.docs[name], bundle.at(b, name), bundle.kind(name)
        here = content(doc)
        if here is None:  # the schema gate reports a document that does not hash
            continue
        if b.texts[name] != hash.canonical(doc) + "\n":
            out.append(Finding("binding/content", path, "the text is not the canonical form"))
        says = name.split(".")[1]  # latest.json is the one name that carries no hash
        if of != "latest" and says != here:
            out.append(Finding("binding/content", path, f"the name says {says}, not {here}"))
        if of == "latest":
            out += latest(b, doc, path)
        if of in BOUND and differs(doc, "specHash", of_spec):
            names = bundle.txt(doc, "specHash")
            out.append(Finding("binding/spec-hash", path, f"it names {names}, not {of_spec}"))
        ran = bundle.txt(doc, "vectorsHash")
        if of == "verdict" and ran is not None and ran not in suites:
            out.append(Finding("binding/vectors-hash", path, f"no suite here hashes to {ran}"))
        if of == "card" and isinstance(doc, dict) and doc.get("proseStatus") == "human-reviewed":
            read = unreviewed(doc)
            if bundle.txt(doc, "reviewHash") != read:
                names = bundle.txt(doc, "reviewHash")
                out.append(Finding("binding/review", path, f"the review names {names}, not {read}"))
    return out


def unreviewed(card: dict[str, object]) -> str | None:
    """The hash of the card a person read: the same card before the review, its spec hash in it."""
    return content(dict(card, proseStatus="unreviewed", reviewHash=None))
