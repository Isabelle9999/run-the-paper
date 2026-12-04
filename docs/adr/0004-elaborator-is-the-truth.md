# ADR 0004: The elaborator is the truth

## Status

Accepted.

## Decision

A spec's artifact is read from the Lean environment, never written by hand.
The `rtp_variant`, `rtp_defaults`, `rtp_clause` and `rtp_property` commands
record a definition's variants, the paper's reading of them, its clauses and
its properties into a persistent environment extension, keyed by the
definition; `rtp_export` imports the spec module and writes the `Spec` from
the records that module added, the definition's type and the axioms the
kernel reports. A record is checked against the environment when a command
adds it and again, every one, when the spec is exported, its terms type
checked, so a record no command added meets the same rules or fails the
export; only a quote's text is not kept to check again.

## Rules

- A record is added only from the module that declares its definition, and
  only for a definition whose signature exports: every explicit argument a
  named tensor or its one structure of variants, every other argument a
  type, a `Context` instance over types (the class of a tensor's scalars;
  an instance of any other class could carry a value the signature does not
  record), or a dimension of a tensor, no two dimensions with one name, the value a tensor.
- A variant is a field of that structure; its options are closed Lean values
  of the field's type, at least two, distinct as the artifact encodes them:
  a Boolean, a natural number, a rational in lowest terms, or an option of
  one. Its default is that field of the one value `rtp_defaults` names, a
  safe definition and the reading the spec takes as the paper's own, and is
  one of the options.
- A clause names declared variants, each once; an ambiguous or inferred one
  names the variant that records the choice. Its realization is a name: the
  definition or a definition of its module the definition uses. It keeps
  only the SHA-256 of the quoted text; the command refuses a paper-supported
  or ambiguous clause whose quote is only white space or zero-width
  characters, and the exporter one whose hash is the empty quote's. A
  delegated clause names the definition that realizes the function it
  delegates, and no variant.
- A proved or refuted property names a theorem whose statement mentions the
  definition or a definition it uses; a refuted one proves a negation, and
  the artifact states the proposition it negates. A
  stated property gives its statement, a closed proposition that does. The
  artifact's statement is the proposition as Lean prints it, every name in
  full and every numeral with its type, and only when that text parses and
  elaborates back to the proposition itself; the words for a reader belong
  in the card.
- A record already declared is refused. Ids are positions: `c<k>` and `p<k>`
  count a definition's clauses and properties in declaration order.
- A spec's module is a module of `RunThePaper.Spec`: `specs.json` names no
  other, and the Lean rules test reads those modules, refuses imports beyond
  Lean, the pinned libraries and this repository's artifact and spec modules,
  and requires each theorem's axioms guard.
- The exporter refuses a definition outside the module `specs.json` names, a
  field of the variants with no `rtp_variant`, a definition with variants
  and no `rtp_defaults`, and one with no proved property whose statement
  mentions the `rtp_defaults` value.

## Consequences

- Nothing is written to disk during elaboration, so a cached build still
  exports, and an export twice is byte for byte the same.
- A statement says what its theorem proves: it is the theorem's type, and a
  printer that changes it, a spec's own included, fails the round trip.
  Whether a theorem is the right one to prove is the reader's call.
- `rtp export` replaces a spec's earlier artifact; the `export` gate
  re-exports every spec and refuses a committed artifact that differs, one
  that is missing and one that no spec writes.
