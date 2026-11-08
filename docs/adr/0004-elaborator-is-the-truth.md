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
adds it and again, every one, when the spec is exported, so a record that
no command added, or one Lean did not check, fails the export.

## Rules

- A record is added only from the module that declares its definition, and
  only for a definition whose signature exports: every explicit argument a
  named tensor or its one structure of variants, every other argument a
  type, an instance over types or a dimension of a tensor, the value a
  tensor.
- A variant is a field of that structure; its options are closed Lean values
  of the field's type, at least two, distinct as the artifact encodes them:
  a Boolean, a natural number, a rational in lowest terms, or an option of
  one. Its default is that field of the one value `rtp_defaults` names, the
  reading the spec takes as the paper's own, and is one of the options.
- A clause names declared variants, each once; an ambiguous or inferred one
  names the variant that records the choice. Its realization is a name: the
  definition or a definition of its module the definition uses. It keeps
  only the SHA-256 of the quoted text.
- A proved or refuted property names a theorem whose statement mentions the
  definition or a definition it uses; a refuted one states a negation. A
  stated property gives its statement, a closed proposition that does. The
  artifact's statement is the proposition as Lean prints it, every name in
  full; the words for a reader belong in the card.
- A record already declared is refused. Ids are positions: `c<k>` and `p<k>`
  count a definition's clauses and properties in declaration order.
- The exporter refuses a definition outside the module `specs.json` names, a
  field of the variants with no `rtp_variant`, and a definition with
  variants and no `rtp_defaults`.

## Consequences

- Nothing is written to disk during elaboration, so a cached build still
  exports, and an export twice is byte for byte the same.
- A statement says what its theorem proves, because it is the theorem's
  type; whether a theorem is the right one to prove is the reader's call.
- `rtp export` replaces a spec's earlier artifact; the `export` gate
  re-exports every spec and refuses a committed artifact that differs, one
  that is missing and one that no spec writes.
