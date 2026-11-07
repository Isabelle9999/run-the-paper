# ADR 0004: The elaborator is the truth

## Status

Accepted.

## Decision

A spec's artifact is read from the Lean environment, never written by hand.
The `rtp_variant`, `rtp_clause` and `rtp_property` commands record a
definition's variants, clauses and properties into a persistent environment
extension keyed by the definition; `rtp_export` imports the spec module and
writes the `Spec` from that extension, the definition's type and the axioms
the kernel reports. A command records only what Lean checked; anything else
is refused at elaboration, so the build fails.

## Rules

- A record is added only from the module that declares its definition, and
  only for a definition whose signature exports: every explicit argument a
  named tensor or its one structure of variants, the value a tensor.
- A variant is a field of that structure; its options and its default are
  Lean values of the field's type, elaborated with no error, `sorry` or
  hole. The default is the reading the spec takes as the paper's own.
- A clause names declared variants; an ambiguous or inferred one names the
  variant that records the choice. Its realization is a name: the definition
  or a definition of its module the definition uses. It keeps only the
  SHA-256 of the quoted text.
- A proved or refuted property names a theorem whose statement mentions the
  definition or a definition it uses; a refuted one states a negation.
- A record already declared is refused. Ids are positions: `c<k>` and `p<k>`
  count a definition's clauses and properties in declaration order.
- The exporter refuses a definition outside the module `specs.json` names,
  and a field of the variants with no `rtp_variant`.

## Consequences

- Nothing is written to disk during elaboration, so a cached build still
  exports, and an export twice is byte for byte the same.
- A property's prose and its theorem's statement are not compared: a
  theorem that mentions the definition passes, whatever it says. The card's
  human review is the check that the words match the statement.
- The `export` gate re-exports every spec and refuses a committed artifact
  that differs, one that is missing and one that no spec writes.
