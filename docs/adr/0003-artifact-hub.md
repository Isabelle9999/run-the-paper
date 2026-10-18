# ADR 0003: The spec is the hub

## Status

Accepted.

## Decision

Every output of this repository is an artifact produced from the spec and
bound to it by a content hash: `Spec × Card`, with `Vectors` and
`Verdict` naming the spec hash they derive from. Clients read artifacts and
recompute the hash; none needs Lean.

## Rules

- Artifacts carry a semver `schemaVersion`; numbers are rationals as
  strings; floats never appear. The canonical form sorts keys by UTF-16 code
  units, strips whitespace, keeps integers within the I-JSON safe range
  +-(2^53 - 1), exact in a reader that parses numbers as IEEE 754 doubles,
  and refuses surrogate code points, which have no UTF-8 form, so every
  implementation computes the same hash; the contract refuses any artifact without a canonical form,
  and the loader refuses an object that repeats a key.
- `Spec`, `Vectors` and `Verdict` decide what a method computes and what
  a judgment says; they are produced only by the Lean executables and the
  registered runners. `Card` is prose and may be drafted by a model; it
  references the spec by its hash and never carries a number.
- A tolerance is a proved bound or an enclosure width and names its source;
  it is never a setting.
- Every clause of a spec carries its source locator and an evidence status;
  every ambiguous or inferred clause names the variant that records the
  choice.

## Consequences

- Adding a client never changes the spec; adding a function to the
  product is an export or a reader of the same artifact.
- A breaking schema change bumps the major, ships a migration and re-gates
  every artifact.
