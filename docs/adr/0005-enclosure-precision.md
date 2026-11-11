# ADR 0005: Two engines, and the precision the enclosed one holds to

## Status

Accepted.

## Decision

A vector suite is evaluated by one of two engines, both of which run the
definition the kernel checked, over a carrier that answers to a stated
relation on the real value.

The *exact* engine carries a rational or nothing. Its arithmetic is exact and
it has no transcendental at all: `exp`, `log`, `sqrt`, `π` and every power
leave nothing, as does a division by zero. A suite is refused whole, naming
the case, as soon as one case has no value, so a method with a transcendental
has no exact suite rather than a widened one that claims to be exact.

The *enclosed* engine carries a pair of rational bounds or nothing. It
encloses `exp` and `log` by their series at degree 24 and `sqrt` on a dyadic
grid of step `2^-32`, and it widens each final bound one step strictly
outward onto that same grid.

## Rules

- `none` is the answer wherever the carrier cannot enclose: a logarithm of a
  range reaching zero, a square root of a range reaching below zero, a
  division by a range crossing zero, and every function neither engine
  evaluates. A case whose value is `none` is written with no output; it is
  never written with a bound nothing supports.
- Every width is at least one grid step, `2^-32`, about `2.3e-10`: widening
  each bound one step strictly outward makes a point enclosure one step wide
  and keeps every number a multiple of `2^-32`, so a suite's numbers are
  short whatever the series produced. The widest enclosure the GRPO vectors
  reach at the paper's reading is three steps, about `7e-10`.
- The degree never sets the width. After the argument reduction the series
  uses, the exponential's remainder at degree 24 is below `1e-25` even after
  the squarings that restore the scale, so the grid step dominates and the
  width is a property of the grid alone.
- That width is wider than the rounding a correct binary64 implementation
  accumulates: the unit roundoff is `2^-53`, about `1.1e-16`, and the few
  dozen operations of a sequence loss over values of order one to ten
  accumulate at most about `1e-14`, four orders inside one step. It is far
  tighter than the deviation of a mutant: dividing by `g - 1` instead of `g`,
  dropping the length normalization or dropping the KL term moves the value
  by `1e-2` or more, seven orders outside the enclosure.
- Neither engine judges a definition that branches on a comparison of two
  scalars. The exact engine's comparisons answer false where either side is
  undetermined; the enclosed engine's answer only on separated bounds, so two
  overlapping enclosures compare false whichever way the real values do. The
  branch taken there is the carrier's and not the method's, and no theorem of
  either engine covers it.

## Consequences

- A number in a suite is a rational on a grid of 32 binary places, so a
  reader compares it exactly and a `format` of `exact` holds for both
  engines; the `engine` field alone separates `lean_exact` from
  `lean_interval`, and the level follows from it.
- Raising the precision narrows every width and lengthens every number; it is
  one constant in `lean/RunThePaper/Vectors/Enclosed.lean`, and the pinned
  check of one GRPO case fails until the new bounds are recorded.
- An implementation whose rounding error exceeds a width is reported
  `numerical`, not `consistent`. That is the intended trade: a verdict over a
  width this repository can prove, rather than a looser one it would have to
  choose.
