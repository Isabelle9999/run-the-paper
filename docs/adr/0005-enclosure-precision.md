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
grid of step `2^-64`, and it widens each final bound outward onto a dyadic
grid of step `2^-32`, at least one full step beyond the bound it computed.

## Rules

- `none` is the answer wherever the carrier cannot enclose: a logarithm of a
  range reaching zero, a square root of a range reaching below zero, a
  division by a range crossing zero, and every function neither engine
  evaluates. A case whose value is `none` is written with no output; it is
  never written with a bound nothing supports.
- Every written bound lies at least one grid step, `2^-32`, about `2.3e-10`,
  and less than two steps outside the bound computed: the lower bound is
  rounded down and then moved one step further, the upper bound rounded up
  and then moved one step further; `coarse_margin` proves the full step of
  margin on both sides. A point enclosure is
  therefore at least two steps wide, and every number is a multiple of
  `2^-32`, so a suite's numbers are short whatever the series produced. The
  widest enclosure the GRPO vectors reach, at the paper's reading and at
  every other assignment, is three steps, about `7.0e-10`.
- The degree never sets the width. After the argument reduction the series
  uses, the exponential's remainder at degree 24 is below `1e-25` even after
  the squarings that restore the scale, so the grid step dominates the
  series.
- The width is not a property of the grid alone: an enclosure wider than a
  point grows through the operations after it. A square root of a rational
  that is not a square is enclosed to about `2^-64`, and where the objective
  divides by it and multiplies by an exponential its width is multiplied too.
  With `stdSample = true` the extreme-ratio case divides by `sqrt(9/2)` and
  multiplies by about `e^10`; on the finer square-root grid that stays inside
  the three steps of the final grid, where a square root taken on the final
  grid itself left 1839 steps, about `4.3e-7`. At the paper's reading the
  same square root is of `9/4`, which either grid holds exactly. With the
  square root on the final grid, the reference's capture and the lowered
  `log_softmax` capture were enclosed wider than the suite at binary64 and
  judged `unsupported`; on the finer grid both are `consistent`.
- The values are not of order one to ten. The largest bound the GRPO vectors
  write is about `5947` at the paper's reading and `11894` over the default
  assignment and each single-variant deviation (the one without length
  normalization), both on the extreme-ratio case, whose intermediates reach
  `e^10`, about `2.2e4`. Measured with `cd lean; lake exe rtp_vectors
  rtp:grpo`, reading the bounds of every suite it prints.
- The margin is wider than the rounding a correct binary64 implementation
  accumulates there, though not by orders of magnitude: one rounding of a
  value near `2.2e4` is up to `2^-53 * 2.2e4`, about `2.4e-12`, and a few
  dozen of them accumulate at most about `1e-10` by the usual first-order
  estimate, inside one step. That estimate is not a theorem of this
  repository. The margin is far tighter than the deviation of a mutant:
  dividing by `g - 1` instead of `g`, dropping the length normalization or
  dropping the KL term moves the value by `1e-2` or more, more than four
  orders outside the widest enclosure.
- What a suite writes is proved, not assumed: `grpoSuite_encloses` in
  `lean/RunThePaper/Vectors/Enclosed.lean` states that at every assignment
  every output the enclosed engine writes for the GRPO vectors lies between
  its bounds around `grpoObjective` over the reals on the case's inputs.
- Neither engine judges a definition that branches on a comparison of two
  scalars. The exact engine's comparisons answer false where either side is
  undetermined; the enclosed engine's answer only on separated bounds, so two
  overlapping enclosures compare false whichever way the real values do. The
  branch taken there is the carrier's and not the method's, and no theorem of
  either engine covers it. The executable enforces what it can: a spec is
  linked only with a proof of `Sound` for its inputs, the hypothesis of
  `enclosedSuite_encloses` at every assignment, which such a branch makes
  unprovable where it is wrong; and every committed suite is the enclosed
  engine's, since the exact engine has per-operation theorems and none over a
  whole suite.

## Consequences

- A number in a suite is a rational on a grid of 32 binary places, so a
  reader compares it exactly and a `format` of `exact` holds for both
  engines; the `engine` field alone separates `lean_exact` from
  `lean_interval`, and the level follows from it.
- Raising the precision narrows every width and lengthens every number; it is
  two constants in `lean/RunThePaper/Vectors/Enclosed.lean`, `prec` for the
  final grid and `sqrtPrec` for the square root, and the pinned checks of one
  GRPO case and of the widest enclosure fail until the new bounds are
  recorded.
- An implementation whose rounding error exceeds a width is reported
  `unsupported`, not `consistent`, until a theorem bounds its execution
  against the spec. That is the intended trade: a verdict over a
  width this repository can prove, rather than a looser one it would have to
  choose.
