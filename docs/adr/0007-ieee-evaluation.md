# ADR 0007: Evaluating a captured graph under IEEE enclosures

## Status

Accepted.

## Decision

A captured graph is evaluated node by node by `eval` in
`lean/RunThePaper/Conform/Graph.lean`, over any scalar of the tensor library,
with two carriers:

- the enclosed engine of ADR 0005 (`Encl`), which encloses the graph's value
  over the reals (`eval_encloses`), the same kind of engine as the spec's
  suites;
- the IEEE carrier `Ieee f` (`lean/RunThePaper/Conform/Ieee.lean`), for `f`
  binary32 or binary64. Every operation is the enclosed engine's on the
  bounds, then the lower bound rounded down and the upper bound rounded up
  into the format. A bound that rounds to an infinity leaves nothing.

The IEEE semantics judged are these. The basic operations (`+`, `-`, `*`,
`/`, `min`, `max`, negation, absolute value) are correctly rounded to nearest
with ties to even. `exp`, `log` and `sqrt` are correctly rounded too, with
the enclosed engine's bounds of the real function at its degree and its
precision. A sum is a sum in any order: any binary tree of nearest-even
additions over the leaves, so the reduction order a kernel picks is not
assumed. A softmax is its decomposition `exp (x - max) / sum`. A mean is a
sum divided by its count.

## Rules

- `Contains f a x` is the relation: `a` is an enclosure and `x` lies between
  its bounds. Each operation has one theorem, for example `add_rounds`. When
  the operands contain `x` and `y` and the result is an enclosure, the result
  contains the real result and its rounding `Model.roundAt f` onto the
  format's grid. The proof needs only that the outward bounds are numbers of
  the grid, which the rounding keeps, and that the rounding is monotone.
- `sum_contains` widens the real sum's bounds by
  `((1 + u) ^ (n - 1) - 1) * Σ max |lo| |hi|`, with `u = 2^-(p)` the unit
  roundoff, and then rounds outward. This is the geometric bound on any tree
  of nearest-even additions whose leaves are numbers of the grid. Every
  addition of such a tree errs by at most `u` times its exact sum, with no
  underflow term, since a sum below the normal range is exact. So the bound
  holds for every order and every grouping of the same leaves.
- `eval_contains` carries these theorems through `eval` node by node
  (`eval_sim`). It is the bound a white `structural` verdict names, and no
  `numerical` one: it bounds the graph's evaluation, not its distance from
  the spec evaluated at the same carrier, which is what `numerical` compares,
  so an output that meets only that spec is `unsupported`. Where the graph
  evaluates at the IEEE carrier, every node's enclosure holds the node's
  real value and its value in every execution in the format with every
  operation rounded to nearest-even and every sum in any order. The
  second claim assumes `exp` and `log` correctly rounded, which a math
  library need not give. The third claim is the enclosed engine's leg, which
  the separation, the localization and the width rule also read: where the
  graph evaluates at the enclosed engine, every node's enclosure holds the
  node's real value (`eval_encloses`, from `sim_encl` through `eval_sim`).
- A black verdict evaluates no graph, so no black verdict names
  `eval_contains`, and none is `structural`. A recorded value outside the
  suite's enclosure, which the vectors engine proves holds the spec's real
  value, and outside the spec evaluated at the IEEE carrier of the run's
  format says the values differ, not that the structure does: the reference
  computed at a lower precision than its format lands there too. Such a run
  is `unsupported`, naming why, and the gate refuses a black `structural`
  verdict. A run whose target raised on a case its
  suite judges, the sandbox refusing what it tried among the causes, is
  `unsupported`, naming the case and the reason.
- A kind without such a theorem is not approximated. `eval` refuses it,
  naming the node. Powers, the trigonometric and hyperbolic functions and
  every activation other than those listed in `supported` are refused, and
  the verdict for such a graph is `unsupported`.
- Comparisons answer only on separated enclosures, as in the enclosed engine.
  A graph has no branch on a scalar, so this restriction never decides a
  value here.

## Why a faithful library still lands inside

Most math libraries round `exp` and `log` faithfully, to one of the two
format numbers next to the real result, not always to the nearest one. The
carrier's enclosure of such a node still holds that value. If the real value
lies between the bounds, then the value rounded down lies at or above the
lower bound rounded down, and the value rounded up lies at or below the upper
bound rounded up. This follows from the monotonicity the theorems use, but no
theorem here states it for a faithful rounding.

Against the spec's own width the margin is large in binary64. A suite's
width is at least `2^-31`. An error of one unit in the last place near the
GRPO values is about `2^-52` times the value, and a few dozen such errors
stay many orders of magnitude inside that width.

In binary32 a unit in the last place near one is `2^-23`, wider than a
suite's width, so a binary32 IEEE enclosure never fits a suite. A binary32
execution that accords with the spec evaluated at the same IEEE carrier is
`unsupported`, for want of a proved bound: at the default assignment, and,
when no other assignment's suite encloses it, at the first other assignment
it accords with, which the reason names. A reading the paper leaves open is
therefore never reported as `structural` because binary32 cannot be
enclosed.

## Consequences

- Every node holds the real result of the values its operands hold, as well
  as their rounding. A kernel that rounds less often than the graph is
  therefore covered: a fused multiply and add, or the single division the
  capture lowers to a reciprocal and a product. A kernel that rounds more
  often than the graph is not covered. A softmax computed as `e * (1 / s)`,
  where the decomposition divides once, can land one unit in the last place
  outside a node's enclosure.
- Localization reads the same evaluator. The clause map
  (`lean/RunThePaper/Conform/Map.lean`, `rtp_clause_map`) gives each clause's
  sub-computation as a probe over the enclosed engine, so a node's enclosure
  and a clause's enclosure are computed by one engine and compared on the
  same case.
