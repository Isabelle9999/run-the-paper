import NN.Spec.Core.Context.Rational
import RunThePaper.Spec.Common
import RunThePaper.Vectors.Enclosed

/-!
# Checks of the shared helpers

At the rationals the mean of `[1, 2, 3]` is `2`, and `vec` and `mat` read their entries in
row-major order. The rationals have no square root, so the standard deviation of `[1, 3]` is read
at the enclosure carrier: the squares of its bounds bracket the mean of the squared deviations,
`1` dividing by `n` and `2` dividing by `n - 1`. The three refusals of `entries` are pinned.
-/

open TorchLean RunThePaper.Common RunThePaper.Vectors FloatLib.Numerics.Interval
open scoped Spec.RationalAlgebraic

namespace RunThePaper.Checks.Common

#guard mean (vec (n := 3) #[(1 : ℚ), 2, 3]) == 2

#guard (vec (n := 3) #[(4 : ℚ), 5, 6])[(2 : Fin 3)] == 6

#guard (mat (m := 2) (n := 3) #[(1 : ℚ), 2, 3, 4, 5, 6])[((1 : Fin 2), (0 : Fin 3))] == 4

#guard (mat (m := 2) (n := 3) #[(1 : ℚ), 2, 3, 4, 5, 6])[((0 : Fin 2), (2 : Fin 3))] == 3

/-- the bounds of an enclosure are nonnegative and their squares bracket `q` -/
def squares (q : ℚ) : Encl → Bool
  | some I => decide (0 ≤ I.lo ∧ I.lo * I.lo ≤ q ∧ q ≤ I.hi * I.hi)
  | none => false

#guard squares 1 (std false (vec (n := 2) #[some (point 1), some (point 3)] : Tensor Encl [2]))

#guard squares 2 (std true (vec (n := 2) #[some (point 1), some (point 3)] : Tensor Encl [2]))

/-- a case of one port of two entries -/
def ins : List (String × Dense ℚ) := [("x", ⟨[2], #[1, 2]⟩)]

/-- info: Except.error "the case has no input y" -/
#guard_msgs in #eval (entries ins "y" [2] : Except String (Array ℚ))

/-- info: Except.error "the input x has shape [2], not [1, 2]" -/
#guard_msgs in #eval (entries ins "x" [1, 2] : Except String (Array ℚ))

/-- info: Except.error "the input x has 2 entries, not 3" -/
#guard_msgs in #eval (entries [("x", ⟨[3], #[1, 2]⟩)] "x" [3] : Except String (Array ℚ))

end RunThePaper.Checks.Common
