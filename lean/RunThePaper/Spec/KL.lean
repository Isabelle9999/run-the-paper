import NN.Tensor
import NN.Spec.Core.Context.Real
import RunThePaper.Artifact.Commands
import RunThePaper.Conform.Map
import RunThePaper.Spec.Common

/-!
# KL estimators

The per-token estimates of the KL divergence of the policy from the reference, from the log
probabilities of each of `g` sequences of `t` tokens sampled from the policy. With `r` the ratio of
the reference's probability to the policy's, `k1 = -log r`, `k2 = (log r)² / 2` and
`k3 = (r - 1) - log r`. The value is one estimate per token; a mean or a sum over the tokens is the
caller's. The variants are the estimator, which the note gives three of, and the two clamps an
implementation applies to `k3`: the log ratio to `[-20, 20]` and the estimate to `[-10, 10]`.
-/

open TorchLean Spec

namespace RunThePaper.KL

/-- the choices of the KL estimator family -/
structure Variants where
  /-- the estimator: `1`, `2` or `3` -/
  estimator : Nat
  /-- clamp `k3`'s log ratio to `[-20, 20]` and its estimate to `[-10, 10]` -/
  clamp : Bool

/-- the reading of every variant the spec takes as the note's -/
def paper : Variants := ⟨3, false⟩

variable {α : Type} [Context α]

/-- the log ratio `log r`: the reference's log probability less the policy's -/
def logRatio (logp logpRef : α) : α := logpRef - logp

/-- `k1 = -log r`, the policy's log probability less the reference's -/
def k1 (logp logpRef : α) : α := logp - logpRef

/-- `k2 = (log r)² / 2` -/
def k2 (logp logpRef : α) : α :=
  ((1 / 2 : ℚ) : α) * (logRatio logp logpRef * logRatio logp logpRef)

/-- `k3 = (r - 1) - log r`, or, when `clamp`, with the log ratio clamped to `[-20, 20]` and the
estimate to `[-10, 10]` -/
def k3 (clamp : Bool) (logp logpRef : α) : α :=
  if clamp then
    let d := min ((20 : ℚ) : α) (max ((-20 : ℚ) : α) (logRatio logp logpRef))
    min ((10 : ℚ) : α) (max ((-10 : ℚ) : α) (MathFunctions.exp d - d - 1))
  else MathFunctions.exp (logRatio logp logpRef) - logRatio logp logpRef - 1

/-- the estimate of one token by the estimator chosen: `k1` at `1`, `k2` at `2`, `k3` otherwise -/
def estimate (estimator : Nat) (clamp : Bool) (logp logpRef : α) : α :=
  if estimator = 1 then k1 logp logpRef
  else if estimator = 2 then k2 logp logpRef
  else k3 clamp logp logpRef

/-- the KL estimate of every token of every sequence -/
def klEstimate (v : Variants) {g t : Nat} (logp logpRef : Tensor α [g, t]) : Tensor α [g, t] :=
  Tensor.matrix fun i j => estimate v.estimator v.clamp logp[(i, j)] logpRef[(i, j)]

/-- `k3` as the note writes it, `(r - 1) - log r`, for every token -/
def paperEstimate {g t : Nat} (logp logpRef : Tensor α [g, t]) : Tensor α [g, t] :=
  Tensor.matrix fun i j => (MathFunctions.exp (logpRef[(i, j)] - logp[(i, j)]) - 1) -
    (logpRef[(i, j)] - logp[(i, j)])

/-- at `paper`, the estimate over the reals is the note's `k3` -/
theorem paper_eq {g t : Nat} (logp logpRef : Tensor ℝ [g, t]) :
    klEstimate paper logp logpRef = paperEstimate logp logpRef := by
  unfold klEstimate paperEstimate
  congr 1
  funext i j
  simp only [estimate, paper, k3, logRatio, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
  ring

/-- info: 'RunThePaper.KL.paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paper_eq

/-- every `k2` estimate is nonnegative -/
theorem k2_nonneg (logp logpRef : ℝ) : 0 ≤ k2 logp logpRef := by
  have h : (0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by norm_num
  exact mul_nonneg h (mul_self_nonneg _)

/-- info: 'RunThePaper.KL.k2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k2_nonneg

/-- every `k3` estimate is nonnegative, clamped or not -/
theorem k3_nonneg (clamp : Bool) (logp logpRef : ℝ) : 0 ≤ k3 clamp logp logpRef := by
  have h (d : ℝ) : 0 ≤ Real.exp d - d - 1 := by linarith [Real.add_one_le_exp d]
  cases clamp
  · exact h _
  · exact le_min (by norm_num) (le_max_of_le_right (h _))

/-- info: 'RunThePaper.KL.k3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k3_nonneg

/-- no `k3`, clamped or not, is `k1`: at `logp = 0` and `logpRef = 1`, `k1` is `-1` and `k3` is
nonnegative -/
theorem k3_ne_k1 : ¬ ∃ clamp : Bool, ∀ logp logpRef : ℝ, k3 clamp logp logpRef = k1 logp logpRef := by
  rintro ⟨c, h⟩
  have h0 := k3_nonneg c 0 1
  rw [h 0 1] at h0
  norm_num [k1] at h0

/-- info: 'RunThePaper.KL.k3_ne_k1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k3_ne_k1

/-- the reading of every variant an assignment names -/
def reading (opt : String → Option String) : Except String Variants := do
  return {
    estimator := ← Common.choice opt "estimator" [("1", 1), ("2", 2), ("3", 3)]
    clamp := ← Common.choice opt "clamp" [("false", false), ("true", true)] }

/-- one case read at the reading of an assignment, the sequences and tokens the shape of `logp`
and both ports matrices of that shape, and a part of the estimate on it -/
def onCase (opt : String → Option String) (ins : List (String × Vectors.Dense α))
    (part : Variants → (g t : Nat) → Tensor α [g, t] → Tensor α [g, t] →
      Except String (Vectors.Dense α)) :
    Except String (Vectors.Dense α) := do
  let v ← reading opt
  let some [g, t] := (List.lookup "logp" ins).map (·.shape)
    | .error "the case has no input logp of two dimensions"
  let lp ← Common.entries ins "logp" [g, t]
  let lr ← Common.entries ins "logpRef" [g, t]
  part v g t (Common.mat lp) (Common.mat lr)

/-- the estimate on one case at an assignment of the variants, a value per token -/
def evalCase (opt : String → Option String) (ins : List (String × Vectors.Dense α)) :
    Except String (Vectors.Dense α) :=
  onCase opt ins fun v g t lp lr =>
    .ok (Common.perRow fun (i : Fin g) (j : Fin t) => (klEstimate v lp lr)[(i, j)])

/-- the inputs the vectors use: a grid of short sequences, equal policies, where every estimate is
zero, and a log ratio of `3`, where `k3` is `e ^ 3 - 4`, past the clamp of `10` -/
def vectors : Vectors.Inputs where
  grid := {
    name := "short sequences"
    sizes := [("g", [1, 2]), ("t", [1, 2])]
    ports := [
      { name := "logp", shape := ["g", "t"], values := [-2, -1, -1 / 2, 0] },
      { name := "logpRef", shape := ["g", "t"], values := [-2, -1, -1 / 2, 0] }]
    seed := 11 }
  singular := [
    ("equal policies", [("logp", ⟨[2, 2], #[-2, -1, -1 / 2, 0]⟩),
      ("logpRef", ⟨[2, 2], #[-2, -1, -1 / 2, 0]⟩)]),
    ("a log ratio past the clamp", [("logp", ⟨[1, 1], #[-3]⟩), ("logpRef", ⟨[1, 1], #[0]⟩)])]
  eval := fun {_} [_] => evalCase

rtp_variant klEstimate estimator (options := [1, 2, 3]) (reason := stated)
rtp_variant klEstimate clamp (options := [false, true]) (reason := implementation)
rtp_defaults klEstimate paper
rtp_vectors_inputs klEstimate vectors

rtp_clause klEstimate "the log ratio of a token: the reference's log probability less the policy's"
  (kind := definition) (source := "code, line 7") (quote := "logr = p.log_prob(x) - q.log_prob(x)")
  (evidence := paper_supported) (lean := logRatio)
rtp_clause klEstimate "k1 is the negated log ratio" (kind := equation) (source := "code, line 8")
  (quote := "k1 = -logr") (evidence := paper_supported) (lean := k1)
rtp_clause klEstimate "k2 is half the square of the log ratio" (kind := equation)
  (source := "code, line 9") (quote := "k2 = logr ** 2 / 2") (evidence := paper_supported)
  (lean := k2)
rtp_clause klEstimate "k3 is the ratio less one less the log ratio" (kind := equation)
  (source := "code, line 10") (quote := "k3 = (logr.exp() - 1) - logr")
  (evidence := paper_supported) (variants := [clamp]) (lean := k3)
rtp_clause klEstimate "the estimate of a token is one of the three estimators" (kind := step)
  (source := "par. 15") (quote := "Now let’s compare the bias and variance of the three estimators")
  (evidence := paper_supported) (variants := [estimator]) (lean := estimate)
rtp_clause klEstimate "the estimator k3" (kind := hyperparameter) (source := "par. 18")
  (quote := "k3 has even lower standard deviation than k2 while being unbiased, so it appears to be a strictly better estimator.")
  (evidence := paper_supported) (variants := [estimator])

/-- the sub-computations of the estimate, each with the clause it realizes and the clauses it
consumes, each evaluated by the definition's own functions -/
def clauses : Conform.ClauseMap where
  entries := [
    ⟨1, [], fun {_} [_] opt ins => onCase opt ins fun v g t lp lr =>
      if v.estimator = 1 then .error "the assignment's estimator reads no log ratio"
      else .ok (Common.perRow fun (i : Fin g) (j : Fin t) => logRatio lp[(i, j)] lr[(i, j)])⟩,
    ⟨2, [], fun {_} [_] opt ins => onCase opt ins fun v g t lp lr =>
      if v.estimator = 1 then .ok (Common.perRow fun (i : Fin g) (j : Fin t) => k1 lp[(i, j)] lr[(i, j)])
      else .error "the assignment's estimator is not k1"⟩,
    ⟨3, [1], fun {_} [_] opt ins => onCase opt ins fun v g t lp lr =>
      if v.estimator = 2 then .ok (Common.perRow fun (i : Fin g) (j : Fin t) => k2 lp[(i, j)] lr[(i, j)])
      else .error "the assignment's estimator is not k2"⟩,
    ⟨4, [1], fun {_} [_] opt ins => onCase opt ins fun v g t lp lr =>
      if v.estimator = 1 ∨ v.estimator = 2 then .error "the assignment's estimator is not k3"
      else .ok (Common.perRow fun (i : Fin g) (j : Fin t) => k3 v.clamp lp[(i, j)] lr[(i, j)])⟩,
    ⟨5, [2, 3, 4], fun {_} [_] opt ins => onCase opt ins fun v g t lp lr =>
      .ok (Common.perRow fun (i : Fin g) (j : Fin t) => (klEstimate v lp lr)[(i, j)])⟩]

rtp_clause_map klEstimate clauses

rtp_property klEstimate (status := proved) (lean := paper_eq)
rtp_property klEstimate (status := proved) (lean := k2_nonneg)
rtp_property klEstimate (status := proved) (lean := k3_nonneg)
rtp_property klEstimate (status := refuted) (lean := k3_ne_k1)

end RunThePaper.KL
