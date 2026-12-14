import NN.Tensor
import NN.Spec.Core.Context.Real
import RunThePaper.Artifact.Commands
import RunThePaper.Conform.Map
import RunThePaper.Spec.Common

/-!
# PPO-clip

The objective of proximal policy optimization with the clipped surrogate for a batch of `n`
samples: each sample's probability ratio, clipped to `[1 - ε, 1 + ε]`, times its advantage, the
smaller of that and the unclipped term, less `c₁` times the squared error of the value against its
target, averaged over the batch. The entropy bonus is left out: the policy's entropy is not an
input. The value is the objective the paper maximizes. The variants are the clipping `ε` the paper
compares, the value coefficient, and the two changes an implementation makes: the advantages
normalized over the batch and the value change clipped by the same `ε`.
-/

open TorchLean Spec

namespace RunThePaper.PPO

/-- the choices of the PPO-clip family -/
structure Variants where
  /-- the clipping `ε` -/
  clip : ℚ
  /-- the coefficient `c₁` of the value loss -/
  vfCoef : ℚ
  /-- subtract the batch mean from the advantages and divide by the sample standard deviation
  plus `1/100000000` -/
  normAdv : Bool
  /-- clip the value's change by `ε` and take the larger of the two squared errors -/
  valueClip : Bool

/-- the reading of every variant the spec takes as the paper's -/
def paper : Variants := ⟨1 / 5, 1, false, false⟩

variable {α : Type} [Context α]

/-- the ratio clipped to `[1 - ε, 1 + ε]` -/
def clipRatio (ε : ℚ) (r : α) : α := min (1 + (ε : α)) (max (1 - (ε : α)) r)

/-- the surrogate `min (r A) (clip r A)` -/
def surrogate (ε : ℚ) (r a : α) : α := min (r * a) (clipRatio ε r * a)

/-- the advantage of sample `i` as read: the estimate itself, or, when `normAdv`, less the batch
mean and divided by the sample standard deviation plus `1/100000000` -/
def adv (normAdv : Bool) {n : Nat} (a : Tensor α [n]) (i : Fin n) : α :=
  if normAdv then (a[i] - Common.mean a) / (Common.std true a + ((1 / 100000000 : ℚ) : α))
  else a[i]

/-- the squared error of the value against its target, or, when `valueClip`, the larger of that
and the error of the old value moved by the change clipped to `[-ε, ε]` -/
def valueLoss (valueClip : Bool) (ε : ℚ) (value valueOld ret : α) : α :=
  if valueClip then
    max ((value - ret) * (value - ret))
      ((valueOld + min (ε : α) (max (-(ε : α)) (value - valueOld)) - ret) *
        (valueOld + min (ε : α) (max (-(ε : α)) (value - valueOld)) - ret))
  else (value - ret) * (value - ret)

/-- the empirical average over the batch -/
def batchMean {n : Nat} (x : Tensor α [n]) : α := Common.mean x

/-- the PPO-clip objective of one batch: each sample's surrogate less `c₁` times its value loss,
averaged over the batch -/
def ppoObjective (v : Variants) {n : Nat} (advantage ratio value valueOld returns : Tensor α [n]) :
    Tensor α [] :=
  Tensor.scalar <| batchMean (Tensor.ofFn fun i : Fin n =>
    surrogate v.clip ratio[i] (adv v.normAdv advantage i) -
      (v.vfCoef : α) * valueLoss v.valueClip v.clip value[i] valueOld[i] returns[i])

/-- equation 9 as the paper writes it, without the entropy bonus, at a clipping `ε` and a
coefficient `c₁` -/
def paperObjective (ε c₁ : ℚ) {n : Nat} (advantage ratio value returns : Tensor α [n]) :
    Tensor α [] :=
  Tensor.scalar <| Tensor.sumSpec (Tensor.ofFn fun i : Fin n =>
    min (ratio[i] * advantage[i]) (min (1 + (ε : α)) (max (1 - (ε : α)) ratio[i]) * advantage[i]) -
      (c₁ : α) * ((value[i] - returns[i]) * (value[i] - returns[i]))) / (n : α)

/-- at `paper`, with any `ε` and `c₁`, the objective is equation 9 without the entropy bonus -/
theorem paper_eq (ε c₁ : ℚ) {n : Nat} (advantage ratio value valueOld returns : Tensor α [n]) :
    ppoObjective { paper with clip := ε, vfCoef := c₁ } advantage ratio value valueOld returns =
      paperObjective ε c₁ advantage ratio value returns := by
  rfl

/-- info: 'RunThePaper.PPO.paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paper_eq

/-- the surrogate is at most the unclipped term `r A`: the clipped objective is a lower bound on
the unclipped one -/
theorem surrogate_le (ε : ℚ) (r a : ℝ) : surrogate ε r a ≤ r * a :=
  min_le_left _ _

/-- info: 'RunThePaper.PPO.surrogate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms surrogate_le

/-- the reading of every variant an assignment names -/
def reading (opt : String → Option String) : Except String Variants := do
  let flag := [("false", false), ("true", true)]
  return {
    clip := ← Common.choice opt "clip" [("1/10", 1 / 10), ("1/5", 1 / 5), ("3/10", 3 / 10)]
    vfCoef := ← Common.choice opt "vfCoef" [("1", 1), ("1/2", 1 / 2), ("1/4", 1 / 4)]
    normAdv := ← Common.choice opt "normAdv" flag
    valueClip := ← Common.choice opt "valueClip" flag }

/-- one case read at the reading of an assignment, the batch size the shape of `advantage` and
every port a vector of that size, and a part of the objective on it -/
def onCase (opt : String → Option String) (ins : List (String × Vectors.Dense α))
    (part : Variants → (n : Nat) → Tensor α [n] → Tensor α [n] → Tensor α [n] → Tensor α [n] →
      Tensor α [n] → Except String (Vectors.Dense α)) :
    Except String (Vectors.Dense α) := do
  let v ← reading opt
  let some [n] := (List.lookup "advantage" ins).map (·.shape)
    | .error "the case has no input advantage of one dimension"
  let a ← Common.entries ins "advantage" [n]
  let r ← Common.entries ins "ratio" [n]
  let vl ← Common.entries ins "value" [n]
  let vo ← Common.entries ins "valueOld" [n]
  let rt ← Common.entries ins "returns" [n]
  part v n (Common.vec a) (Common.vec r) (Common.vec vl) (Common.vec vo) (Common.vec rt)

/-- the objective on one case at an assignment of the variants, the one entry of a tensor of rank
zero -/
def evalCase (opt : String → Option String) (ins : List (String × Vectors.Dense α)) :
    Except String (Vectors.Dense α) :=
  onCase opt ins fun v _ a r vl vo rt => .ok ⟨[], #[Tensor.item (ppoObjective v a r vl vo rt)]⟩

/-- the inputs the vectors use: a grid of small batches, a ratio above `1 + ε` with positive
advantages and one below `1 - ε` with negative advantages, where each `ε` gives another value, a
value moved past `ε` from the old one, where the clipped value loss is the larger, and one sample,
whose sample standard deviation divides by zero -/
def vectors : Vectors.Inputs where
  grid := {
    name := "small batches"
    sizes := [("n", [2, 3])]
    ports := [
      { name := "advantage", shape := ["n"], values := [-2, -1, 0, 1, 2] },
      { name := "ratio", shape := ["n"], values := [1 / 2, 1, 3 / 2, 2] },
      { name := "value", shape := ["n"], values := [-1, 0, 1] },
      { name := "valueOld", shape := ["n"], values := [-1, 0, 1] },
      { name := "returns", shape := ["n"], values := [-1, 0, 1, 2] }]
    seed := 7 }
  singular := [
    ("ratio above the clip", [("advantage", ⟨[2], #[1, 2]⟩), ("ratio", ⟨[2], #[2, 3 / 2]⟩),
      ("value", ⟨[2], #[0, 0]⟩), ("valueOld", ⟨[2], #[0, 0]⟩), ("returns", ⟨[2], #[0, 0]⟩)]),
    ("ratio below the clip", [("advantage", ⟨[2], #[-1, -2]⟩), ("ratio", ⟨[2], #[1 / 2, 1 / 4]⟩),
      ("value", ⟨[2], #[0, 0]⟩), ("valueOld", ⟨[2], #[0, 0]⟩), ("returns", ⟨[2], #[0, 0]⟩)]),
    ("value past the clip", [("advantage", ⟨[2], #[1, 2]⟩), ("ratio", ⟨[2], #[1, 1]⟩),
      ("value", ⟨[2], #[1, -1]⟩), ("valueOld", ⟨[2], #[0, 0]⟩), ("returns", ⟨[2], #[2, -2]⟩)]),
    ("one sample", [("advantage", ⟨[1], #[1]⟩), ("ratio", ⟨[1], #[3 / 2]⟩),
      ("value", ⟨[1], #[1 / 2]⟩), ("valueOld", ⟨[1], #[0]⟩), ("returns", ⟨[1], #[1]⟩)])]
  eval := fun {_} [_] => evalCase

rtp_variant ppoObjective clip (options := [1 / 10, 1 / 5, 3 / 10]) (reason := stated)
rtp_variant ppoObjective vfCoef (options := [1, 1 / 2, 1 / 4]) (reason := implementation)
rtp_variant ppoObjective normAdv (options := [false, true]) (reason := implementation)
rtp_variant ppoObjective valueClip (options := [false, true]) (reason := implementation)
rtp_defaults ppoObjective paper
rtp_vectors_inputs ppoObjective vectors

rtp_clause ppoObjective "the probability ratio is clipped to the interval from 1 - ε to 1 + ε"
  (kind := equation) (source := "sec. 3, eq. 7") (quote := "by clipping the probability ratio")
  (evidence := paper_supported) (lean := clipRatio)
rtp_clause ppoObjective "the surrogate is the smaller of the unclipped and the clipped ratio times the advantage"
  (kind := equation) (source := "sec. 3, eq. 7")
  (quote := "Finally, we take the minimum of the clipped and unclipped objective")
  (evidence := paper_supported) (lean := surrogate)
rtp_clause ppoObjective "the clipping ε" (kind := hyperparameter) (source := "sec. 3")
  (quote := "where epsilon is a hyperparameter") (evidence := paper_supported) (variants := [clip])
rtp_clause ppoObjective "the expectation is the empirical average over the batch" (kind := equation)
  (source := "sec. 2.1") (quote := "indicates the empirical average over a finite batch of samples")
  (evidence := paper_supported) (lean := batchMean)
rtp_clause ppoObjective "the advantage of a sample is its advantage estimate" (kind := step)
  (source := "sec. 5, alg. 1") (quote := "Compute advantage estimates")
  (evidence := paper_supported) (variants := [normAdv]) (lean := adv)
rtp_clause ppoObjective "the value loss is the squared error of the value against its target"
  (kind := equation) (source := "sec. 5, eq. 9") (quote := "is a squared-error loss")
  (evidence := paper_supported) (variants := [valueClip]) (lean := valueLoss)
rtp_clause ppoObjective "each sample's term is its surrogate less c₁ times its value loss"
  (kind := equation) (source := "sec. 5, eq. 9")
  (quote := "Combining these terms, we obtain the following objective")
  (evidence := paper_supported) (variants := [vfCoef]) (lean := ppoObjective)
rtp_clause ppoObjective "the value coefficient c₁" (kind := hyperparameter) (source := "app. A, table 5")
  (quote := "PPO hyperparameters used in Atari experiments") (evidence := paper_supported)
  (variants := [vfCoef])

/-- the sub-computations of the objective, each with the clause it realizes and the clauses it
consumes, each evaluated by the definition's own functions -/
def clauses : Conform.ClauseMap where
  entries := [
    ⟨5, [], fun {_} [_] opt ins => onCase opt ins fun v n a _ _ _ _ =>
      .ok (Common.perEntry fun i : Fin n => adv v.normAdv a i)⟩,
    ⟨3, [], fun {α} [_] opt ins => onCase opt ins fun v n _ r _ _ _ =>
      .ok (Common.perEntry fun i : Fin n => max (1 - (v.clip : α)) r[i])⟩,
    ⟨1, [3], fun {_} [_] opt ins => onCase opt ins fun v n _ r _ _ _ =>
      .ok (Common.perEntry fun i : Fin n => clipRatio v.clip r[i])⟩,
    ⟨2, [1, 5], fun {_} [_] opt ins => onCase opt ins fun v n a r _ _ _ =>
      .ok (Common.perEntry fun i : Fin n => surrogate v.clip r[i] (adv v.normAdv a i))⟩,
    ⟨6, [], fun {_} [_] opt ins => onCase opt ins fun v n _ _ vl vo rt =>
      .ok (Common.perEntry fun i : Fin n => valueLoss v.valueClip v.clip vl[i] vo[i] rt[i])⟩,
    ⟨8, [6], fun {α} [_] opt ins => onCase opt ins fun v n _ _ vl vo rt =>
      .ok (Common.perEntry fun i : Fin n =>
        (v.vfCoef : α) * valueLoss v.valueClip v.clip vl[i] vo[i] rt[i])⟩,
    ⟨7, [2, 8], fun {α} [_] opt ins => onCase opt ins fun v n a r vl vo rt =>
      .ok (Common.perEntry fun i : Fin n => surrogate v.clip r[i] (adv v.normAdv a i) -
        (v.vfCoef : α) * valueLoss v.valueClip v.clip vl[i] vo[i] rt[i])⟩,
    ⟨4, [7], fun {_} [_] opt ins => onCase opt ins fun v _ a r vl vo rt =>
      .ok ⟨[], #[Tensor.item (ppoObjective v a r vl vo rt)]⟩⟩]

rtp_clause_map ppoObjective clauses

rtp_property ppoObjective (status := proved) (lean := paper_eq)
rtp_property ppoObjective (status := proved) (lean := surrogate_le)

end RunThePaper.PPO
