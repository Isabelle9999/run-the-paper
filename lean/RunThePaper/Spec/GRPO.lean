import NN.Tensor
import NN.Spec.Core.Context.Real
import NN.Spec.Core.TensorReductionShape.Reductions
import RunThePaper.Artifact.Commands

/-!
# GRPO

The objective of group relative policy optimization for one group of `g` outputs of `t` tokens:
the importance ratio of each token, clipped, times the advantage its output's reward has relative to
the group, minus the KL estimate against the reference policy, averaged over each output's tokens
and over the group. The variants are the choices the paper leaves open or implementations change.
-/

open TorchLean Spec

namespace RunThePaper.GRPO

/-- the choices of the GRPO family -/
structure Variants where
  /-- average over each output's tokens, `1/|oᵢ|` -/
  lengthNorm : Bool
  /-- divide the advantage by the group's standard deviation -/
  stdNorm : Bool
  /-- the sample standard deviation, dividing by `g - 1`, rather than by `g` -/
  stdSample : Bool
  /-- the clipping `ε`, or no clipping -/
  clip : Option ℚ
  /-- the KL coefficient `β`, or no KL term -/
  kl : Option ℚ

/-- the reading of every variant the spec takes as the paper's; the paper states no `ε` -/
def paper : Variants := ⟨true, true, false, some (1 / 5), some (1 / 25)⟩

variable {α : Type} [Context α]

/-- the mean of the group's rewards -/
def groupMean {g : Nat} (reward : Tensor α [g]) : α := Tensor.sumSpec reward / (g : α)

/-- the standard deviation of the group's rewards, dividing by `g`, or by `g - 1` when `sample` -/
def groupStd (sample : Bool) {g : Nat} (reward : Tensor α [g]) : α :=
  let m := groupMean reward
  MathFunctions.sqrt (Tensor.sumSpec (Tensor.ofFn fun i : Fin g => (reward[i] - m) * (reward[i] - m)) /
    ((if sample then g - 1 else g : Nat) : α))

/-- the advantage of every token of output `i`: its reward minus the group mean, divided by the
group's standard deviation when `stdNorm` -/
def advantage (v : Variants) {g : Nat} (reward : Tensor α [g]) (i : Fin g) : α :=
  if v.stdNorm then (reward[i] - groupMean reward) / groupStd v.stdSample reward
  else reward[i] - groupMean reward

/-- the importance ratio `π_θ / π_θold` of a token, from its log probabilities -/
def ratio (logp logpOld : α) : α := MathFunctions.exp (logp - logpOld)

/-- the ratio clipped to `[1 - ε, 1 + ε]` -/
def clipRatio (ε : ℚ) (r : α) : α := min (1 + (ε : α)) (max (1 - (ε : α)) r)

/-- the surrogate `min (r A) (clip r A)`, or `r A` without clipping -/
def surrogate (clip : Option ℚ) (r a : α) : α :=
  match clip with
  | some ε => min (r * a) (clipRatio ε r * a)
  | none => r * a

/-- the KL estimate `π_ref / π_θ - log (π_ref / π_θ) - 1` of a token, from its log probabilities -/
def klEstimate (logp logpRef : α) : α :=
  MathFunctions.exp (logpRef - logp) - (logpRef - logp) - 1

/-- a token's term: its surrogate, minus `β` times its KL estimate when the variant has a `β` -/
def tokenTerm (v : Variants) (logp logpOld logpRef a : α) : α :=
  match v.kl with
  | some β => surrogate v.clip (ratio logp logpOld) a - (β : α) * klEstimate logp logpRef
  | none => surrogate v.clip (ratio logp logpOld) a

/-- the GRPO objective of one group: each output's masked token terms, summed and divided by the
output's length when `lengthNorm`, averaged over the group -/
def grpoObjective (v : Variants) {g t : Nat} (logp logpOld logpRef : Tensor α [g, t])
    (reward : Tensor α [g]) (mask : Tensor α [g, t]) : Tensor α [] :=
  Tensor.scalar <| Tensor.sumSpec (Tensor.ofFn fun i : Fin g =>
    let s := Tensor.sumSpec (Tensor.ofFn fun j : Fin t =>
      mask[(i, j)] * tokenTerm v logp[(i, j)] logpOld[(i, j)] logpRef[(i, j)] (advantage v reward i))
    if v.lengthNorm then s / Tensor.sumSpec (Tensor.ofFn fun j : Fin t => mask[(i, j)]) else s) / (g : α)

/-- equation 3 as the paper writes it, with the clipping `ε` it leaves open, at the reading of the
other variants `paper` takes: population standard deviation and `β = 1/25` -/
def paperObjective (ε : ℚ) {g t : Nat} (logp logpOld logpRef : Tensor α [g, t]) (reward : Tensor α [g])
    (mask : Tensor α [g, t]) : Tensor α [] :=
  let m := Tensor.sumSpec reward / (g : α)
  let sd := MathFunctions.sqrt (Tensor.sumSpec (Tensor.ofFn fun i : Fin g => (reward[i] - m) * (reward[i] - m)) /
    (g : α))
  Tensor.scalar <| Tensor.sumSpec (Tensor.ofFn fun i : Fin g =>
    Tensor.sumSpec (Tensor.ofFn fun j : Fin t =>
      let a := (reward[i] - m) / sd
      let r := MathFunctions.exp (logp[(i, j)] - logpOld[(i, j)])
      let d := logpRef[(i, j)] - logp[(i, j)]
      mask[(i, j)] * (min (r * a) (min (1 + (ε : α)) (max (1 - (ε : α)) r) * a) -
        ((1 / 25 : ℚ) : α) * (MathFunctions.exp d - d - 1))) /
    Tensor.sumSpec (Tensor.ofFn fun j : Fin t => mask[(i, j)])) / (g : α)

/-- the Dr. GRPO objective as its paper states it: no length or standard deviation normalization,
no KL term -/
def drGrpoObjective (clip : Option ℚ) {g t : Nat} (logp logpOld : Tensor α [g, t])
    (reward : Tensor α [g]) (mask : Tensor α [g, t]) : Tensor α [] :=
  let m := Tensor.sumSpec reward / (g : α)
  Tensor.scalar <| Tensor.sumSpec (Tensor.ofFn fun i : Fin g =>
    Tensor.sumSpec (Tensor.ofFn fun j : Fin t =>
      let r := MathFunctions.exp (logp[(i, j)] - logpOld[(i, j)])
      mask[(i, j)] * match clip with
        | some ε => min (r * (reward[i] - m)) (min (1 + (ε : α)) (max (1 - (ε : α)) r) * (reward[i] - m))
        | none => r * (reward[i] - m))) / (g : α)

/-- at `paper`, with any clipping `ε`, the objective is equation 3 -/
theorem paper_eq (ε : ℚ) {g t : Nat} (logp logpOld logpRef : Tensor α [g, t]) (reward : Tensor α [g])
    (mask : Tensor α [g, t]) :
    grpoObjective { paper with clip := some ε } logp logpOld logpRef reward mask =
      paperObjective ε logp logpOld logpRef reward mask := by
  rfl

/-- info: 'RunThePaper.GRPO.paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paper_eq

/-- without length or standard deviation normalization and without the KL term the objective is
Dr. GRPO's, whichever standard deviation and clipping -/
theorem drGrpo_eq {g t : Nat} (stdSample : Bool) (clip : Option ℚ)
    (logp logpOld logpRef : Tensor α [g, t]) (reward : Tensor α [g]) (mask : Tensor α [g, t]) :
    grpoObjective ⟨false, false, stdSample, clip, none⟩ logp logpOld logpRef reward mask =
      drGrpoObjective clip logp logpOld reward mask := by
  cases clip <;> rfl

/-- info: 'RunThePaper.GRPO.drGrpo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drGrpo_eq

/-- for `ε ≥ 0` the clipped ratio lies in `[1 - ε, 1 + ε]` -/
theorem clip_bounds (ε : ℚ) (h : 0 ≤ ε) (r : ℝ) :
    1 - (ε : ℝ) ≤ clipRatio ε r ∧ clipRatio ε r ≤ 1 + (ε : ℝ) := by
  have : (0 : ℝ) ≤ ε := by exact_mod_cast h
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- info: 'RunThePaper.GRPO.clip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clip_bounds

/-- every token's KL estimate is nonnegative -/
theorem kl_nonneg (logp logpRef : ℝ) : 0 ≤ klEstimate logp logpRef := by
  have := Real.add_one_le_exp (logpRef - logp)
  show 0 ≤ Real.exp (logpRef - logp) - (logpRef - logp) - 1
  linarith

/-- info: 'RunThePaper.GRPO.kl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kl_nonneg

rtp_variant grpoObjective lengthNorm (options := [false, true]) (reason := implementation)
rtp_variant grpoObjective stdNorm (options := [false, true]) (reason := implementation)
rtp_variant grpoObjective stdSample (options := [false, true]) (reason := ambiguous)
rtp_variant grpoObjective clip (options := [some (1 / 5), none]) (reason := ambiguous)
rtp_variant grpoObjective kl (options := [some (1 / 25), none]) (reason := implementation)
rtp_defaults grpoObjective paper

rtp_clause grpoObjective "the group mean of the rewards" (kind := equation)
  (source := "sec. 4.1.2")
  (quote := "these rewards are normalized by subtracting the group average and dividing by the group standard deviation")
  (evidence := paper_supported) (lean := groupMean)
rtp_clause grpoObjective "the group standard deviation of the rewards" (kind := equation)
  (source := "sec. 4.1.2")
  (quote := "these rewards are normalized by subtracting the group average and dividing by the group standard deviation")
  (evidence := ambiguous) (variants := [stdSample]) (lean := groupStd)
rtp_clause grpoObjective "the advantage of every token of an output is its normalized reward"
  (kind := equation) (source := "sec. 4.1.2")
  (quote := "of all tokens in the output as the normalized reward")
  (evidence := paper_supported) (variants := [stdNorm]) (lean := advantage)
rtp_clause grpoObjective "the importance ratio of the current and the old policy" (kind := equation)
  (source := "sec. 4.1.1, eq. 1") (quote := "are the current and old policy models")
  (evidence := paper_supported) (lean := ratio)
rtp_clause grpoObjective "the clipped surrogate" (kind := equation) (source := "eq. 3")
  (quote := "where ε and β are hyper-parameters")
  (evidence := paper_supported) (variants := [clip]) (lean := surrogate)
rtp_clause grpoObjective "the clipping epsilon" (kind := hyperparameter) (source := "sec. 4.1.1")
  (quote := "is a clipping-related hyper-parameter introduced in PPO for stabilizing training")
  (evidence := inferred) (variants := [clip])
rtp_clause grpoObjective "the KL estimator" (kind := equation) (source := "eq. 4")
  (quote := "we estimate the KL divergence with the following unbiased estimator")
  (evidence := paper_supported) (lean := klEstimate)
rtp_clause grpoObjective "the KL term is subtracted from each token's surrogate" (kind := equation)
  (source := "eq. 3")
  (quote := "GRPO regularizes by directly adding the KL divergence between the trained policy and the reference policy to the loss")
  (evidence := paper_supported) (variants := [kl]) (lean := tokenTerm)
rtp_clause grpoObjective "the KL coefficient" (kind := hyperparameter) (source := "sec. 4.2")
  (quote := "The KL coefficient is 0.04.") (evidence := paper_supported) (variants := [kl])
rtp_clause grpoObjective "the mean over an output's tokens" (kind := equation) (source := "eq. 3")
  (quote := "then optimizes the policy model by maximizing the following objective")
  (evidence := paper_supported) (variants := [lengthNorm]) (lean := grpoObjective)
rtp_clause grpoObjective "the mean over the group's outputs" (kind := equation) (source := "eq. 3")
  (quote := "then optimizes the policy model by maximizing the following objective")
  (evidence := paper_supported) (lean := grpoObjective)
rtp_clause grpoObjective "a mask of ones and zeros marks each output's tokens, and its sum is the output's length"
  (kind := step) (source := "eq. 3") (quote := "") (evidence := inferred) (variants := [lengthNorm])
  (lean := grpoObjective)
rtp_clause grpoObjective "the advantage of a group whose rewards are all equal, which divides by a standard deviation of zero"
  (kind := constraint) (source := "sec. 4.1.2")
  (quote := "these rewards are normalized by subtracting the group average and dividing by the group standard deviation")
  (evidence := unresolved)

rtp_property grpoObjective (status := proved) (lean := paper_eq)
rtp_property grpoObjective (status := proved) (lean := drGrpo_eq)
rtp_property grpoObjective (status := proved) (lean := clip_bounds)
rtp_property grpoObjective (status := proved) (lean := kl_nonneg)

end RunThePaper.GRPO
