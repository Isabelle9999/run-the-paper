import NN.Tensor
import NN.Spec.Core.Context.Real
import RunThePaper.Artifact.Commands
import RunThePaper.Conform.Map
import RunThePaper.Spec.Common

/-!
# DPO

The loss of direct preference optimization for a batch of `b` preference pairs: each pair's margin,
the policy's log ratio of the chosen to the rejected completion less the reference's, scaled by `β`
and passed through the logistic function, whose negative logarithm is the pair's loss. The value is
the loss of every pair; the expectation over the data is the caller's. The variants are the
coefficient the paper states two values of and the two changes an implementation makes.
-/

open TorchLean Spec

namespace RunThePaper.DPO

/-- the choices of the DPO family -/
structure Variants where
  /-- the coefficient `β` of the margin -/
  beta : ℚ
  /-- drop the reference's log ratio from the margin -/
  referenceFree : Bool
  /-- the label smoothing `ε`, the weight of the reversed preference -/
  smoothing : ℚ

/-- the reading of every variant the spec takes as the paper's -/
def paper : Variants := ⟨1 / 10, false, 0⟩

variable {α : Type} [Context α]

/-- a pair's margin: the policy's chosen-minus-rejected log ratio less the reference's, or the
policy's alone when `referenceFree` -/
def margin (referenceFree : Bool) (pc pr rc rr : α) : α :=
  if referenceFree then pc - pr else (pc - pr) - (rc - rr)

/-- the logistic function `σ x = 1 / (1 + exp (-x))` -/
def sigmoid (x : α) : α := 1 / (1 + MathFunctions.exp (-x))

/-- a pair's loss at margin `h`: `-(1 - ε) log σ(βh) - ε log σ(-βh)` -/
def pairLoss (β ε : ℚ) (h : α) : α :=
  -(1 - (ε : α)) * MathFunctions.log (sigmoid ((β : α) * h)) -
    (ε : α) * MathFunctions.log (sigmoid (-((β : α) * h)))

/-- the DPO loss of every pair of the batch -/
def dpoLoss (v : Variants) {b : Nat} (logpChosen logpRejected refChosen refRejected : Tensor α [b]) :
    Tensor α [b] :=
  Tensor.ofFn fun i => pairLoss v.beta v.smoothing
    (margin v.referenceFree logpChosen[i] logpRejected[i] refChosen[i] refRejected[i])

/-- equation 7 as the paper writes it, per pair, at a coefficient `β` -/
def paperLoss (β : ℚ) {b : Nat} (logpChosen logpRejected refChosen refRejected : Tensor α [b]) :
    Tensor α [b] :=
  Tensor.ofFn fun i => -MathFunctions.log (sigmoid ((β : α) * (logpChosen[i] - refChosen[i]) -
    (β : α) * (logpRejected[i] - refRejected[i])))

/-- at `paper`, with any `β`, the loss over the reals is equation 7 -/
theorem paper_eq (β : ℚ) {b : Nat} (logpChosen logpRejected refChosen refRejected : Tensor ℝ [b]) :
    dpoLoss { paper with beta := β } logpChosen logpRejected refChosen refRejected =
      paperLoss β logpChosen logpRejected refChosen refRejected := by
  unfold dpoLoss paperLoss
  congr 1
  funext i
  simp only [pairLoss, margin, paper, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, sub_zero,
    zero_mul]
  ring_nf

/-- info: 'RunThePaper.DPO.paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paper_eq

/-- the logistic function of a value and of its negation sum to one -/
theorem sigmoid_add_neg (x : ℝ) : sigmoid x + sigmoid (-x) = 1 := by
  show 1 / (1 + Real.exp (-x)) + 1 / (1 + Real.exp (- -x)) = 1
  rw [neg_neg]
  have h : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h1 : 0 < 1 + Real.exp (-x) := by positivity
  have h2 : 0 < 1 + Real.exp x := by positivity
  field_simp
  linarith

/-- info: 'RunThePaper.DPO.sigmoid_add_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sigmoid_add_neg

/-- the reading of every variant an assignment names -/
def reading (opt : String → Option String) : Except String Variants := do
  return {
    beta := ← Common.choice opt "beta" [("1/10", 1 / 10), ("1/2", 1 / 2)]
    referenceFree := ← Common.choice opt "referenceFree" [("false", false), ("true", true)]
    smoothing := ← Common.choice opt "smoothing" [("0", 0), ("1/10", 1 / 10)] }

/-- one case read at the reading of an assignment, the batch size the shape of `logpChosen` and
every port a vector of that size, and a part of the loss on it -/
def onCase (opt : String → Option String) (ins : List (String × Vectors.Dense α))
    (part : Variants → (b : Nat) → Tensor α [b] → Tensor α [b] → Tensor α [b] → Tensor α [b] →
      Except String (Vectors.Dense α)) :
    Except String (Vectors.Dense α) := do
  let v ← reading opt
  let some [b] := (List.lookup "logpChosen" ins).map (·.shape)
    | .error "the case has no input logpChosen of one dimension"
  let pc ← Common.entries ins "logpChosen" [b]
  let pr ← Common.entries ins "logpRejected" [b]
  let rc ← Common.entries ins "refChosen" [b]
  let rr ← Common.entries ins "refRejected" [b]
  part v b (Common.vec pc) (Common.vec pr) (Common.vec rc) (Common.vec rr)

/-- the loss on one case at an assignment of the variants, a value per pair -/
def evalCase (opt : String → Option String) (ins : List (String × Vectors.Dense α)) :
    Except String (Vectors.Dense α) :=
  onCase opt ins fun v b pc pr rc rr =>
    .ok (Common.perEntry fun i : Fin b => (dpoLoss v pc pr rc rr)[i])

/-- the inputs the vectors use: a grid of small batches, and three singular cases, two pairs of
margin zero, a margin of `21` (`20` without the reference's term) and a reversed preference of
margin `-3` (`-2`), where every variant's options give different losses -/
def vectors : Vectors.Inputs where
  grid := {
    name := "small batches"
    sizes := [("b", [1, 2, 3])]
    ports := [
      { name := "logpChosen", shape := ["b"], values := [-2, -1, -1 / 2, 0] },
      { name := "logpRejected", shape := ["b"], values := [-2, -1, -1 / 2, 0] },
      { name := "refChosen", shape := ["b"], values := [-2, -1, -1 / 2, 0] },
      { name := "refRejected", shape := ["b"], values := [-2, -1, -1 / 2, 0] }]
    seed := 5 }
  singular := [
    ("equal margins", [("logpChosen", ⟨[2], #[-1, -2]⟩), ("logpRejected", ⟨[2], #[-1, -2]⟩),
      ("refChosen", ⟨[2], #[-1, 0]⟩), ("refRejected", ⟨[2], #[-1, 0]⟩)]),
    ("a large margin", [("logpChosen", ⟨[1], #[0]⟩), ("logpRejected", ⟨[1], #[-20]⟩),
      ("refChosen", ⟨[1], #[-1]⟩), ("refRejected", ⟨[1], #[0]⟩)]),
    ("a reversed preference", [("logpChosen", ⟨[1], #[-2]⟩), ("logpRejected", ⟨[1], #[0]⟩),
      ("refChosen", ⟨[1], #[0]⟩), ("refRejected", ⟨[1], #[-1]⟩)])]
  eval := fun {_} [_] => evalCase

rtp_variant dpoLoss beta (options := [1 / 10, 1 / 2]) (reason := stated)
rtp_variant dpoLoss referenceFree (options := [false, true]) (reason := implementation)
rtp_variant dpoLoss smoothing (options := [0, 1 / 10]) (reason := implementation)
rtp_defaults dpoLoss paper
rtp_vectors_inputs dpoLoss vectors

rtp_clause dpoLoss "the margin of a pair: the policy's log ratio of the chosen to the rejected completion less the reference's"
  (kind := equation) (source := "sec. 4, eq. 7")
  (quote := "is the reward implicitly defined by the language model")
  (evidence := paper_supported) (variants := [referenceFree]) (lean := margin)
rtp_clause dpoLoss "the logistic function" (kind := definition) (source := "sec. 3, eq. 2")
  (quote := "where σ is the logistic function.") (evidence := delegated) (lean := sigmoid)
rtp_clause dpoLoss "the loss of a pair is the negative log of the logistic function of its scaled margin"
  (kind := equation) (source := "sec. 4, eq. 7")
  (quote := "Analogous to the reward modeling approach (i.e. Eq. 2), our policy objective becomes:")
  (evidence := paper_supported) (variants := [smoothing]) (lean := pairLoss)
rtp_clause dpoLoss "the coefficient β" (kind := hyperparameter) (source := "app. B")
  (quote := "Unless noted otherwise, we use a β = 0.1, batch size of 64 and the RMSprop optimizer with a learning rate of 1e-6 by default.")
  (evidence := paper_supported) (variants := [beta])

/-- the sub-computations of the loss, each with the clause it realizes and the clauses it
consumes, each evaluated by the definition's own functions -/
def clauses : Conform.ClauseMap where
  entries := [
    ⟨1, [], fun {_} [_] opt ins => onCase opt ins fun v b pc pr rc rr =>
      .ok (Common.perEntry fun i : Fin b => margin v.referenceFree pc[i] pr[i] rc[i] rr[i])⟩,
    ⟨4, [1], fun {α} [_] opt ins => onCase opt ins fun v b pc pr rc rr =>
      .ok (Common.perEntry fun i : Fin b =>
        (v.beta : α) * margin v.referenceFree pc[i] pr[i] rc[i] rr[i])⟩,
    ⟨2, [1, 4], fun {α} [_] opt ins => onCase opt ins fun v b pc pr rc rr =>
      .ok (Common.perEntry fun i : Fin b =>
        sigmoid ((v.beta : α) * margin v.referenceFree pc[i] pr[i] rc[i] rr[i]))⟩,
    ⟨3, [1, 2], fun {_} [_] opt ins => onCase opt ins fun v b pc pr rc rr =>
      .ok (Common.perEntry fun i : Fin b => (dpoLoss v pc pr rc rr)[i])⟩]

rtp_clause_map dpoLoss clauses

rtp_property dpoLoss (status := proved) (lean := paper_eq)
rtp_property dpoLoss (status := proved) (lean := sigmoid_add_neg)

end RunThePaper.DPO
