import NN.Tensor
import NN.Spec.Core.Context.Real
import RunThePaper.Artifact.Commands
import RunThePaper.Conform.Map
import RunThePaper.Spec.Common

/-!
# Cross-entropy with label smoothing

The cross-entropy loss of a batch of `n` examples over `c` classes with label-smoothing
regularization: each row's softmax of its logits, the row's target mixed with a fixed distribution
`u` by the smoothing `ε`, `q′ = (1 - ε) q + ε u`, the cross-entropy `-Σ q′(k) log p(k)` of the row,
and the mean over the batch. The target is a distribution per row, one-hot in the paper. The
variants are the smoothing the paper states and the two changes an implementation makes: the mass
`ε` spread over the `c - 1` classes the target leaves out instead of all `c`, and the batch summed
instead of averaged.
-/

open TorchLean Spec

namespace RunThePaper.CrossEntropy

/-- the choices of the cross-entropy family -/
structure Variants where
  /-- the smoothing `ε` -/
  smoothing : ℚ
  /-- spread the mass `ε` over the classes the target leaves out, `(1 - q(k)) / (c - 1)`, instead
  of uniformly over all `c` -/
  others : Bool
  /-- average the rows' losses over the batch, or sum them -/
  mean : Bool

/-- the reading of every variant the spec takes as the paper's -/
def paper : Variants := ⟨1 / 10, false, true⟩

variable {α : Type} [Context α]

/-- the softmax of row `i` at class `k`: its exponential over the sum of the row's exponentials -/
def softmax {n c : Nat} (z : Tensor α [n, c]) (i : Fin n) (k : Fin c) : α :=
  MathFunctions.exp z[(i, k)] / Tensor.sumSpec (Tensor.ofFn fun j : Fin c => MathFunctions.exp z[(i, j)])

/-- the distribution `u` the mass `ε` is spread by, at class `k` of row `i`: `1 / c`, or, when
`others`, the target's missing mass `(1 - q(k)) / (c - 1)`, which spreads it over the `c - 1`
classes a one-hot row leaves out -/
def uniform (others : Bool) {n c : Nat} (q : Tensor α [n, c]) (i : Fin n) (k : Fin c) : α :=
  if others then (1 - q[(i, k)]) / ((c - 1 : Nat) : α) else 1 / (c : α)

/-- the smoothed label distribution `q′(k) = (1 - ε) q(k) + ε u(k)` -/
def smoothed (ε : ℚ) (others : Bool) {n c : Nat} (q : Tensor α [n, c]) (i : Fin n) (k : Fin c) : α :=
  (1 - (ε : α)) * q[(i, k)] + (ε : α) * uniform others q i k

/-- the cross-entropy of row `i`: `-Σ q′(k) log p(k)` -/
def rowLoss (ε : ℚ) (others : Bool) {n c : Nat} (z q : Tensor α [n, c]) (i : Fin n) : α :=
  -Tensor.sumSpec (Tensor.ofFn fun k : Fin c =>
    smoothed ε others q i k * MathFunctions.log (softmax z i k))

/-- the reduction over the batch: the mean, or the sum -/
def reduce (mean : Bool) {n : Nat} (x : Tensor α [n]) : α :=
  if mean then Common.mean x else Tensor.sumSpec x

/-- the label-smoothed cross-entropy of a batch -/
def crossEntropy (v : Variants) {n c : Nat} (logits target : Tensor α [n, c]) : Tensor α [] :=
  Tensor.scalar <| reduce v.mean (Tensor.ofFn fun i : Fin n => rowLoss v.smoothing v.others logits target i)

/-- label-smoothing regularization as the text writes it, `q′(k) = (1 - ε) δ + ε / K` at
`ε = 1/10`, the loss of each example its cross-entropy with `q′`, averaged over the batch -/
def paperLoss {n c : Nat} (logits target : Tensor α [n, c]) : Tensor α [] :=
  Tensor.scalar <| Common.mean (Tensor.ofFn fun i : Fin n =>
    -Tensor.sumSpec (Tensor.ofFn fun k : Fin c =>
      ((1 - ((1 / 10 : ℚ) : α)) * target[(i, k)] + ((1 / 10 : ℚ) : α) * (1 / (c : α))) *
        MathFunctions.log (softmax logits i k)))

/-- at `paper`, the loss is label-smoothing regularization as the text writes it -/
theorem paper_eq {n c : Nat} (logits target : Tensor α [n, c]) :
    crossEntropy paper logits target = paperLoss logits target := by
  rfl

/-- info: 'RunThePaper.CrossEntropy.paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paper_eq

/-- at `ε = 0`, either spreading, each row's loss over the reals is the plain cross-entropy
`-Σ q(k) log p(k)` -/
theorem smoothing_zero (others : Bool) {n c : Nat} (logits target : Tensor ℝ [n, c]) (i : Fin n) :
    rowLoss 0 others logits target i =
      -Tensor.sumSpec (Tensor.ofFn fun k : Fin c =>
        target[(i, k)] * MathFunctions.log (softmax logits i k)) := by
  simp only [rowLoss, smoothed, Rat.cast_zero, sub_zero, one_mul, zero_mul, add_zero]

/-- info: 'RunThePaper.CrossEntropy.smoothing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smoothing_zero

/-- the reading of every variant an assignment names -/
def reading (opt : String → Option String) : Except String Variants := do
  return {
    smoothing := ← Common.choice opt "smoothing" [("1/10", 1 / 10), ("0", 0)]
    others := ← Common.choice opt "others" [("false", false), ("true", true)]
    mean := ← Common.choice opt "mean" [("true", true), ("false", false)] }

/-- one case read at the reading of an assignment, the rows and classes the shape of `logits` and
both ports matrices of that shape, and a part of the loss on it -/
def onCase (opt : String → Option String) (ins : List (String × Vectors.Dense α))
    (part : Variants → (n c : Nat) → Tensor α [n, c] → Tensor α [n, c] →
      Except String (Vectors.Dense α)) :
    Except String (Vectors.Dense α) := do
  let v ← reading opt
  let some [n, c] := (List.lookup "logits" ins).map (·.shape)
    | .error "the case has no input logits of two dimensions"
  let z ← Common.entries ins "logits" [n, c]
  let q ← Common.entries ins "target" [n, c]
  part v n c (Common.mat z) (Common.mat q)

/-- the loss on one case at an assignment of the variants, the one entry of a tensor of rank zero -/
def evalCase (opt : String → Option String) (ins : List (String × Vectors.Dense α)) :
    Except String (Vectors.Dense α) :=
  onCase opt ins fun v _ _ z q => .ok ⟨[], #[Tensor.item (crossEntropy v z q)]⟩

/-- the inputs the vectors use: a grid of small batches, one-hot rows as the paper's targets,
rows of equal logits, where every row's loss is `log c`, and a gap of `20` between two logits with
the target on the smaller -/
def vectors : Vectors.Inputs where
  grid := {
    name := "small batches"
    sizes := [("n", [1, 2]), ("c", [2, 3])]
    ports := [
      { name := "logits", shape := ["n", "c"], values := [-2, -1, 0, 1] },
      { name := "target", shape := ["n", "c"], values := [0, 1 / 2, 1] }]
    seed := 13 }
  singular := [
    ("one-hot rows", [("logits", ⟨[2, 3], #[1, 0, -1, -2, 0, 1]⟩),
      ("target", ⟨[2, 3], #[1, 0, 0, 0, 1, 0]⟩)]),
    ("equal logits", [("logits", ⟨[2, 2], #[0, 0, 1, 1]⟩), ("target", ⟨[2, 2], #[1, 0, 0, 1]⟩)]),
    ("a large logit gap", [("logits", ⟨[1, 2], #[20, 0]⟩), ("target", ⟨[1, 2], #[0, 1]⟩)])]
  eval := fun {_} [_] => evalCase

rtp_variant crossEntropy smoothing (options := [1 / 10, 0]) (reason := stated)
rtp_variant crossEntropy others (options := [false, true]) (reason := implementation)
rtp_variant crossEntropy mean (options := [true, false]) (reason := implementation)
rtp_defaults crossEntropy paper
rtp_vectors_inputs crossEntropy vectors

rtp_clause crossEntropy "the probability of each label is the softmax of the logits"
  (kind := definition) (source := "sec. 7")
  (quote := "For each training example x, our model computes the probability of each label")
  (evidence := paper_supported) (lean := softmax)
rtp_clause crossEntropy "the smoothed label distribution mixes the ground-truth distribution with a fixed one, with weights 1 - ε and ε"
  (kind := equation) (source := "sec. 7")
  (quote := "which is a mixture of the original ground-truth distribution")
  (evidence := paper_supported) (variants := [smoothing]) (lean := smoothed)
rtp_clause crossEntropy "the fixed distribution is uniform over the labels" (kind := equation)
  (source := "sec. 7") (quote := "In our experiments, we used the uniform distribution")
  (evidence := paper_supported) (variants := [others]) (lean := uniform)
rtp_clause crossEntropy "the smoothing ε" (kind := hyperparameter) (source := "sec. 7")
  (quote := "In our ImageNet experiments with K = 1000 classes, we used u(k) = 1/1000 and ϵ = 0.1.")
  (evidence := paper_supported) (variants := [smoothing])
rtp_clause crossEntropy "the loss of an example is the cross-entropy of its smoothed label distribution and the softmax"
  (kind := equation) (source := "sec. 7")
  (quote := "We define the loss for the example as the cross entropy")
  (evidence := paper_supported) (lean := rowLoss)
rtp_clause crossEntropy "the loss of a batch is the mean of its examples' losses" (kind := step)
  (source := "sec. 7") (quote := "We define the loss for the example as the cross entropy")
  (evidence := inferred) (variants := [mean]) (lean := reduce)

/-- the sub-computations of the loss, each with the clause it realizes and the clauses it
consumes, each evaluated by the definition's own functions -/
def clauses : Conform.ClauseMap where
  entries := [
    ⟨1, [], fun {_} [_] opt ins => onCase opt ins fun _ n c z _ =>
      .ok (Common.perRow fun (i : Fin n) (k : Fin c) => softmax z i k)⟩,
    ⟨3, [], fun {_} [_] opt ins => onCase opt ins fun v n c _ q =>
      .ok (Common.perRow fun (i : Fin n) (k : Fin c) => uniform v.others q i k)⟩,
    ⟨4, [3], fun {α} [_] opt ins => onCase opt ins fun v n c _ q =>
      .ok (Common.perRow fun (i : Fin n) (k : Fin c) =>
        (v.smoothing : α) * uniform v.others q i k)⟩,
    ⟨2, [3, 4], fun {_} [_] opt ins => onCase opt ins fun v n c _ q =>
      .ok (Common.perRow fun (i : Fin n) (k : Fin c) => smoothed v.smoothing v.others q i k)⟩,
    ⟨5, [1, 2], fun {_} [_] opt ins => onCase opt ins fun v n _ z q =>
      .ok (Common.perEntry fun i : Fin n => rowLoss v.smoothing v.others z q i)⟩,
    ⟨6, [5], fun {_} [_] opt ins => onCase opt ins fun v _ _ z q =>
      .ok ⟨[], #[Tensor.item (crossEntropy v z q)]⟩⟩]

rtp_clause_map crossEntropy clauses

rtp_property crossEntropy (status := proved) (lean := paper_eq)
rtp_property crossEntropy (status := proved) (lean := smoothing_zero)

end RunThePaper.CrossEntropy
