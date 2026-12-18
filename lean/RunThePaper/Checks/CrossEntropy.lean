import RunThePaper.Spec.CrossEntropy
import RunThePaper.Vectors.Bind

/-!
# Checks of the cross-entropy spec

The records of `crossEntropy` are pinned: a change to a variant, a clause's evidence or a property
changes this output and fails the build. The registry's cross-entropy entry is read out of the
definition's records: its inputs are the constant `rtp_vectors_inputs` names.
-/

section
open RunThePaper.CrossEntropy

/--
info: {"default":"1/10","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:v:smoothing","options":["1/10","0"],"reason":"stated"}
{"default":"false","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:v:others","options":["false","true"],"reason":"implementation"}
{"default":"true","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:v:mean","options":["true","false"],"reason":"implementation"}
{"evidence":"paper_supported","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c1","kind":"definition","lean":"RunThePaper.CrossEntropy.softmax","source":{"locator":"sec. 7","quoteHash":"8671eac89fe1ab92aeb3ff4dd5361fafbbc32b8466f0faca0629198c55542238"},"text":"the probability of each label is the softmax of the logits","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c2","kind":"equation","lean":"RunThePaper.CrossEntropy.smoothed","source":{"locator":"sec. 7","quoteHash":"aa185e1ad2ff3bebb5ab22cf0c05ad81080ad2e8c34fcd96e5b9466e955d7bfe"},"text":"the smoothed label distribution mixes the ground-truth distribution with a fixed one, with weights 1 - ε and ε","variants":["rtp:RunThePaper.CrossEntropy.crossEntropy:v:smoothing"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c3","kind":"equation","lean":"RunThePaper.CrossEntropy.uniform","source":{"locator":"sec. 7","quoteHash":"532e4331fd116a61add1cce5db89a0bdc1c124323ef128b551e2fc18e57d1498"},"text":"the fixed distribution is uniform over the labels","variants":["rtp:RunThePaper.CrossEntropy.crossEntropy:v:others"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c4","kind":"hyperparameter","lean":null,"source":{"locator":"sec. 7","quoteHash":"d123446ffac3187037a21bfb43fb9928cb089fcfc08e87656460e43dc8124dc8"},"text":"the smoothing ε","variants":["rtp:RunThePaper.CrossEntropy.crossEntropy:v:smoothing"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c5","kind":"equation","lean":"RunThePaper.CrossEntropy.rowLoss","source":{"locator":"sec. 7","quoteHash":"2de4be25b6778c2e7e46310d2985edaa5c63db7936d46b7b0d7310c7e84775bd"},"text":"the loss of an example is the cross-entropy of its smoothed label distribution and the softmax","variants":[]}
{"evidence":"inferred","id":"rtp:RunThePaper.CrossEntropy.crossEntropy:c6","kind":"step","lean":"RunThePaper.CrossEntropy.reduce","source":{"locator":"sec. 7","quoteHash":"2de4be25b6778c2e7e46310d2985edaa5c63db7936d46b7b0d7310c7e84775bd"},"text":"the loss of a batch is the mean of its examples' losses","variants":["rtp:RunThePaper.CrossEntropy.crossEntropy:v:mean"]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.CrossEntropy.crossEntropy:p1","lean":"RunThePaper.CrossEntropy.paper_eq","statement":"∀ {α : Type} [inst : Context α] {n c : ℕ} (logits target : TorchLean.Tensor α [n, c]), RunThePaper.CrossEntropy.crossEntropy RunThePaper.CrossEntropy.paper logits target = RunThePaper.CrossEntropy.paperLoss logits target","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.CrossEntropy.crossEntropy:p2","lean":"RunThePaper.CrossEntropy.smoothing_zero","statement":"∀ (others : Bool) {n c : ℕ} (logits target : TorchLean.Tensor ℝ [n, c]) (i : Fin n), RunThePaper.CrossEntropy.rowLoss (0 : ℚ) others logits target i = -(TorchLean.Tensor.ofFn fun k => target[(i, k)] * FloatLib.Numerics.MathFunctions.log (RunThePaper.CrossEntropy.softmax logits i k)).sumSpec","status":"proved"}
-/
#guard_msgs in #rtp_entries crossEntropy

end

open Lean Meta RunThePaper RunThePaper.Vectors

/-- the cross-entropy entry of the registry -/
def ceLinked : Option Linked := registry.lookup "rtp:cross-entropy"

example : ceLinked.map (·.inputs) = some CrossEntropy.vectors := rfl

/-- info: the registry links RunThePaper.CrossEntropy.vectors, the inputs RunThePaper.CrossEntropy.crossEntropy records -/
#guard_msgs in
#eval show MetaM Unit from do
  let some l := ceLinked | throwError "the registry links no rtp:cross-entropy"
  let es := Artifact.declared (← getEnv) l.decl
  unless es.any (· == .inputs l.inputsName) do
    throwError "{l.inputsName} is not the inputs {l.decl} records"
  logInfo m!"the registry links {l.inputsName}, the inputs {l.decl} records"

/-- info: [(smoothing, [1/10, 0]), (others, [false, true]), (mean, [true, false])] -/
#guard_msgs in
#eval IO.println (ceLinked.map recorded |>.getD [])
