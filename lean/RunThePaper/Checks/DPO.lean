import RunThePaper.Spec.DPO
import RunThePaper.Vectors.Bind

/-!
# Checks of the DPO spec

The records of `dpoLoss` are pinned: a change to a variant, a clause's evidence or a property
changes this output and fails the build. The registry's DPO entry is read out of the definition's
records: its inputs are the constant `rtp_vectors_inputs` names.
-/

section
open RunThePaper.DPO

/--
info: {"default":"1/10","id":"rtp:RunThePaper.DPO.dpoLoss:v:beta","options":["1/10","1/2"],"reason":"stated"}
{"default":"false","id":"rtp:RunThePaper.DPO.dpoLoss:v:referenceFree","options":["false","true"],"reason":"implementation"}
{"default":"0","id":"rtp:RunThePaper.DPO.dpoLoss:v:smoothing","options":["0","1/10"],"reason":"implementation"}
{"evidence":"paper_supported","id":"rtp:RunThePaper.DPO.dpoLoss:c1","kind":"equation","lean":"RunThePaper.DPO.margin","source":{"locator":"sec. 4, eq. 7","quoteHash":"6d9ef6e399961faf1999383dbe7b9d0e547542bb0ac90735cef18c636a2b18f7"},"text":"the margin of a pair: the policy's log ratio of the chosen to the rejected completion less the reference's","variants":["rtp:RunThePaper.DPO.dpoLoss:v:referenceFree"]}
{"evidence":"delegated","id":"rtp:RunThePaper.DPO.dpoLoss:c2","kind":"definition","lean":"RunThePaper.DPO.sigmoid","source":{"locator":"sec. 3, eq. 2","quoteHash":"6c737fff339dbdad2091cf97daaf1c1603c5520a1a7074e7defbbc10ed14d95f"},"text":"the logistic function","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.DPO.dpoLoss:c3","kind":"equation","lean":"RunThePaper.DPO.pairLoss","source":{"locator":"sec. 4, eq. 7","quoteHash":"c84e801428e877ecaf8654a4564085176cc7dfd1787365279270df5719cdb379"},"text":"the loss of a pair is the negative log of the logistic function of its scaled margin","variants":["rtp:RunThePaper.DPO.dpoLoss:v:smoothing"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.DPO.dpoLoss:c4","kind":"hyperparameter","lean":null,"source":{"locator":"app. B","quoteHash":"21b6aee627ba606015fcca41f52600b496ffdcad91db33e4cce83b417484b2e7"},"text":"the coefficient β","variants":["rtp:RunThePaper.DPO.dpoLoss:v:beta"]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.DPO.dpoLoss:p1","lean":"RunThePaper.DPO.paper_eq","statement":"∀ (β : ℚ) {b : ℕ} (logpChosen logpRejected refChosen refRejected : TorchLean.Tensor ℝ [b]),\n  RunThePaper.DPO.dpoLoss\n      (have __src := RunThePaper.DPO.paper;\n      { beta := β, referenceFree := __src.referenceFree, smoothing := __src.smoothing })\n      logpChosen logpRejected refChosen refRejected =\n    RunThePaper.DPO.paperLoss β logpChosen logpRejected refChosen refRejected","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.DPO.dpoLoss:p2","lean":"RunThePaper.DPO.sigmoid_add_neg","statement":"∀ (x : ℝ), RunThePaper.DPO.sigmoid x + RunThePaper.DPO.sigmoid (-x) = (1 : ℝ)","status":"proved"}
-/
#guard_msgs in #rtp_entries dpoLoss

end

open Lean Meta RunThePaper RunThePaper.Vectors

/-- the DPO entry of the registry -/
def dpoLinked : Option Linked := registry.lookup "rtp:dpo"

example : dpoLinked.map (·.inputs) = some DPO.vectors := rfl

/-- info: the registry links RunThePaper.DPO.vectors, the inputs RunThePaper.DPO.dpoLoss records -/
#guard_msgs in
#eval show MetaM Unit from do
  let some l := dpoLinked | throwError "the registry links no rtp:dpo"
  let es := Artifact.declared (← getEnv) l.decl
  unless es.any (· == .inputs l.inputsName) do
    throwError "{l.inputsName} is not the inputs {l.decl} records"
  logInfo m!"the registry links {l.inputsName}, the inputs {l.decl} records"

/-- info: [(beta, [1/10, 1/2]), (referenceFree, [false, true]), (smoothing, [0, 1/10])] -/
#guard_msgs in
#eval IO.println (dpoLinked.map recorded |>.getD [])
