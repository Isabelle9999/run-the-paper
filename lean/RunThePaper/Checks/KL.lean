import RunThePaper.Spec.KL
import RunThePaper.Vectors.Bind

/-!
# Checks of the KL estimator spec

The records of `klEstimate` are pinned: a change to a variant, a clause's evidence or a property
changes this output and fails the build. The refuted property shows the proposition its theorem
negates. The registry's KL entry is read out of the definition's records: its inputs are the
constant `rtp_vectors_inputs` names.
-/

section
open RunThePaper.KL

/--
info: {"default":"3","id":"rtp:RunThePaper.KL.klEstimate:v:estimator","options":["1","2","3"],"reason":"stated"}
{"default":"false","id":"rtp:RunThePaper.KL.klEstimate:v:clamp","options":["false","true"],"reason":"implementation"}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c1","kind":"definition","lean":"RunThePaper.KL.logRatio","source":{"locator":"code, line 7","quoteHash":"fe7f1fd91c5d555d261a42f7610104ff2ee70e4b33162533d01bb698be28718b"},"text":"the log ratio of a token: the reference's log probability less the policy's","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c2","kind":"equation","lean":"RunThePaper.KL.k1","source":{"locator":"code, line 8","quoteHash":"9d47bafdf4fb8882a3931367aedcbb03d221fe40f1dcf44145d1df2c9cb62d6f"},"text":"k1 is the negated log ratio","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c3","kind":"equation","lean":"RunThePaper.KL.k2","source":{"locator":"code, line 9","quoteHash":"e6885bfe1c6aa6072b3f6977cf2a61bf88ce0853cfcf62bea8d246451795c0d5"},"text":"k2 is half the square of the log ratio","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c4","kind":"equation","lean":"RunThePaper.KL.k3","source":{"locator":"code, line 10","quoteHash":"dd80a3ca30bd5058e006b724b1b61283053266a121c21d40cf8ac54082db93c1"},"text":"k3 is the ratio less one less the log ratio","variants":["rtp:RunThePaper.KL.klEstimate:v:clamp"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c5","kind":"step","lean":"RunThePaper.KL.estimate","source":{"locator":"par. 15","quoteHash":"37865cfee6c368bce99396602bd05ef6393088e097a2ee0fd7fe272a3d241c26"},"text":"the estimate of a token is one of the three estimators","variants":["rtp:RunThePaper.KL.klEstimate:v:estimator"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.KL.klEstimate:c6","kind":"hyperparameter","lean":null,"source":{"locator":"par. 18","quoteHash":"d9e2b160acf0efebaf1a0b784973081bc732364c936e62d507503ce5976e74b6"},"text":"the estimator k3","variants":["rtp:RunThePaper.KL.klEstimate:v:estimator"]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.KL.klEstimate:p1","lean":"RunThePaper.KL.paper_eq","statement":"∀ {g t : ℕ} (logp logpRef : TorchLean.Tensor ℝ [g, t]), RunThePaper.KL.klEstimate RunThePaper.KL.paper logp logpRef = RunThePaper.KL.paperEstimate logp logpRef","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.KL.klEstimate:p2","lean":"RunThePaper.KL.k2_nonneg","statement":"∀ (logp logpRef : ℝ), (0 : ℝ) ≤ RunThePaper.KL.k2 logp logpRef","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.KL.klEstimate:p3","lean":"RunThePaper.KL.k3_nonneg","statement":"∀ (clamp : Bool) (logp logpRef : ℝ), (0 : ℝ) ≤ RunThePaper.KL.k3 clamp logp logpRef","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.KL.klEstimate:p4","lean":"RunThePaper.KL.k3_ne_k1","statement":"∃ clamp, ∀ (logp logpRef : ℝ), RunThePaper.KL.k3 clamp logp logpRef = RunThePaper.KL.k1 logp logpRef","status":"refuted"}
-/
#guard_msgs in #rtp_entries klEstimate

end

open Lean Meta RunThePaper RunThePaper.Vectors

/-- the KL estimator entry of the registry -/
def klLinked : Option Linked := registry.lookup "rtp:kl-estimators"

example : klLinked.map (·.inputs) = some KL.vectors := rfl

/-- info: the registry links RunThePaper.KL.vectors, the inputs RunThePaper.KL.klEstimate records -/
#guard_msgs in
#eval show MetaM Unit from do
  let some l := klLinked | throwError "the registry links no rtp:kl-estimators"
  let es := Artifact.declared (← getEnv) l.decl
  unless es.any (· == .inputs l.inputsName) do
    throwError "{l.inputsName} is not the inputs {l.decl} records"
  logInfo m!"the registry links {l.inputsName}, the inputs {l.decl} records"

/-- info: [(estimator, [1, 2, 3]), (clamp, [false, true])] -/
#guard_msgs in
#eval IO.println (klLinked.map recorded |>.getD [])
