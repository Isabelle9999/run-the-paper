import RunThePaper.Spec.PPO
import RunThePaper.Vectors.Bind

/-!
# Checks of the PPO-clip spec

The records of `ppoObjective` are pinned: a change to a variant, a clause's evidence or a property
changes this output and fails the build. The registry's PPO-clip entry is read out of the
definition's records: its inputs are the constant `rtp_vectors_inputs` names.
-/

section
open RunThePaper.PPO

/--
info: {"default":"1/5","id":"rtp:RunThePaper.PPO.ppoObjective:v:clip","options":["1/10","1/5","3/10"],"reason":"stated"}
{"default":"1","id":"rtp:RunThePaper.PPO.ppoObjective:v:vfCoef","options":["1","1/2","1/4"],"reason":"implementation"}
{"default":"false","id":"rtp:RunThePaper.PPO.ppoObjective:v:normAdv","options":["false","true"],"reason":"implementation"}
{"default":"false","id":"rtp:RunThePaper.PPO.ppoObjective:v:valueClip","options":["false","true"],"reason":"implementation"}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c1","kind":"equation","lean":"RunThePaper.PPO.clipRatio","source":{"locator":"sec. 3, eq. 7","quoteHash":"9b4ba954778bf4b32b03335b3c80c3cf81d498e88b73134bb52cd1f1eaf5180f"},"text":"the probability ratio is clipped to the interval from 1 - ε to 1 + ε","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c2","kind":"equation","lean":"RunThePaper.PPO.surrogate","source":{"locator":"sec. 3, eq. 7","quoteHash":"af68ac9ea38eadb5c897b942ada7a7457dae73fa85c0f4f4dbeba02d2ed36f2d"},"text":"the surrogate is the smaller of the unclipped and the clipped ratio times the advantage","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c3","kind":"hyperparameter","lean":null,"source":{"locator":"sec. 3","quoteHash":"621f0f1016efe7ca2268cb9cf13b670953dbe5a5964817897df7deea8e6d0ca1"},"text":"the clipping ε","variants":["rtp:RunThePaper.PPO.ppoObjective:v:clip"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c4","kind":"equation","lean":"RunThePaper.PPO.batchMean","source":{"locator":"sec. 2.1","quoteHash":"109774796e9c3022faa6bcff174619b17e45ef114f9fc783da1fce17ec2851c3"},"text":"the expectation is the empirical average over the batch","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c5","kind":"step","lean":"RunThePaper.PPO.adv","source":{"locator":"sec. 5, alg. 1","quoteHash":"27e1c9ca4c555077925a2f7f929e5e536736f338e18390eeadacccb8fac05604"},"text":"the advantage of a sample is its advantage estimate","variants":["rtp:RunThePaper.PPO.ppoObjective:v:normAdv"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c6","kind":"equation","lean":"RunThePaper.PPO.valueLoss","source":{"locator":"sec. 5, eq. 9","quoteHash":"0e352c7011d5862c4c0e61888afdfb2d4983c830da05c27a9e56f473a15b99ef"},"text":"the value loss is the squared error of the value against its target","variants":["rtp:RunThePaper.PPO.ppoObjective:v:valueClip"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c7","kind":"equation","lean":"RunThePaper.PPO.ppoObjective","source":{"locator":"sec. 5, eq. 9","quoteHash":"e15c6decd85cb9e54c182dc1b53e25e0b2fad257d29ea66164fc8cd3a5b9f88d"},"text":"each sample's term is its surrogate less c₁ times its value loss","variants":["rtp:RunThePaper.PPO.ppoObjective:v:vfCoef"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.PPO.ppoObjective:c8","kind":"hyperparameter","lean":null,"source":{"locator":"app. A, table 5","quoteHash":"246662a0e08b78e16e90bf11dc27e423afff047c0a9d204507f5e4152e348a0e"},"text":"the value coefficient c₁","variants":["rtp:RunThePaper.PPO.ppoObjective:v:vfCoef"]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.PPO.ppoObjective:p1","lean":"RunThePaper.PPO.paper_eq","statement":"∀ {α : Type} [inst : Context α] (ε c₁ : ℚ) {n : ℕ} (advantage ratio value valueOld returns : TorchLean.Tensor α [n]),\n  RunThePaper.PPO.ppoObjective\n      (have __src := RunThePaper.PPO.paper;\n      { clip := ε, vfCoef := c₁, normAdv := __src.normAdv, valueClip := __src.valueClip })\n      advantage ratio value valueOld returns =\n    RunThePaper.PPO.paperObjective ε c₁ advantage ratio value returns","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.PPO.ppoObjective:p2","lean":"RunThePaper.PPO.surrogate_le","statement":"∀ (ε : ℚ) (r a : ℝ), RunThePaper.PPO.surrogate ε r a ≤ r * a","status":"proved"}
-/
#guard_msgs in #rtp_entries ppoObjective

end

open Lean Meta RunThePaper RunThePaper.Vectors

/-- the PPO-clip entry of the registry -/
def ppoLinked : Option Linked := registry.lookup "rtp:ppo-clip"

example : ppoLinked.map (·.inputs) = some PPO.vectors := rfl

/-- info: the registry links RunThePaper.PPO.vectors, the inputs RunThePaper.PPO.ppoObjective records -/
#guard_msgs in
#eval show MetaM Unit from do
  let some l := ppoLinked | throwError "the registry links no rtp:ppo-clip"
  let es := Artifact.declared (← getEnv) l.decl
  unless es.any (· == .inputs l.inputsName) do
    throwError "{l.inputsName} is not the inputs {l.decl} records"
  logInfo m!"the registry links {l.inputsName}, the inputs {l.decl} records"

/-- info: [(clip, [1/10, 1/5, 3/10]), (vfCoef, [1, 1/2, 1/4]), (normAdv, [false, true]), (valueClip, [false, true])] -/
#guard_msgs in
#eval IO.println (ppoLinked.map recorded |>.getD [])
