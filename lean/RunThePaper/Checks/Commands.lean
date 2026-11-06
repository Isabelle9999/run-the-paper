import RunThePaper.Artifact.Commands

/-!
# Checks of the `rtp_*` commands

A fixture definition over tensors records two variants, two clauses and three properties, pinned
through `#rtp_entries`; each rule a command enforces refuses one case, and a refused command
records nothing.
-/

open TorchLean RunThePaper.Artifact

namespace RunThePaper.Checks

/-- the choices of the fixture -/
structure Fixture.Variants where
  /-- a choice the fixture records -/
  scale : Bool
  /-- a choice with no default -/
  clip : Option ℚ
  /-- a field no variant names -/
  mode : Bool

/-- a step of the fixture -/
def keep {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a definition over tensors to record against -/
def fixture {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := keep x

/-- the fixture returns its input -/
theorem fixture_eq {g : Nat} (v : Fixture.Variants) (x : Tensor ℚ [g]) : fixture v x = x := rfl

/-- the step keeps its input -/
theorem keep_eq {g : Nat} (x : Tensor ℚ [g]) : keep x = x := rfl

/-- a definition with no tensor -/
def plain (n : Nat) : Nat := n

/-- a theorem that does not mention the fixture -/
theorem unrelated : plain 1 = 1 := rfl

rtp_variant fixture scale (options := ["false", "true"]) (reason := ambiguous) (default := "false")
rtp_variant fixture clip (options := ["none", "some"]) (reason := stated)
rtp_clause fixture "the input passes through" (kind := equation) (source := "eq. 1")
  (quote := "y = x") (evidence := ambiguous) (variants := [scale]) => fixture
rtp_clause fixture "nothing settles the clip" (kind := step) (source := "sec. 2")
  (quote := "") (evidence := unresolved)
rtp_property fixture "the fixture is the identity" (status := proved) (lean := fixture_eq)
rtp_property fixture "the fixture is monotone" (status := stated)
rtp_property fixture "its step keeps the input" (status := proved) (lean := keep_eq)

/-- error: RunThePaper.Checks.plain is not a definition over tensors: neither an argument nor its value is a tensor -/
#guard_msgs in rtp_clause plain "x" (kind := step) (source := "s") (quote := "q") (evidence := inferred)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_property nothing "x" (status := stated)
/-- error: missing is not a field of a structure RunThePaper.Checks.fixture takes -/
#guard_msgs in rtp_variant fixture missing (options := ["a", "b"]) (reason := stated)
/-- error: variant scale of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_variant fixture scale (options := ["a", "b"]) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := ["a"]) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := ["a", "a"]) (reason := stated)
/-- error: the default c is not an option -/
#guard_msgs in rtp_variant fixture mode (options := ["a", "b"]) (reason := stated) (default := "c")
/-- error: a reason is one of ambiguous, stated, implementation -/
#guard_msgs in rtp_variant fixture mode (options := ["a", "b"]) (reason := guessed)
/-- error: a kind is one of definition, equation, constraint, step, hyperparameter -/
#guard_msgs in rtp_clause fixture "x" (kind := remark) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: an evidence status is one of paper_supported, inferred, ambiguous, unresolved, delegated -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := obvious)
/-- error: variant shift of RunThePaper.Checks.fixture is not declared -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (variants := [shift])
/-- error: an inferred clause names the variant that records the choice -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := inferred)
/-- error: an unresolved clause has no lean realization -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := unresolved) => fixture
/-- error: Unknown identifier `nothing` -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) => nothing
/-- error: a proved property names its theorem -/
#guard_msgs in rtp_property fixture "x" (status := proved)
/-- error: a refuted property names its theorem -/
#guard_msgs in rtp_property fixture "x" (status := refuted)
/-- error: a stated property names no theorem -/
#guard_msgs in rtp_property fixture "x" (status := stated) (lean := fixture_eq)
/-- error: the statement of RunThePaper.Checks.unrelated mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture "x" (status := proved) (lean := unrelated)
/-- error: RunThePaper.Checks.plain proves no proposition -/
#guard_msgs in rtp_property fixture "x" (status := proved) (lean := plain)
/-- error: a status is one of proved, stated, refuted -/
#guard_msgs in rtp_property fixture "x" (status := unknown)

/--
info: v:scale options ["false","true"], default "false", reason "ambiguous"
v:clip options ["none","some"], default null, reason "stated"
c1 "equation" "the input passes through", source "eq. 1", quote 93048ab71606dfba0786017c76c8753972e3ff4ddec8e7e40b244e8196dd5ffe, evidence "ambiguous", variants ["scale"], lean "fixture"
c2 "step" "nothing settles the clip", source "sec. 2", quote e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855, evidence "unresolved", variants [], lean null
p1 "proved" "the fixture is the identity", lean "RunThePaper.Checks.fixture_eq"
p2 "stated" "the fixture is monotone", lean null
p3 "proved" "its step keeps the input", lean "RunThePaper.Checks.keep_eq"
-/
#guard_msgs in #rtp_entries fixture

end RunThePaper.Checks
