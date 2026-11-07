import NN.Tensor
import RunThePaper.Artifact.Commands

/-!
# Checks of the `rtp_*` commands

A fixture definition over tensors records three variants, three clauses and four properties,
pinned through `#rtp_entries`; each rule a command enforces refuses one case, and a refused
command records nothing.
-/

open TorchLean RunThePaper.Artifact

namespace RunThePaper.Checks

/-- choices the fixture's variants inherit -/
structure Fixture.Base where
  /-- an inherited choice -/
  mode : Bool
  deriving Inhabited

/-- the choices of the fixture -/
structure Fixture.Variants extends Fixture.Base where
  /-- a choice the paper leaves open -/
  scale : Bool
  /-- a choice with a value -/
  clip : Option ℚ
  deriving Inhabited

/-- a step of the fixture -/
def keep {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a definition over tensors to record against -/
def fixture {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := keep x

/-- the fixture returns its input -/
theorem fixture_eq {g : Nat} (v : Fixture.Variants) (x : Tensor ℚ [g]) : fixture v x = x := rfl

/-- the step keeps its input -/
theorem keep_eq {g : Nat} (x : Tensor ℚ [g]) : keep x = x := rfl

/-- the fixture moves no input -/
theorem fixture_moves : ¬ ∀ (v : Fixture.Variants) (x : Tensor ℚ [1]), fixture v x ≠ x :=
  fun h => h default default rfl

/-- a theorem about the variants alone -/
theorem variants_scale (v : Fixture.Variants) : v.scale = true ∨ v.scale = false := by
  cases v.scale <;> simp

/-- a definition with no tensor -/
def plain (n : Nat) : Nat := n

/-- a definition whose value is no tensor -/
def count {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] × Nat := (x, g)

/-- a definition with two structures of variants -/
def twice {g : Nat} (a b : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] :=
  if a.scale && b.scale then x else x

/-- a definition with an unnamed input -/
def unnamed {g : Nat} (_ : Tensor ℚ [g]) : Tensor ℚ [g] := default

/-- a definition whose variants are not all declared -/
def halfway {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a theorem that does not mention the fixture -/
theorem unrelated : plain 1 = 1 := rfl

rtp_variant fixture scale (options := [false, true]) (default := false) (reason := ambiguous)
rtp_clause fixture "the input passes through" (kind := equation) (source := "eq. 1")
  (quote := "y = x") (evidence := ambiguous) (variants := [scale]) (lean := fixture)
rtp_clause fixture "nothing settles the clip" (kind := step) (source := "sec. 2")
  (quote := "") (evidence := unresolved)
rtp_clause fixture "the step keeps the input" (kind := step) (source := "alg. 1, line 2")
  (quote := "keep x") (evidence := paper_supported) (lean := keep)
rtp_property fixture "the fixture is the identity" (status := proved) (lean := fixture_eq)
rtp_property fixture "the fixture is monotone" (status := stated)
rtp_property fixture "its step keeps the input" (status := proved) (lean := keep_eq)
rtp_property fixture "the fixture moves some input" (status := refuted) (lean := fixture_moves)

/-- error: argument n of RunThePaper.Checks.plain is neither a tensor nor its one structure of variants -/
#guard_msgs in rtp_clause plain "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: the value of RunThePaper.Checks.count is not a tensor -/
#guard_msgs in rtp_clause count "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument b of RunThePaper.Checks.twice is neither a tensor nor its one structure of variants -/
#guard_msgs in rtp_clause twice "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: a tensor argument of RunThePaper.Checks.unnamed has no name -/
#guard_msgs in rtp_clause unnamed "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: RunThePaper.Checks.fixture_eq is not a definition -/
#guard_msgs in rtp_clause fixture_eq "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: Nat.add is declared in another module -/
#guard_msgs in rtp_clause Nat.add "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_property nothing "x" (status := stated)
/-- error: missing is not a field of the variants of RunThePaper.Checks.fixture -/
#guard_msgs in rtp_variant fixture missing (options := [false, true]) (default := false) (reason := stated)
/-- error: toBase is not a field of the variants of RunThePaper.Checks.fixture -/
#guard_msgs in rtp_variant fixture toBase (options := [default, default]) (default := default) (reason := stated)
/-- error: variant scale of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_variant fixture scale (options := [false, true]) (default := false) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := [false]) (default := false) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := [true, true]) (default := true) (reason := stated)
/-- error: the default some 2 is not an option -/
#guard_msgs in rtp_variant fixture clip (options := [none, some 1]) (default := some 2) (reason := stated)
/-- error: sorry is not a value of Bool -/
#guard_msgs in rtp_variant fixture mode (options := [false, sorry]) (default := false) (reason := stated)
/-- error: guessed is not a reason -/
#guard_msgs in rtp_variant fixture mode (options := [false, true]) (default := false) (reason := guessed)
/-- error: remark is not a kind -/
#guard_msgs in rtp_clause fixture "x" (kind := remark) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: obvious is not an evidence status -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := obvious)
/-- error: variant shift of RunThePaper.Checks.fixture is not declared -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (variants := [shift])
/-- error: an inferred clause names the variant that records the choice -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := inferred)
/-- error: an unresolved clause has no lean realization -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := unresolved) (lean := fixture)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := nothing)
/-- error: RunThePaper.Checks.plain is neither RunThePaper.Checks.fixture nor a definition of its module it uses -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := plain)
/-- error: RunThePaper.Checks.keep_eq is neither RunThePaper.Checks.fixture nor a definition of its module it uses -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := keep_eq)
/-- error: this record of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_clause fixture "nothing settles the clip" (kind := step) (source := "sec. 2") (quote := "") (evidence := unresolved)
/-- error: a proved property names its theorem -/
#guard_msgs in rtp_property fixture "x" (status := proved)
/-- error: a refuted property names its theorem -/
#guard_msgs in rtp_property fixture "x" (status := refuted)
/-- error: a stated property names no theorem -/
#guard_msgs in rtp_property fixture "x" (status := stated) (lean := fixture_eq)
/-- error: RunThePaper.Checks.plain is not a theorem -/
#guard_msgs in rtp_property fixture "x" (status := proved) (lean := plain)
/-- error: the statement of RunThePaper.Checks.unrelated mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture "x" (status := proved) (lean := unrelated)
/-- error: the statement of RunThePaper.Checks.variants_scale mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture "x" (status := proved) (lean := variants_scale)
/-- error: the statement of RunThePaper.Checks.fixture_eq is not a negation -/
#guard_msgs in rtp_property fixture "x" (status := refuted) (lean := fixture_eq)
/-- error: this record of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_property fixture "the fixture is monotone" (status := stated)
/-- error: unknown is not a status -/
#guard_msgs in rtp_property fixture "x" (status := unknown)

rtp_variant fixture clip (options := [none, some (1 / 5)]) (default := some (1 / 5)) (reason := stated)
rtp_variant fixture mode (options := [false, true]) (default := true) (reason := implementation)

/--
info: {"default":"false","id":"rtp:RunThePaper.Checks.fixture:v:scale","options":["false","true"],"reason":"ambiguous"}
{"default":"some (1 / 5)","id":"rtp:RunThePaper.Checks.fixture:v:clip","options":["none","some (1 / 5)"],"reason":"stated"}
{"default":"true","id":"rtp:RunThePaper.Checks.fixture:v:mode","options":["false","true"],"reason":"implementation"}
{"evidence":"ambiguous","id":"rtp:RunThePaper.Checks.fixture:c1","kind":"equation","lean":"RunThePaper.Checks.fixture","source":{"locator":"eq. 1","quoteHash":"93048ab71606dfba0786017c76c8753972e3ff4ddec8e7e40b244e8196dd5ffe"},"text":"the input passes through","variants":["rtp:RunThePaper.Checks.fixture:v:scale"]}
{"evidence":"unresolved","id":"rtp:RunThePaper.Checks.fixture:c2","kind":"step","lean":null,"source":{"locator":"sec. 2","quoteHash":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"text":"nothing settles the clip","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.Checks.fixture:c3","kind":"step","lean":"RunThePaper.Checks.keep","source":{"locator":"alg. 1, line 2","quoteHash":"a022bda1eab2996bb3bcd62121e4562fefe265f90698592808f2da99cbc458ea"},"text":"the step keeps the input","variants":[]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p1","lean":"RunThePaper.Checks.fixture_eq","statement":"the fixture is the identity","status":"proved"}
{"axioms":[],"id":"rtp:RunThePaper.Checks.fixture:p2","lean":null,"statement":"the fixture is monotone","status":"stated"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p3","lean":"RunThePaper.Checks.keep_eq","statement":"its step keeps the input","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p4","lean":"RunThePaper.Checks.fixture_moves","statement":"the fixture moves some input","status":"refuted"}
-/
#guard_msgs in #rtp_entries fixture

end RunThePaper.Checks
