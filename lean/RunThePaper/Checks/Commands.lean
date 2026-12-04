import NN.Spec.Core.Context
import NN.Tensor
import RunThePaper.Artifact.Commands
import RunThePaper.Conform.Map
import RunThePaper.Vectors.Grid

/-!
# Checks of the `rtp_*` commands

A fixture definition over tensors records three variants, the paper's reading of them, the inputs
of its vectors, three clauses, its clause map and four properties, pinned through `#rtp_entries`,
which leaves the inputs and the clause map out; each rule a
command enforces refuses one case, and a refused command records nothing. A record no command
added is checked when the records are read: `forged` names a theorem that does not mention it,
`forgedValue` has an ill-typed option, and `unquoted` has a paper-supported clause that quotes
nothing.
-/

open Lean TorchLean RunThePaper.Artifact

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

/-- the paper's reading of the fixture's variants -/
def fixturePaper : Fixture.Variants := { mode := true, scale := false, clip := some (1 / 5) }

/-- the fixture at the paper's reading returns its input -/
theorem fixture_paper {g : Nat} (x : Tensor ℚ [g]) : fixture fixturePaper x = x := rfl

/-- a reading of the variants the compiler alone may run -/
unsafe def unsafePaper : Fixture.Variants := fixturePaper

/-- the inputs of the fixture's vectors -/
def fixtureInputs : Vectors.Inputs where
  grid := { name := "one", sizes := [("g", [1])],
            ports := [{ name := "x", shape := ["g"], values := [1] }], seed := 0 }
  singular := []
  eval := fun {_} [_] _ _ =>
    let _ := @fixture 1
    .error "the fixture evaluates nothing"

/-- the clause map of the fixture: its first clause -/
def fixtureMap : Conform.ClauseMap :=
  ⟨[⟨1, [], fun {_} [_] _ _ => .error "the fixture probes nothing"⟩]⟩

/-- a clause map naming a fourth clause -/
def farMap : Conform.ClauseMap :=
  ⟨[⟨4, [], fun {_} [_] _ _ => .error "the fixture probes nothing"⟩]⟩

/-- a clause map naming the first clause twice -/
def twiceMap : Conform.ClauseMap :=
  ⟨[⟨1, [], fun {_} [_] _ _ => .error "the fixture probes nothing"⟩,
    ⟨1, [], fun {_} [_] _ _ => .error "the fixture probes nothing"⟩]⟩
/-- a definition with an instance argument that carries a tensor of a fixed shape -/
@[nolint unusedArguments]
def boxed {α : Type} [Inhabited (Tensor α [3])] {g : Nat} (x : Tensor α [g]) : Tensor α [g] := x

/-- a definition with two dimensions of one name -/
@[nolint unusedArguments]
def twodims {g : Nat} (_x : Tensor ℚ [g]) {g : Nat} (y : Tensor ℚ [g]) : Tensor ℚ [g] := y

/-- a definition whose statement a delaborator prints as something else -/
def lie {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- the definition returns its input -/
theorem lie_eq {g : Nat} (x : Tensor ℚ [g]) : lie x = x := rfl

/-- print `lie x` as `x` -/
@[app_delab lie] def delabLie : PrettyPrinter.Delaborator.Delab := do
  `(1000)

/-- a definition with every variant, the paper's reading and no property about that reading -/
def unproved {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a definition whose records no command added, with an ill-typed option -/
def forgedValue {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

run_cmd Elab.Command.liftCoreM <| modifyEnv (addRecord · ``forgedValue
  (.variant { name := "clip", reason := .stated, options := [mkApp (mkConst ``Option.none [.zero]) (mkConst ``Rat),
    mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Rat) (mkAppN (mkConst ``Rat.mk')
      #[toExpr (1 : Int), toExpr (0 : Nat), mkConst ``True.intro, mkConst ``True.intro])] }))

/-- a definition with an implicit argument that is no type, instance or dimension -/
def hidden {β : ℚ} {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := if β = 0 then x else x

/-- a definition with a natural number argument no shape uses -/
def lone {g n : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := if n = 0 then x else x

/-- a definition with an instance argument that carries a tensor -/
def carried {g : Nat} [Inhabited (Tensor ℚ [g])] (_ : Tensor ℚ [g]) : Tensor ℚ [g] := default

/-- a definition over a type with a `Context` instance on it -/
def poly {α : Type} [Context α] {g : Nat} (x : Tensor α [g]) : Tensor α [g] :=
  Tensor.ofFn fun i : Fin g => if i.val = 0 then 0 else x[i]

/-- a definition whose instance carries a value the signature does not record -/
def knob {α : Type} [Inhabited α] {g : Nat} (x : Tensor α [g]) : Tensor α [g] :=
  Tensor.ofFn fun i : Fin g => if i.val = 0 then default else x[i]

/-- a definition whose paper reading is no option -/
def stray {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a definition with every variant and no paper reading of them -/
def bare {g : Nat} (_ : Fixture.Variants) (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

/-- a definition whose record no command added -/
def forged {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

run_cmd Elab.Command.liftCoreM <| modifyEnv (addRecord · ``forged
  (.property { status := .proved, lean := some ``unrelated, statement := none }))

/-- a definition whose clause no command added quotes nothing -/
def unquoted {g : Nat} (x : Tensor ℚ [g]) : Tensor ℚ [g] := x

run_cmd Elab.Command.liftCoreM <| modifyEnv (addRecord · ``unquoted
  (.clause { kind := .step, text := "x", locator := "s", quoteHash := Sha256.digest "",
             evidence := .paper_supported, lean := none, variants := [] }))

rtp_variant fixture scale (options := [false, true]) (reason := ambiguous)
rtp_defaults fixture fixturePaper
rtp_vectors_inputs fixture fixtureInputs
rtp_clause fixture "the input passes through" (kind := equation) (source := "eq. 1")
  (quote := "y = x") (evidence := ambiguous) (variants := [scale]) (lean := fixture)
rtp_clause fixture "nothing settles the clip" (kind := step) (source := "sec. 2")
  (quote := "") (evidence := unresolved)
rtp_clause fixture "the step keeps the input" (kind := step) (source := "alg. 1, line 2")
  (quote := "keep x") (evidence := paper_supported) (lean := keep)
rtp_clause_map fixture fixtureMap
rtp_property fixture (status := proved) (lean := fixture_eq)
rtp_property fixture (status := proved) (lean := fixture_paper)
rtp_property fixture (status := stated) (statement := ∀ (v : Fixture.Variants) (x : Tensor ℚ [2]), fixture v x = keep x)
rtp_property fixture (status := proved) (lean := keep_eq)
rtp_property fixture (status := refuted) (lean := fixture_moves)
rtp_clause poly "a type and an instance on it" (kind := step) (source := "s") (quote := "q")
  (evidence := paper_supported)

/-- error: argument n of RunThePaper.Checks.plain is neither a tensor nor its one structure of variants -/
#guard_msgs in rtp_clause plain "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: the value of RunThePaper.Checks.count is not a tensor -/
#guard_msgs in rtp_clause count "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument b of RunThePaper.Checks.twice is neither a tensor nor its one structure of variants -/
#guard_msgs in rtp_clause twice "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: a tensor argument of RunThePaper.Checks.unnamed has no name -/
#guard_msgs in rtp_clause unnamed "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument inst of RunThePaper.Checks.boxed is neither a type, an instance over types nor a dimension -/
#guard_msgs in rtp_clause boxed "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: two dimensions of RunThePaper.Checks.twodims are named g -/
#guard_msgs in rtp_clause twodims "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument β of RunThePaper.Checks.hidden is neither a type, an instance over types nor a dimension -/
#guard_msgs in rtp_clause hidden "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument n of RunThePaper.Checks.lone is a dimension of no tensor -/
#guard_msgs in rtp_clause lone "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: argument inst of RunThePaper.Checks.carried is neither a type, an instance over types nor a dimension -/
#guard_msgs in rtp_clause carried "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: RunThePaper.Checks.fixture_eq is not a definition -/
#guard_msgs in rtp_clause fixture_eq "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: Nat.add is declared in another module -/
#guard_msgs in rtp_clause Nat.add "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_property nothing (status := stated) (statement := True)
/-- error: missing is not a field of the variants of RunThePaper.Checks.fixture -/
#guard_msgs in rtp_variant fixture missing (options := [false, true]) (reason := stated)
/-- error: toBase is not a field of the variants of RunThePaper.Checks.fixture -/
#guard_msgs in rtp_variant fixture toBase (options := [default, default]) (reason := stated)
/-- error: variant scale of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_variant fixture scale (options := [false, true]) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := [false]) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture mode (options := [true, !false]) (reason := stated)
/-- error: a variant has at least two distinct options -/
#guard_msgs in rtp_variant fixture clip (options := [some (1 / 5), some (2 / 10)]) (reason := stated)
/-- error: sorry is not a value of Bool -/
#guard_msgs in rtp_variant fixture mode (options := [false, sorry]) (reason := stated)
/-- error: guessed is not a reason -/
#guard_msgs in rtp_variant fixture mode (options := [false, true]) (reason := guessed)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_defaults fixture nothing
/-- error: the paper's reading of the variants of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_defaults fixture fixturePaper
/-- error: the inputs of the vectors of RunThePaper.Checks.fixture are already declared -/
#guard_msgs in rtp_vectors_inputs fixture fixtureInputs
/-- error: RunThePaper.Checks.fixturePaper is not a value of RunThePaper.Vectors.Inputs -/
#guard_msgs in rtp_vectors_inputs unproved fixturePaper
/-- error: RunThePaper.Checks.fixture_eq is not a definition -/
#guard_msgs in rtp_vectors_inputs unproved fixture_eq
/-- error: RunThePaper.Checks.unsafePaper is not a safe definition -/
#guard_msgs in rtp_vectors_inputs unproved unsafePaper
/-- error: Nat.add is not declared in the module of RunThePaper.Checks.unproved -/
#guard_msgs in rtp_vectors_inputs unproved Nat.add
/-- error: RunThePaper.Checks.fixtureInputs does not evaluate RunThePaper.Checks.unproved -/
#guard_msgs in rtp_vectors_inputs unproved fixtureInputs
/-- error: the clause map of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_clause_map fixture fixtureMap
/-- error: RunThePaper.Checks.fixturePaper is not a value of RunThePaper.Conform.ClauseMap -/
#guard_msgs in rtp_clause_map unproved fixturePaper
/-- error: RunThePaper.Checks.fixture_eq is not a definition -/
#guard_msgs in rtp_clause_map unproved fixture_eq
/-- error: RunThePaper.Checks.unsafePaper is not a safe definition -/
#guard_msgs in rtp_clause_map unproved unsafePaper
/-- error: Nat.add is not declared in the module of RunThePaper.Checks.unproved -/
#guard_msgs in rtp_clause_map unproved Nat.add
/-- error: clause 1 of RunThePaper.Checks.unproved is not declared before its map -/
#guard_msgs in rtp_clause_map unproved fixtureMap
/-- error: clause 4 of RunThePaper.Checks.poly is not declared before its map -/
#guard_msgs in rtp_clause_map poly farMap
/-- error: clause 1 is mapped twice -/
#guard_msgs in rtp_clause_map poly twiceMap
/-- error: remark is not a kind -/
#guard_msgs in rtp_clause fixture "x" (kind := remark) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: obvious is not an evidence status -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := obvious)
/-- error: variant shift of RunThePaper.Checks.fixture is not declared -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (variants := [shift])
/-- error: a clause names each variant once -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := ambiguous) (variants := [scale, scale])
/-- error: paper_supported clauses quote the paper -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "") (evidence := paper_supported)
/-- error: ambiguous clauses quote the paper -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := " \n\t") (evidence := ambiguous) (variants := [scale])
/-- error: paper_supported clauses quote the paper -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "\u00a0\u200b\u3000") (evidence := paper_supported)
/-- error: argument inst of RunThePaper.Checks.knob is an instance of a class other than Context -/
#guard_msgs in rtp_clause knob "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported)
/-- error: an inferred clause names the variant that records the choice -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := inferred)
/-- error: an unresolved clause has no lean realization -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := unresolved) (lean := fixture)
/-- error: a delegated clause names the definition of the function it delegates and no variant -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := delegated)
/-- error: a delegated clause names the definition of the function it delegates and no variant -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := delegated) (variants := [scale]) (lean := fixture)
/-- error: Unknown constant `nothing` -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := nothing)
/-- error: RunThePaper.Checks.plain is neither RunThePaper.Checks.fixture nor a definition of its module it uses -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := plain)
/-- error: RunThePaper.Checks.keep_eq is neither RunThePaper.Checks.fixture nor a definition of its module it uses -/
#guard_msgs in rtp_clause fixture "x" (kind := step) (source := "s") (quote := "q") (evidence := paper_supported) (lean := keep_eq)
/-- error: this record of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_clause fixture "nothing settles the clip" (kind := step) (source := "sec. 2") (quote := "") (evidence := unresolved)
/-- error: a proved property names its theorem and gives no statement -/
#guard_msgs in rtp_property fixture (status := proved)
/-- error: a refuted property names its theorem and gives no statement -/
#guard_msgs in rtp_property fixture (status := refuted)
/-- error: a proved property names its theorem and gives no statement -/
#guard_msgs in rtp_property fixture (status := proved) (lean := fixture_eq) (statement := True)
/-- error: a stated property gives its statement and names no theorem -/
#guard_msgs in rtp_property fixture (status := stated) (lean := fixture_eq)
/-- error: a stated property gives its statement and names no theorem -/
#guard_msgs in rtp_property fixture (status := stated)
/-- error: the statement mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture (status := stated) (statement := 1 = 1)
/-- error: RunThePaper.Checks.plain is not a theorem -/
#guard_msgs in rtp_property fixture (status := proved) (lean := plain)
/-- error: the statement of RunThePaper.Checks.unrelated mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture (status := proved) (lean := unrelated)
/-- error: the statement of RunThePaper.Checks.variants_scale mentions neither RunThePaper.Checks.fixture nor a definition it uses -/
#guard_msgs in rtp_property fixture (status := proved) (lean := variants_scale)
/-- error: the statement of RunThePaper.Checks.fixture_eq is not a negation -/
#guard_msgs in rtp_property fixture (status := refuted) (lean := fixture_eq)
/-- error: this record of RunThePaper.Checks.fixture is already declared -/
#guard_msgs in rtp_property fixture (status := proved) (lean := keep_eq)
/-- error: the statement does not print as itself: ∀ {g : ℕ} (x : TorchLean.Tensor ℚ [g]), 1000 = x -/
#guard_msgs in rtp_property lie (status := proved) (lean := lie_eq)
/-- error: unknown is not a status -/
#guard_msgs in rtp_property fixture (status := unknown)

rtp_variant fixture clip (options := [none, some (1 / 5)]) (reason := stated)
rtp_variant fixture mode (options := [false, true]) (reason := implementation)

rtp_variant bare mode (options := [false, true]) (reason := stated)
rtp_variant bare scale (options := [false, true]) (reason := stated)
rtp_variant bare clip (options := [none, some 1]) (reason := stated)
/-- error: RunThePaper.Checks.unsafePaper is not a safe definition -/
#guard_msgs in rtp_defaults bare unsafePaper

rtp_variant unproved mode (options := [false, true]) (reason := stated)
rtp_variant unproved scale (options := [false, true]) (reason := stated)
rtp_variant unproved clip (options := [none, some (1 / 5)]) (reason := stated)
rtp_defaults unproved fixturePaper

rtp_variant stray clip (options := [none, some 1]) (reason := stated)
/-- error: RunThePaper.Checks.keep is not a value of RunThePaper.Checks.Fixture.Variants -/
#guard_msgs in rtp_defaults stray keep
rtp_defaults stray fixturePaper

/-- error: the paper's reading 1/5 of clip is not an option -/
#guard_msgs in #rtp_entries stray

/-- error: the statement of RunThePaper.Checks.unrelated mentions neither RunThePaper.Checks.forged nor a definition it uses -/
#guard_msgs in #rtp_entries forged

/-- error: paper_supported clauses quote the paper -/
#guard_msgs in #rtp_entries unquoted

/--
error: Application type mismatch: The argument
  True.intro
has type
  True
but is expected to have type
  autoParam (0 ≠ 0) Rat.den_nz._autoParam
in the application
  @Rat.mk' 1 0 True.intro
-/
#guard_msgs in #rtp_entries forgedValue

/--
info: {"default":"false","id":"rtp:RunThePaper.Checks.fixture:v:scale","options":["false","true"],"reason":"ambiguous"}
{"default":"1/5","id":"rtp:RunThePaper.Checks.fixture:v:clip","options":["none","1/5"],"reason":"stated"}
{"default":"true","id":"rtp:RunThePaper.Checks.fixture:v:mode","options":["false","true"],"reason":"implementation"}
{"evidence":"ambiguous","id":"rtp:RunThePaper.Checks.fixture:c1","kind":"equation","lean":"RunThePaper.Checks.fixture","source":{"locator":"eq. 1","quoteHash":"93048ab71606dfba0786017c76c8753972e3ff4ddec8e7e40b244e8196dd5ffe"},"text":"the input passes through","variants":["rtp:RunThePaper.Checks.fixture:v:scale"]}
{"evidence":"unresolved","id":"rtp:RunThePaper.Checks.fixture:c2","kind":"step","lean":null,"source":{"locator":"sec. 2","quoteHash":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"text":"nothing settles the clip","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.Checks.fixture:c3","kind":"step","lean":"RunThePaper.Checks.keep","source":{"locator":"alg. 1, line 2","quoteHash":"a022bda1eab2996bb3bcd62121e4562fefe265f90698592808f2da99cbc458ea"},"text":"the step keeps the input","variants":[]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p1","lean":"RunThePaper.Checks.fixture_eq","statement":"∀ {g : ℕ} (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.fixture v x = x","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p2","lean":"RunThePaper.Checks.fixture_paper","statement":"∀ {g : ℕ} (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.fixture RunThePaper.Checks.fixturePaper x = x","status":"proved"}
{"axioms":[],"id":"rtp:RunThePaper.Checks.fixture:p3","lean":null,"statement":"∀ (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [(2 : ℕ)]), RunThePaper.Checks.fixture v x = RunThePaper.Checks.keep x","status":"stated"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p4","lean":"RunThePaper.Checks.keep_eq","statement":"∀ {g : ℕ} (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.keep x = x","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.Checks.fixture:p5","lean":"RunThePaper.Checks.fixture_moves","statement":"∀ (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [(1 : ℕ)]), RunThePaper.Checks.fixture v x ≠ x","status":"refuted"}
-/
#guard_msgs in #rtp_entries fixture

end RunThePaper.Checks
