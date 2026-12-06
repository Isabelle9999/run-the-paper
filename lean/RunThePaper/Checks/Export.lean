import RunThePaper.Artifact.Export
import RunThePaper.Checks.Commands

/-!
# Checks of the exporter

The fixture of `Checks/Commands.lean` exports to the `Spec` pinned below; the tensor type the
commands name is the one the tensor library declares; a definition the exporter cannot describe is
refused with its reason, a record no command added is checked; and the entry, manifest and
project readers take what they are given.
-/

open Lean RunThePaper.Artifact

#guard tensorName == ``TorchLean.Tensor

/-- the fixture as `specs.json` would list it -/
def checksEntry : SpecEntry where
  id := "rtp:fixture"
  family := "fixture"
  title := "A fixture"
  module := `RunThePaper.Checks.Commands
  declaration := ``RunThePaper.Checks.fixture
  papers := Json.arr #[]

/-- version pins to export with -/
def checksVersions : Versions := ⟨"l", "t", "f", "0.0.0"⟩

/-- a source digest to export with -/
def checksSource : String := Sha256.digest "module text"

/--
info: {"clauses":[{"evidence":"ambiguous","id":"rtp:fixture:c1","kind":"equation","lean":"RunThePaper.Checks.fixture","source":{"locator":"eq. 1","quoteHash":"93048ab71606dfba0786017c76c8753972e3ff4ddec8e7e40b244e8196dd5ffe"},"text":"the input passes through","variants":["rtp:fixture:v:scale"]},{"evidence":"unresolved","id":"rtp:fixture:c2","kind":"step","lean":null,"source":{"locator":"sec. 2","quoteHash":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"text":"nothing settles the clip","variants":[]},{"evidence":"paper_supported","id":"rtp:fixture:c3","kind":"step","lean":"RunThePaper.Checks.keep","source":{"locator":"alg. 1, line 2","quoteHash":"a022bda1eab2996bb3bcd62121e4562fefe265f90698592808f2da99cbc458ea"},"text":"the step keeps the input","variants":[]}],"family":"fixture","id":"rtp:fixture","lean":{"axioms":["Classical.choice","Quot.sound","propext"],"declaration":"RunThePaper.Checks.fixture","module":"RunThePaper.Checks.Commands","source":"0569e72e1fa015aa15b8ee641c11e5e535ef38cd62339c6d2ea308818954b14e"},"papers":[],"properties":[{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:fixture:p1","lean":"RunThePaper.Checks.fixture_eq","statement":"∀ {g : ℕ} (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.fixture v x = x","status":"proved"},{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:fixture:p2","lean":"RunThePaper.Checks.fixture_paper","statement":"∀ {g : ℕ} (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.fixture RunThePaper.Checks.fixturePaper x = x","status":"proved"},{"axioms":[],"id":"rtp:fixture:p3","lean":null,"statement":"∀ (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [(2 : ℕ)]), RunThePaper.Checks.fixture v x = RunThePaper.Checks.keep x","status":"stated"},{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:fixture:p4","lean":"RunThePaper.Checks.keep_eq","statement":"∀ {g : ℕ} (x : TorchLean.Tensor ℚ [g]), RunThePaper.Checks.keep x = x","status":"proved"},{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:fixture:p5","lean":"RunThePaper.Checks.fixture_moves","statement":"∀ (v : RunThePaper.Checks.Fixture.Variants) (x : TorchLean.Tensor ℚ [(1 : ℕ)]), RunThePaper.Checks.fixture v x ≠ x","status":"refuted"}],"schemaVersion":"1.5.0","signature":{"inputs":[{"name":"x","role":"input","shape":["g"]}],"outputs":[{"name":"out","role":"output","shape":["g"]}],"parameters":[]},"title":"A fixture","variants":[{"default":"false","id":"rtp:fixture:v:scale","options":["false","true"],"reason":"ambiguous"},{"default":"1/5","id":"rtp:fixture:v:clip","options":["none","1/5"],"reason":"stated"},{"default":"true","id":"rtp:fixture:v:mode","options":["false","true"],"reason":"implementation"}],"versions":{"floatlib":"f","lean":"l","rtp":"0.0.0","torchlean":"t"}}
-/
#guard_msgs in run_meta logInfo (← specJson checksEntry checksVersions checksSource).compress

/-- error: argument n of RunThePaper.Checks.plain is neither a tensor nor its one structure of variants -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := ``RunThePaper.Checks.plain } checksVersions checksSource).compress

/-- error: RunThePaper.Checks.none is not a definition -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := `RunThePaper.Checks.none } checksVersions checksSource).compress

/-- error: RunThePaper.Checks.fixture is not declared in RunThePaper.Checks.Records -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with module := `RunThePaper.Checks.Records } checksVersions checksSource).compress

/-- error: field mode of the variants of RunThePaper.Checks.halfway has no rtp_variant -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := ``RunThePaper.Checks.halfway } checksVersions checksSource).compress

/-- error: RunThePaper.Checks.bare has no rtp_defaults -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := ``RunThePaper.Checks.bare } checksVersions checksSource).compress

/-- error: no proved property of RunThePaper.Checks.unproved mentions RunThePaper.Checks.fixturePaper -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := ``RunThePaper.Checks.unproved } checksVersions checksSource).compress

/-- error: the statement of RunThePaper.Checks.unrelated mentions neither RunThePaper.Checks.forged nor a definition it uses -/
#guard_msgs in
run_meta logInfo (← specJson { checksEntry with declaration := ``RunThePaper.Checks.forged } checksVersions checksSource).compress

/-- info: Except.ok (some (`M.N, `M.f)) -/
#guard_msgs in
#eval (findEntry "[{\"id\": \"rtp:a\", \"family\": \"a\", \"title\": \"A\", \"module\": \"M.N\", \"declaration\": \"M.f\", \"papers\": []}]" "rtp:a").map (·.map fun e => (e.module, e.declaration))

/-- info: Except.ok false -/
#guard_msgs in #eval (findEntry "[]" "rtp:a").map (·.isSome)

/-- info: Except.error "String expected" -/
#guard_msgs in #eval findEntry "[{\"id\": \"rtp:a\"}]" "rtp:a" |>.map (·.isSome)

/-- info: Except.ok "abc" -/
#guard_msgs in #eval locked (Json.parse "{\"packages\": [{\"name\": \"x\", \"rev\": \"abc\"}]}" |>.toOption |>.get!) "x"

/-- info: Except.error "the manifest locks no package x" -/
#guard_msgs in #eval locked (Json.parse "{\"packages\": []}" |>.toOption |>.get!) "x"

/-- info: "0.1.0" -/
#guard_msgs in #eval projectVersion "[tool.x]\nversion = \"9\"\n[project]\nname = \"rtp\"\nversion = \"0.1.0\"  # pinned\n"

/-- error: pyproject.toml has no version in [project] -/
#guard_msgs in #eval projectVersion "[project]\nname = \"rtp\"\n"

/-- error: pyproject.toml has no [project] -/
#guard_msgs in #eval projectVersion "version = \"0.1.0\"\n"

/-- error: pyproject.toml is not TOML -/
#guard_msgs in #eval projectVersion "[project\n"
