import RunThePaper.Artifact.Export
import RunThePaper.Spec.GRPO
import RunThePaper.Usage
import RunThePaper.Vectors.Enclosed

/-!
# rtp_vectors

`lake exe rtp_vectors <spec> [<assignment>]`, from `lean/`: one `Vectors` document per line, the
suite of the assignment the argument names, or the suite of the default assignment and then one
per single-variant deviation from it. The spec modules are linked, so the inputs evaluated are
the ones the definitions declare and no module is read at run time.

A suite is bound to the spec document `latest.json` names: the hash the document's file name says
is checked against the digest of its text, and the variants and the signature's input ports the
suite answers to are read out of that document, so a suite states what the exported spec says and
not what the definition alone would say. The exact engine writes the suite when it determines
every case, the enclosed engine otherwise.
-/

open Lean RunThePaper.Artifact

namespace RunThePaper.Vectors

/-- the inputs a spec declares for its vectors, by spec id -/
def registry : List (String × Inputs) := [("rtp:grpo", GRPO.vectors)]

/-- a variant of a spec document -/
structure Var where
  /-- the variant id, `rtp:<spec>:v:<name>` -/
  id : String
  /-- the field of the variants structure the definition reads the option by -/
  name : String
  /-- the options the variant offers -/
  options : List String
  /-- the option the paper's reading takes, when the document names one -/
  dflt : Option String

/-- one option per variant: the names the engines read them by, the ids the document writes -/
abbrev Choice := List (Var × String)

/-- the variants of a spec document, in the order it lists them -/
def vars (doc : Json) : Except String (List Var) := do
  let vs ← doc.getObjVal? "variants" >>= (·.getArr?)
  vs.toList.mapM fun v => do
    let id ← v.getObjValAs? String "id"
    let options ← (← v.getObjVal? "options" >>= (·.getArr?)).toList.mapM (·.getStr?)
    let name := (id.splitOn ":v:").getD 1 ""
    let dflt := (v.getObjValAs? String "default").toOption
    return { id, name, options, dflt }

/-- the input ports of a spec document's signature, in the order it lists them -/
def ports (doc : Json) : Except String (List String) := do
  let ps ← doc.getObjVal? "signature" >>= (·.getObjVal? "inputs") >>= (·.getArr?)
  ps.toList.mapM (·.getObjValAs? String "name")

/-- the default assignment: every variant at the option the document names as its default -/
def defaults (vs : List Var) : Except String Choice :=
  vs.mapM fun v =>
    match v.dflt with
    | some o => return (v, o)
    | none => throw s!"the variant {v.id} names no default"

/-- an assignment with the one option a `name=option` pair names taken instead -/
def choose (vs : List Var) (c : Choice) (pair : String) : Except String Choice := do
  let [n, o] := pair.splitOn "=" | throw s!"{pair} is no name=option"
  let some v := vs.find? (·.name == n) | throw s!"the spec declares no variant {n}"
  unless v.options.contains o do throw s!"{o} is no option of {v.id}"
  return c.map fun (w, old) => (w, if w.id == v.id then o else old)

/-- the assignment `name=option[,name=option]` names: the defaults with every option it names -/
def named (vs : List Var) (arg : String) : Except String Choice := do
  (arg.splitOn ",").foldlM (choose vs) (← defaults vs)

/-- the default assignment and then each single-variant deviation from it, one per option a
variant offers besides its default, in the order the document lists the variants -/
def deviations (vs : List Var) : Except String (List Choice) := do
  let base ← defaults vs
  return base :: base.flatMap fun (v, d) =>
    (v.options.filter (· != d)).map fun o =>
      base.map fun (w, old) => (w, if w.id == v.id then o else old)

/-- the suite of one assignment: the exact engine's when it determines every case, the enclosed
engine's otherwise, the assignment written by variant id as the contract keys it -/
def suite (i : Inputs) (c : Choice) : Suite :=
  let names := c.map fun (v, o) => (v.name, o)
  let s := (exactSuite i names).toOption.getD (enclosedSuite i names)
  { s with assignment := c.map fun (v, o) => (v.id, o) }

/-- every case of a suite names the signature's input ports, each of them once -/
def checked (ps : List String) (s : Suite) : Except String Suite := do
  for r in s.cases do
    let ns := r.inputs.map (·.1)
    unless ns.length == ps.length && ps.all ns.contains do
      throw s!"a case names the inputs {ns}, not the signature's {ps}"
  return s

/-- the spec document `latest.json` names, with the hash its file name says: the name must say
the digest of the document's text, which is the canonical form and one newline -/
def document (id : String) : IO (String × Json) := do
  let dir : System.FilePath := "../artifacts" / (id.dropPrefix "rtp:").toString
  let latest ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "latest.json")))
  let name ← IO.ofExcept (latest.getObjValAs? String "spec")
  let text ← IO.FS.readFile (dir / name)
  let digest := Sha256.digest (text.dropSuffix "\n").toString
  unless (name.splitOn ".").getD 1 "" == digest do
    throw (IO.userError s!"{name} holds the document of {digest}")
  return (digest, ← IO.ofExcept (Json.parse text))

/-- the suites of a spec, each a `Vectors` document: the assignment the argument names, or the
default assignment and each single-variant deviation -/
def documents (id : String) (arg : Option String) : IO (List Json) := do
  let some i := registry.lookup id | throw (IO.userError s!"rtp_vectors links no spec {id}")
  let (h, d) ← document id
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let vs ← lift (vars d)
  let ps ← lift (ports d)
  let cs ← lift (match arg with | some a => (named vs a).map ([·]) | none => deviations vs)
  cs.mapM fun c => do
    let s ← lift (checked ps (suite i c))
    return (toJson s).mergeObj
      (Json.mkObj [("schemaVersion", toJson schemaVersion), ("specHash", toJson h)])

/-- print one document per line, or the reason on standard error -/
def run (id : String) (arg : Option String) : IO UInt32 := do
  try
    for j in ← documents id arg do
      IO.println j.compress
    return 0
  catch e =>
    IO.eprintln s!"rtp_vectors: {e}"
    return 1

end RunThePaper.Vectors

open RunThePaper RunThePaper.Vectors

/-- `lake exe rtp_vectors <spec> [<assignment>]`, from `lean/`: print the spec's vector suites as
JSON, one document per line; the usage and exit 2 without a spec, the reason and exit 1 when a
suite cannot be made. -/
def main : List String → IO UInt32
  | [id] => run id none
  | [id, a] => run id (some a)
  | _ => usageExit "rtp_vectors" "<spec> [<assignment>]"
