import RunThePaper.Usage
import RunThePaper.Vectors.Bind

/-!
# rtp_vectors

`lake exe rtp_vectors <spec> [<assignment>]`, from `lean/`: one `Vectors` document per line, the
suite of the assignment the argument names, or the suite of the default assignment and then one
per single-variant deviation from it. The spec modules are linked, so the inputs evaluated are
the ones the definitions declare and no module is read at run time.

A suite is bound to the spec document `latest.json` names: the hash the document's file name says
is checked against the digest of its text, the source digest it records against the digest of the
module it names, so a module edited since the export refuses its suites, and the variants and the
signature's input ports the suite answers to are read out of that document, so a suite states what
the exported spec says and not what the definition alone would say. The enclosed engine writes every suite, and a linked spec
carries the proof that its enclosed evaluation encloses its evaluation over the reals, so
`enclosedSuite_encloses` covers every bound it writes; the exact engine has no suite-level theorem
and writes none. A drawn case the engine does not determine refuses the suite.

The linked specs and the binding are in `RunThePaper.Vectors.Bind`, a module of the library, so
the checks build them with the library.
-/

open Lean RunThePaper.Artifact

namespace RunThePaper.Vectors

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

/-- the suites of a spec, each a `Vectors` document: the assignment the argument names, or the
default assignment and each single-variant deviation -/
def documents (id : String) (arg : Option String) : IO (List Json) := do
  let some l := registry.lookup id | throw (IO.userError s!"rtp_vectors links no spec {id}")
  let (h, d) ← document id
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let m ← lift (d.getObjVal? "lean" >>= (·.getObjValAs? String "module"))
  lift (current d (← IO.FS.readFile (modToFilePath "." m.toName "lean")))
  let decl ← lift (d.getObjVal? "lean" >>= (·.getObjValAs? String "declaration"))
  unless decl == l.decl.toString do
    throw (IO.userError s!"rtp_vectors links the inputs of {l.decl}, the document is {decl}'s")
  let vs ← lift (vars d)
  unless vs.map (fun v => (v.name, v.options)) == recorded l do
    throw (IO.userError s!"the document's variants are not the ones {l.decl} records")
  lift (agrees l ((← lift (defaults vs)).map fun (v, o) => (v.name, o)))
  let ps ← lift (ports d)
  let cs ← lift (match arg with | some a => (named vs a).map ([·]) | none => deviations vs)
  cs.mapM fun c => do
    let s ← lift (suite l.inputs c >>= checked ps)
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
