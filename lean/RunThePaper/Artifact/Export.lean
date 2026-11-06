import Lean.Meta
import Lean.Util.CollectAxioms
import Lean.Util.Path
import RunThePaper.Artifact.Extension

/-!
# Export

`lake exe rtp_export <spec>` reads the spec's entry in `specs.json`, imports its module, and
prints its `Spec` artifact as JSON: the records of the definition from the extension, with their
ids; the signature from the definition's type; the axioms of the definition and of each proved or
refuted property's theorem, from `collectAxioms`; and the version pins, read from the toolchain
file, the manifest and `pyproject.toml`. The exporter imports spec modules at run time, so it
never links the tensor library.
-/

open Lean Meta

namespace RunThePaper.Artifact

/-- the contract version of the artifacts written here, the contract's `SCHEMA_VERSION` -/
def schemaVersion : String := "1.0.0"

/-- the tensor type, named without importing its library -/
def tensorName : Name := `TorchLean.Tensor

/-- a spec's entry in `specs.json`: what the exporter reads from it -/
structure SpecEntry where
  /-- the spec id, `rtp:<name>` -/
  id : String
  /-- the method family -/
  family : String
  /-- the title -/
  title : String
  /-- the module that declares the definition -/
  module : Name
  /-- the definition -/
  declaration : Name
  /-- the papers, as `specs.json` lists them -/
  papers : Json

/-- the version pins an artifact records -/
structure Versions where
  /-- the toolchain -/
  lean : String
  /-- the tensor library's commit -/
  torchlean : String
  /-- FloatLib's commit -/
  floatlib : String
  /-- this package's version -/
  rtp : String

/-- the axioms a constant depends on, sorted -/
def axiomsOf (n : Name) : MetaM (List String) := do
  return ((← collectAxioms n).toList.map toString).mergeSort

/-- a shape written as a list of numerals and variables, as JSON -/
def shape (e : Expr) : MetaM Json := do
  let some (_, xs) := e.listLit? | throwError "shape {e} is not a list literal"
  let dims ← xs.mapM fun x => do
    if x.isFVar then
      return toJson (← x.fvarId!.getUserName).toString
    let some n ← evalNat x |>.run | throwError "dimension {x} is neither a numeral nor a variable"
    return toJson n
  return toJson dims

/-- the shape of a tensor type, if it is one -/
def tensorShape? (t : Expr) : MetaM (Option Json) := do
  if t.getAppFn.isConstOf tensorName && t.getAppNumArgs ≥ 2 then
    return some (← shape t.getAppArgs[1]!)
  return none

/-- the inputs and outputs: each explicit tensor argument, and the value, named `out` -/
def signature (decl : Name) (type : Expr) : MetaM Json :=
  forallTelescope type fun xs out => do
    let mut inputs := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do continue
      match ← tensorShape? d.type with
      | some s =>
        inputs := inputs.push <| Json.mkObj [("name", d.userName.toString), ("shape", s),
          ("role", "input")]
      | none =>
        let env ← getEnv
        let isStruct := match (← whnf d.type).getAppFn with
          | .const s _ => isStructure env s
          | _ => false
        unless isStruct do
          throwError "argument {d.userName} of {decl} is neither a tensor nor a structure of variants"
    let some s ← tensorShape? out | throwError "the value of {decl} is not a tensor"
    return Json.mkObj [("inputs", toJson inputs), ("parameters", toJson ([] : List Json)),
      ("outputs", toJson [Json.mkObj [("name", "out"), ("shape", s), ("role", "output")]])]

/-- the `Spec` artifact of an entry, from the environment its module was imported into -/
def specJson (e : SpecEntry) (v : Versions) : MetaM Json := do
  let some (.defnInfo info) := (← getEnv).find? e.declaration
    | throwError "{e.declaration} is not a definition of {e.module}"
  let mut variants := #[]
  let mut clauses := #[]
  let mut properties := #[]
  for r in entries (← getEnv) e.declaration do
    match r with
    | .variant r =>
      variants := variants.push <| Json.mkObj [("id", s!"{e.id}:v:{r.name}"),
        ("options", toJson r.options), ("default", toJson r.default), ("reason", toJson r.reason)]
    | .clause r =>
      clauses := clauses.push <| Json.mkObj [("id", s!"{e.id}:c{clauses.size + 1}"),
        ("kind", toJson r.kind), ("text", r.text),
        ("source", Json.mkObj [("locator", r.locator), ("quoteHash", r.quoteHash)]),
        ("evidence", toJson r.evidence), ("lean", toJson r.lean),
        ("variants", toJson (r.variants.map fun n => s!"{e.id}:v:{n}"))]
    | .property r =>
      let axioms ← match r.lean with
        | some n => axiomsOf n
        | none => pure []
      properties := properties.push <| Json.mkObj [("id", s!"{e.id}:p{properties.size + 1}"),
        ("statement", r.statement), ("status", toJson r.status), ("axioms", toJson axioms),
        ("lean", toJson (r.lean.map toString))]
  return Json.mkObj [("schemaVersion", schemaVersion), ("id", e.id), ("family", e.family),
    ("title", e.title), ("papers", e.papers),
    ("versions", Json.mkObj [("lean", v.lean), ("torchlean", v.torchlean),
      ("floatlib", v.floatlib), ("rtp", v.rtp)]),
    ("signature", ← signature e.declaration info.type), ("variants", toJson variants),
    ("clauses", toJson clauses), ("properties", toJson properties),
    ("lean", Json.mkObj [("module", e.module.toString), ("declaration", e.declaration.toString),
      ("axioms", toJson (← axiomsOf e.declaration))])]

/-- the entry of a spec id in the text of `specs.json` -/
def findEntry (text id : String) : Except String (Option SpecEntry) := do
  let specs ← Json.parse text >>= (·.getArr?)
  for s in specs do
    if (← s.getObjValAs? String "id") == id then
      return some {
        id
        family := ← s.getObjValAs? String "family"
        title := ← s.getObjValAs? String "title"
        module := (← s.getObjValAs? String "module").toName
        declaration := (← s.getObjValAs? String "declaration").toName
        papers := ← s.getObjVal? "papers" }
  return none

/-- the revision the manifest locks for a package -/
def locked (manifest : Json) (pkg : String) : Except String String := do
  for p in ← manifest.getObjVal? "packages" >>= (·.getArr?) do
    if (← p.getObjValAs? String "name") == pkg then
      return ← p.getObjValAs? String "rev"
  throw s!"the manifest locks no package {pkg}"

/-- the `version` of the `[project]` table of `pyproject.toml` -/
def projectVersion (text : String) : Except String String := do
  let lines := text.splitOn "\n" |>.map (·.trimAscii.toString)
  let rest := lines.dropWhile (· != "[project]") |>.drop 1 |>.takeWhile (!·.startsWith "[")
  for l in rest do
    if let [k, v] := l.splitOn "=" then
      if k.trimAscii.toString == "version" then
        let v := v.trimAscii.toString
        if v.length ≥ 2 && v.startsWith "\"" && v.endsWith "\"" then
          return String.ofList (v.toList.drop 1 |>.dropLast)
  throw "pyproject.toml has no version in [project]"

/-- the version pins, read from files of this package, `lean/` being the working directory -/
def versions : IO Versions := do
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let manifest ← lift <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  return {
    lean := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
    torchlean := ← lift (locked manifest "TorchLean")
    floatlib := ← lift (locked manifest "floatlib")
    rtp := ← lift (projectVersion (← IO.FS.readFile "../pyproject.toml")) }

/-- the artifact of a spec id, or none when `specs.json` has no such spec -/
unsafe def exportSpec (id : String) : IO (Option Json) := do
  let some e ← IO.ofExcept ((findEntry (← IO.FS.readFile "../specs.json") id).mapError IO.userError)
    | return none
  let v ← versions
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := e.module }] {} (loadExts := true)
  let (j, _) ← (specJson e v |>.run' {} {}).toIO { fileName := "<export>", fileMap := default }
    { env }
  return some j

end RunThePaper.Artifact
