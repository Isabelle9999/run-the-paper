import Lean.Util.Path
import RunThePaper.Artifact.Commands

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

/-- the `Spec` artifact of an entry, from the environment its module was imported into -/
def specJson (e : SpecEntry) (v : Versions) : MetaM Json := do
  let env ← getEnv
  let some (.defnInfo _) := env.find? e.declaration
    | throwError "{e.declaration} is not a definition of {e.module}"
  let (variants, clauses, properties) ← records e.id (entries env e.declaration)
  return Json.mkObj [("schemaVersion", schemaVersion), ("id", e.id), ("family", e.family),
    ("title", e.title), ("papers", e.papers),
    ("versions", Json.mkObj [("lean", v.lean), ("torchlean", v.torchlean),
      ("floatlib", v.floatlib), ("rtp", v.rtp)]),
    ("signature", (← signature e.declaration).1), ("variants", toJson variants),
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
