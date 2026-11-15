import Lean.Util.Path
import Lake.Toml.Load
import RunThePaper.Artifact.Commands

/-!
# Export

`lake exe rtp_export <spec>` reads the spec's entry in `specs.json`, imports its module, and
prints its `Spec` artifact as JSON: the records the spec's module added to the definition, each
checked again against the environment, with their ids; the signature from the definition's type;
the axioms of the definition and of each proved or refuted property's theorem, from
`collectAxioms`; the SHA-256 of the spec module's source text, so an edit to the module, a
definition's body included, changes the spec's hash; and the version pins, read from the
toolchain file, the manifest and `pyproject.toml`. The exporter imports spec modules at run time,
so it never links the tensor library.
-/

open Lean Meta

namespace RunThePaper.Artifact

/-- the contract version of the artifacts written here, the contract's `SCHEMA_VERSION` -/
def schemaVersion : String := "1.2.0"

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

/-- the `Spec` artifact of an entry, from the environment its module was imported into and the
digest of the module's source text: the definition must be declared in that module, every field
of its variants have a variant, and the paper's reading of the variants be declared, with a proved
property about it -/
def specJson (e : SpecEntry) (v : Versions) (source : String) : MetaM Json := do
  let env ← getEnv
  let some (.defnInfo _) := env.find? e.declaration | throwError "{e.declaration} is not a definition"
  unless (env.getModuleIdxFor? e.declaration).bind (env.header.moduleNames[·.toNat]?) == some e.module do
    throwError "{e.declaration} is not declared in {e.module}"
  let es := declared env e.declaration
  let fs ← fields e.declaration
  for (f, _) in fs do
    unless (variantNames es).contains f.toString do
      throwError "field {f} of the variants of {e.declaration} has no rtp_variant"
  unless fs.isEmpty || es.any (· matches .paper _) do
    throwError "{e.declaration} has no rtp_defaults"
  if let some p := es.findSome? (fun | .paper n => some n | _ => none) then
    let about ← es.anyM fun
      | .property { status := .proved, lean := some n, .. } =>
        return (← getConstInfo n).type.getUsedConstants.contains p
      | _ => pure false
    unless about do throwError "no proved property of {e.declaration} mentions {p}"
  let (variants, clauses, properties) ← records e.declaration e.id es
  return Json.mkObj [("schemaVersion", schemaVersion), ("id", e.id), ("family", e.family),
    ("title", e.title), ("papers", e.papers),
    ("versions", Json.mkObj [("lean", v.lean), ("torchlean", v.torchlean),
      ("floatlib", v.floatlib), ("rtp", v.rtp)]),
    ("signature", (← signature e.declaration).1), ("variants", toJson variants),
    ("clauses", toJson clauses), ("properties", toJson properties),
    ("lean", Json.mkObj [("module", e.module.toString), ("declaration", e.declaration.toString),
      ("axioms", toJson (← axiomsOf e.declaration)), ("source", source)])]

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

/-- the `version` of the `[project]` table of `pyproject.toml`, read with Lake's TOML parser -/
def projectVersion (text : String) : IO String := do
  let some t ← (Lake.Toml.loadToml (Parser.mkInputContext text "pyproject.toml")).toBaseIO <&> (·.toOption)
    | throw (IO.userError "pyproject.toml is not TOML")
  let some (.table' _ p) := t.find? `project | throw (IO.userError "pyproject.toml has no [project]")
  let some (.string _ v) := p.find? `version
    | throw (IO.userError "pyproject.toml has no version in [project]")
  return v

/-- the version pins, read from files of this package, `lean/` being the working directory -/
def versions : IO Versions := do
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let manifest ← lift <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  return {
    lean := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
    torchlean := ← lift (locked manifest "TorchLean")
    floatlib := ← lift (locked manifest "floatlib")
    rtp := ← projectVersion (← IO.FS.readFile "../pyproject.toml") }

/-- the artifact of a spec id, or none when `specs.json` has no such spec -/
unsafe def exportSpec (id : String) : IO (Option Json) := do
  let some e ← IO.ofExcept ((findEntry (← IO.FS.readFile "../specs.json") id).mapError IO.userError)
    | return none
  let v ← versions
  let source := Sha256.digest (← IO.FS.readFile (modToFilePath "." e.module "lean"))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := e.module }] {} (loadExts := true)
  let (j, _) ← (specJson e v source |>.run' {} {}).toIO { fileName := "<export>", fileMap := default }
    { env }
  return some j

end RunThePaper.Artifact
