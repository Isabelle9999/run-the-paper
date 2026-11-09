import Lean.EnvExtension
import RunThePaper.Artifact.Records

/-!
# The records of each declaration

A persistent environment extension: the `rtp_*` commands add records, keyed by declaration, while
a module elaborates; the records travel in the module's `.olean`, and the exporter reads back the
records of the spec's module only. Nothing is written to disk during elaboration, so a cached build
exports the same records.
-/

open Lean

namespace RunThePaper.Artifact

/-- the records of every declaration, each with the module that added it -/
initialize entriesExt : SimplePersistentEnvExtension (Name × Entry) Unit ←
  registerSimplePersistentEnvExtension { addImportedFn := fun _ => (), addEntryFn := fun _ _ => () }

/-- one declaration's records among a module's, in the order they were added -/
def recordsOf (decl : Name) (es : Array (Name × Entry)) : Array Entry :=
  es.filterMap fun (n, e) => if n == decl then some e else none

/-- the records the module being elaborated added to a declaration -/
def entries (env : Environment) (decl : Name) : Array Entry :=
  recordsOf decl (entriesExt.getEntries env).reverse.toArray

/-- the records an imported module added to a declaration -/
def moduleEntries (env : Environment) (m : ModuleIdx) (decl : Name) : Array Entry :=
  recordsOf decl (entriesExt.getModuleEntries env m)

/-- add a record to a declaration -/
def addRecord (env : Environment) (decl : Name) (e : Entry) : Environment :=
  entriesExt.addEntry env (decl, e)

end RunThePaper.Artifact
