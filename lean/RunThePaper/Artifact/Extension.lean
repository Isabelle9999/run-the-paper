import Lean.EnvExtension
import RunThePaper.Artifact.Records

/-!
# The records of each declaration

A persistent environment extension keyed by declaration name: the `rtp_*` commands add records
while a module elaborates, the records travel in the module's `.olean`, and the exporter reads
them back from the environment. Nothing is written to disk during elaboration, so a cached build
exports the same records.
-/

open Lean

namespace RunThePaper.Artifact

/-- append one record to its declaration's records -/
def addEntry (s : NameMap (Array Entry)) (e : Name × Entry) : NameMap (Array Entry) :=
  s.insert e.1 ((s.getD e.1 #[]).push e.2)

/-- the records of every declaration, in the order they were declared -/
initialize entriesExt : SimplePersistentEnvExtension (Name × Entry) (NameMap (Array Entry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := mkStateFromImportedEntries addEntry {}
    addEntryFn := addEntry
  }

/-- the records of one declaration, in declaration order -/
def entries (env : Environment) (decl : Name) : Array Entry :=
  (entriesExt.getState env).getD decl #[]

/-- add a record to a declaration -/
def addRecord (env : Environment) (decl : Name) (e : Entry) : Environment :=
  entriesExt.addEntry env (decl, e)

end RunThePaper.Artifact
