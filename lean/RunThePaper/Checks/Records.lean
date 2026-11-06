import Lean.Elab.Command
import RunThePaper.Artifact.Extension

/-!
# Checks of the records

Each enumeration encodes as the contract's string; two records are added to `checksTarget`, which
`Checks/Extension.lean` reads back through an import.
-/

open Lean RunThePaper.Artifact

/-- info: ["paper_supported", "inferred", "ambiguous", "unresolved", "delegated"] -/
#guard_msgs in #eval [Evidence.paper_supported, .inferred, .ambiguous, .unresolved, .delegated].map toJson

/-- info: ["definition", "equation", "constraint", "step", "hyperparameter"] -/
#guard_msgs in #eval [ClauseKind.definition, .equation, .constraint, .step, .hyperparameter].map toJson

/-- info: ["ambiguous", "stated", "implementation"] -/
#guard_msgs in #eval [VariantReason.ambiguous, .stated, .implementation].map toJson

/-- info: ["proved", "stated", "refuted"] -/
#guard_msgs in #eval [PropertyStatus.proved, .stated, .refuted].map toJson

/-- a declaration to add records to -/
def checksTarget : Nat := 0

/-- two records of `checksTarget`, in the order they are added -/
def checksEntries : Array Entry := #[
  .variant { name := "a", options := ["x", "y"], default := some "x", reason := .stated },
  .property { statement := "s", status := .stated, lean := none }]

run_cmd Elab.Command.liftCoreM do
  for e in checksEntries do modifyEnv (addRecord · `checksTarget e)
