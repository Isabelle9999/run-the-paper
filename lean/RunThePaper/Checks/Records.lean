import Lean.Elab.Command
import RunThePaper.Artifact.Extension

/-!
# Checks of the records

Each enumeration encodes as the contract's string and decodes back; two records are added to `checksTarget`, which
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

#guard [Evidence.paper_supported, .inferred, .ambiguous, .unresolved, .delegated].all
  fun e => (fromJson? (toJson e)).toOption == some e
#guard [ClauseKind.definition, .equation, .constraint, .step, .hyperparameter].all
  fun e => (fromJson? (toJson e)).toOption == some e
#guard [VariantReason.ambiguous, .stated, .implementation].all
  fun e => (fromJson? (toJson e)).toOption == some e
#guard [PropertyStatus.proved, .stated, .refuted].all fun e => (fromJson? (toJson e)).toOption == some e

/-- a declaration to add records to -/
def checksTarget : Nat := 0

/-- two records of `checksTarget`, in the order they are added -/
def checksEntries : Array Entry := #[
  .variant { name := "a", options := [mkConst ``Bool.false, mkConst ``Bool.true], reason := .stated },
  .property { status := .stated, lean := none, statement := some (mkConst ``True) }]

run_cmd Elab.Command.liftCoreM do
  for e in checksEntries do modifyEnv (addRecord · `checksTarget e)
