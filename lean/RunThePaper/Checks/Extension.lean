import Lean.Elab.Command
import RunThePaper.Checks.Records

/-!
# Checks of the extension

The records `Checks/Records.lean` added to `checksTarget` come back from the environment of a
module that imports it, in the order they were added; a declaration with no records has none.
-/

open Lean RunThePaper.Artifact

/-- info: the records, in order -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let got := entries (← getEnv) `checksTarget
  logInfo (if got == checksEntries then m!"the records, in order" else m!"{repr got}")

/-- info: none -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  logInfo (if (entries (← getEnv) `checksTargetMissing).isEmpty then "none" else "some")
