import Lean.Elab.Command
import RunThePaper.Checks.Records

/-!
# Checks of the extension

The records `Checks/Records.lean` added to `checksTarget` come back from that module, in the order
they were added; a record this module adds to the same declaration is this module's, not that
one's; a declaration with no records has none.
-/

open Lean RunThePaper.Artifact

run_cmd Elab.Command.liftCoreM do
  modifyEnv (addRecord · `checksTarget (.paper `checksTarget))

/-- info: the records, in order, from their module; one record of this module -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let some m := env.getModuleIdxFor? `checksTarget | throwError "checksTarget is not imported"
  let got := moduleEntries env m `checksTarget
  logInfo (if got == checksEntries && entries env `checksTarget == #[.paper `checksTarget] then
    m!"the records, in order, from their module; one record of this module" else m!"{repr got}")

/-- info: none -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM do
  logInfo (if (entries (← getEnv) `checksTargetMissing).isEmpty then "none" else "some")
