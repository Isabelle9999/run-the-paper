import NN.Runtime.PyTorch.Export.TorchExport
import RunThePaper.Conform.Classify
import RunThePaper.Usage

/-!
# rtp_conform

`lake exe rtp_conform <spec> <capture> <run>`, paths from `lean/`: the verdicts of a capture, one
`Verdict` per line, white for a `capture.<hash>.json` judged beside the run record
`run.<hash>.json` of the same target, format and ports, and black for a run record alone
(`lake exe rtp_conform <spec> <run>`). Each record is bound to the documents `latest.json` names:
its file name says the digest of its text,
its spec hash is the spec document's and its suite hash the default suite's, and the enclosed
engine must reproduce that suite, so the cases judged are the ones the suite states. `lake exe rtp_conform adapter` prints the tensor library's graph adapter, the script
the capture offers each exported node to.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform RunThePaper.Artifact

/-- a capture or a run record at a path, bound to the spec of digest `sh` and the suite of digest
`vh`: its file name says the digest of its text, which it gives with the record -/
def record (sh vh path : String) : IO ((Capture ⊕ Run) × String) := do
  let text ← IO.FS.readFile path
  let h := Sha256.digest (text.dropSuffix "\n").toString
  let name := (System.FilePath.mk path).fileName.getD ""
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let d : Capture ⊕ Run ← if name == s!"capture.{h}.json" then
      .inl <$> lift (Json.parse text >>= Capture.read)
    else if name == s!"run.{h}.json" then .inr <$> lift (Json.parse text >>= Run.read)
    else throw (IO.userError s!"{name} holds the capture or run of {h}")
  let (what, s, sv) := match d with
    | .inl c => ("capture", c.specHash, c.vectorsHash)
    | .inr r => ("run", r.specHash, r.vectorsHash)
  unless s == sh do throw (IO.userError s!"the {what} is of the spec {s}, latest.json names {sh}")
  unless sv == vh do throw (IO.userError s!"the {what} is of the suite {sv}, latest.json names {vh}")
  return (d, h)

/-- the verdicts of a capture beside the run of its target, or of a run alone, or the reason on
standard error -/
def conform (id path : String) (run : Option String) : IO UInt32 := do
  try
    let some l := registry.lookup id | throw (IO.userError s!"rtp_conform links no spec {id}")
    let b ← bound "rtp_conform" id l
    let vh ← committed id
    let (d, h) ← record b.hash vh path
    let r? ← run.mapM (record b.hash vh)
    let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
    let s ← lift (defaults b.vars >>= suite l.inputs >>= checked b.ports)
    let again := Sha256.digest (vectorsDoc b.hash s).compress
    unless again == vh do
      throw (IO.userError s!"the engine writes the default suite {again}, not the committed {vh}")
    let j : Judge := { id, specHash := b.hash, vectorsHash := vh, inputs := l.inputs, map := l.map
                       vars := b.vars, ports := b.ports, base := s }
    let vs ← match d, r? with
      | .inl c, some (.inr r, rh) =>
        unless r.target == c.target && r.format == c.format && r.ports == c.ports do
          throw (IO.userError "the run is of another target, format or ports than the capture")
        pure (classify j c h r rh)
      | .inr r, none => pure (classifyRun j r h)
      | .inl _, _ => throw (IO.userError "a capture is judged beside a run record of its target")
      | .inr _, some _ => throw (IO.userError "a run record is judged alone")
    for v in vs do
      IO.println v.compress
    return 0
  catch e =>
    IO.eprintln s!"rtp_conform: {e}"
    return 1

/-- `lake exe rtp_conform <spec> <capture> <run>`: judge a captured graph beside the run of its
target, or `lake exe rtp_conform <spec> <run>` a run record alone, against a spec, one verdict per
line, the reason and exit 1 when it cannot be bound. `lake exe rtp_conform adapter` prints the
tensor library's graph adapter, the script the capture offers each exported node to. -/
def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | [id, path] => conform id path none
  | [id, path, run] => conform id path (some run)
  | _ => usageExit "rtp_conform" "<spec> <capture> <run> | <spec> <run> | adapter"
