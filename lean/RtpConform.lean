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
`vh` (`bindRecord`) -/
def record (sh vh path : String) : IO ((Capture ⊕ Run) × String) := do
  let name := (System.FilePath.mk path).fileName.getD ""
  IO.ofExcept ((bindRecord sh vh name (← IO.FS.readFile path)).mapError IO.userError)

/-- the verdicts of a capture beside the run of its target, or of a run alone, or the reason on
standard error -/
def conform (id path : String) (run : Option String) : IO UInt32 := do
  try
    let some l := registry.lookup id | throw (IO.userError s!"rtp_conform links no spec {id}")
    let b ← bound "rtp_conform" id l
    let vh ← committed id
    let d ← record b.hash vh path
    let r? ← run.mapM (record b.hash vh)
    let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
    let s ← lift (defaults b.vars >>= suite l.inputs >>= checked b.ports)
    lift (reproduces b.hash vh s)
    let j : Judge := { id, specHash := b.hash, vectorsHash := vh, inputs := l.inputs, map := l.map
                       vars := b.vars, ports := b.ports, base := s }
    for v in ← lift (verdicts j d r?) do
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
