import NN.Runtime.PyTorch.Export.TorchExport
import RunThePaper.Conform.Classify
import RunThePaper.Usage

/-!
# rtp_conform

`lake exe rtp_conform <spec> <capture> <run> [<assignment>]`, paths from `lean/`: the verdicts of a
capture, one `Verdict` per line, white for a `capture.<hash>.json` judged beside the run record
`run.<hash>.json` of the same target, format and ports, and black for a run record alone
(`lake exe rtp_conform <spec> <run> [<assignment>]`). Each record is bound to the documents
`latest.json` names:
its file name says the digest of its text,
its spec hash is the spec document's and its suite hash the default suite's, and the enclosed
engine must reproduce that suite, so the cases judged are the ones the suite states. An
assignment, `name=option[,name=option]` read as `rtp_vectors` reads it (`named`) and never the
default, is judged at in its place: the records are bound to its suite, which the engine must
write again as the committed `vectors.<hash>.json` of the spec's folder. `lake exe rtp_conform
adapter` prints the tensor library's graph adapter, the script the capture offers each exported
node to.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform RunThePaper.Artifact

/-- a capture or a run record at a path, bound to the spec of digest `sh` and the suite of digest
`vh` (`bindRecord`) -/
def record (sh vh path : String) : IO ((Capture ⊕ Run) × String) := do
  let name := (System.FilePath.mk path).fileName.getD ""
  IO.ofExcept ((bindRecord sh vh name (← IO.FS.readFile path)).mapError IO.userError)

/-- the hash of a suite the spec's folder holds: the file it names must say the digest of its
text -/
def stored (id h : String) : IO String := do
  let name := s!"vectors.{h}.json"
  let text ← try IO.FS.readFile (folder id / name)
    catch _ => throw (IO.userError s!"the spec's folder holds no suite {name}")
  unless Sha256.digest (text.dropSuffix "\n").toString == h do
    throw (IO.userError s!"{name} holds another suite")
  return h

/-- the verdicts of a capture beside the run of its target, or of a run alone, at the default
assignment or at the one `asked` names, or the reason on standard error -/
def conform (id path : String) (run asked : Option String) : IO UInt32 := do
  try
    let some l := registry.lookup id | throw (IO.userError s!"rtp_conform links no spec {id}")
    let b ← bound "rtp_conform" id l
    let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
    let d ← lift (defaults b.vars)
    let c ← lift (asked.elim (pure d) (named b.vars))
    let key (a : Choice) := a.map fun (v, o) => (v.id, o)
    if asked.isSome && key c == key d then
      throw (IO.userError s!"{asked.getD ""} is the default assignment, judged without one")
    let s ← lift (suite l.inputs c >>= checked b.ports)
    let vh ← if asked.isSome then stored id (Sha256.digest (vectorsDoc b.hash s).compress)
      else committed id
    lift (reproduces b.hash vh s)
    let r ← record b.hash vh path
    let r? ← run.mapM (record b.hash vh)
    let j : Judge := { id, specHash := b.hash, vectorsHash := vh, inputs := l.inputs, map := l.map
                       vars := b.vars, ports := b.ports, base := s
                       reading := asked.map fun _ => c }
    for v in ← lift (verdicts j r r?) do
      IO.println v.compress
    return 0
  catch e =>
    IO.eprintln s!"rtp_conform: {e}"
    return 1

/-- `lake exe rtp_conform <spec> <capture> <run> [<assignment>]`: judge a captured graph beside
the run of its target, or `lake exe rtp_conform <spec> <run> [<assignment>]` a run record alone,
against a spec, at the default assignment or the one named, which holds `=`, one verdict per line,
the reason and exit 1 when it cannot be bound. `lake exe rtp_conform adapter` prints the tensor
library's graph adapter, the script the capture offers each exported node to. -/
def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | [id, path] => conform id path none none
  | [id, path, x] => if x.contains '=' then conform id path none (some x)
      else conform id path (some x) none
  | [id, path, run, a] => conform id path (some run) (some a)
  | _ => usageExit "rtp_conform"
      "<spec> <capture> <run> [<assignment>] | <spec> <run> [<assignment>] | adapter"
