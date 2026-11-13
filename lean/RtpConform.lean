import NN.Runtime.PyTorch.Export.TorchExport
import RunThePaper.Conform.Classify
import RunThePaper.Usage

/-!
# rtp_conform

`lake exe rtp_conform <spec> <capture>`, paths from `lean/`: the verdicts of a capture, one
`Verdict` per line. The capture is bound to the documents `latest.json` names: its file name says
the digest of its text, its spec hash is the spec document's and its suite hash the default
suite's, and the enclosed engine must reproduce that suite, so the cases judged are the ones the
suite states. `lake exe rtp_conform adapter` prints the tensor library's graph adapter, the script
the capture offers each exported node to.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform RunThePaper.Artifact

/-- the verdicts of a capture, or the reason on standard error -/
def conform (id path : String) : IO UInt32 := do
  try
    let some l := registry.lookup id | throw (IO.userError s!"rtp_conform links no spec {id}")
    let b ← bound "rtp_conform" id l
    let vh ← committed id
    let text ← IO.FS.readFile path
    let h := Sha256.digest (text.dropSuffix "\n").toString
    let name := (System.FilePath.mk path).fileName.getD ""
    unless name == s!"capture.{h}.json" do
      throw (IO.userError s!"{name} holds the capture of {h}")
    let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
    let c ← lift (Json.parse text >>= Capture.read)
    unless c.specHash == b.hash do
      throw (IO.userError s!"the capture is of the spec {c.specHash}, latest.json names {b.hash}")
    unless c.vectorsHash == vh do
      throw (IO.userError s!"the capture is of the suite {c.vectorsHash}, latest.json names {vh}")
    let s ← lift (defaults b.vars >>= suite l.inputs >>= checked b.ports)
    let again := Sha256.digest (vectorsDoc b.hash s).compress
    unless again == vh do
      throw (IO.userError s!"the engine writes the default suite {again}, not the committed {vh}")
    let j : Judge := { id, specHash := b.hash, vectorsHash := vh, inputs := l.inputs, map := l.map
                       vars := b.vars, ports := b.ports, base := s }
    for v in classify j c h do
      IO.println v.compress
    return 0
  catch e =>
    IO.eprintln s!"rtp_conform: {e}"
    return 1

/-- `lake exe rtp_conform <spec> <capture>`: judge a captured graph against a spec, one verdict per
line, the reason and exit 1 when it cannot be bound. `lake exe rtp_conform adapter` prints the
tensor library's graph adapter, the script the capture offers each exported node to. -/
def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | [id, path] => conform id path
  | _ => usageExit "rtp_conform" "<spec> <capture> | adapter"
