import NN.Runtime.PyTorch.Export.TorchExport
import RunThePaper.Conform.Classify
import RunThePaper.Usage

/-!
# rtp_conform

`lake exe rtp_conform <spec> <capture>`, paths from `lean/`: the verdicts of a capture, one
`Verdict` per line, white for a `capture.<hash>.json` and black for a run record `run.<hash>.json`.
Either is bound to the documents `latest.json` names: its file name says the digest of its text,
its spec hash is the spec document's and its suite hash the default suite's, and the enclosed
engine must reproduce that suite, so the cases judged are the ones the suite states. `lake exe rtp_conform adapter` prints the tensor library's graph adapter, the script
the capture offers each exported node to.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform RunThePaper.Artifact

/-- the verdicts of a capture or a run, or the reason on standard error -/
def conform (id path : String) : IO UInt32 := do
  try
    let some l := registry.lookup id | throw (IO.userError s!"rtp_conform links no spec {id}")
    let b ← bound "rtp_conform" id l
    let vh ← committed id
    let text ← IO.FS.readFile path
    let h := Sha256.digest (text.dropSuffix "\n").toString
    let name := (System.FilePath.mk path).fileName.getD ""
    let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
    let d : Capture ⊕ Run ← if name == s!"capture.{h}.json" then
        .inl <$> lift (Json.parse text >>= Capture.read)
      else if name == s!"run.{h}.json" then .inr <$> lift (Json.parse text >>= Run.read)
      else throw (IO.userError s!"{name} holds the capture or run of {h}")
    let (what, sh, svh) := match d with
      | .inl c => ("capture", c.specHash, c.vectorsHash)
      | .inr r => ("run", r.specHash, r.vectorsHash)
    unless sh == b.hash do
      throw (IO.userError s!"the {what} is of the spec {sh}, latest.json names {b.hash}")
    unless svh == vh do
      throw (IO.userError s!"the {what} is of the suite {svh}, latest.json names {vh}")
    let s ← lift (defaults b.vars >>= suite l.inputs >>= checked b.ports)
    let again := Sha256.digest (vectorsDoc b.hash s).compress
    unless again == vh do
      throw (IO.userError s!"the engine writes the default suite {again}, not the committed {vh}")
    let j : Judge := { id, specHash := b.hash, vectorsHash := vh, inputs := l.inputs, map := l.map
                       vars := b.vars, ports := b.ports, base := s }
    for v in (match d with | .inl c => classify j c h | .inr r => classifyRun j r h) do
      IO.println v.compress
    return 0
  catch e =>
    IO.eprintln s!"rtp_conform: {e}"
    return 1

/-- `lake exe rtp_conform <spec> <capture>`: judge a captured graph or a run record against a spec,
one verdict per line, the reason and exit 1 when it cannot be bound. `lake exe rtp_conform adapter` prints the
tensor library's graph adapter, the script the capture offers each exported node to. -/
def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | [id, path] => conform id path
  | _ => usageExit "rtp_conform" "<spec> <capture> | adapter"
