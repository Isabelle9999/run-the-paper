import NN.Runtime.PyTorch.Export.TorchExport
import NN.Runtime.PyTorch.Import.TorchExport
import NN.IR.Semantics

/-!
Spike, driven by `capture.py`: `adapter` prints the graph adapter the tensor library generates;
`replay <graph.json> <input.json>` reads a captured graph and one input and prints the value of each
graph output, evaluated by the library's importer and evaluator over `Float`.
-/

open TorchLean

def readJson (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

def replay (graphPath inputPath : String) : IO Unit := do
  let json ← readJson graphPath
  let captured ← IO.ofExcept (Import.PyTorch.TorchExport.parseGraph json)
  let payload ← IO.ofExcept (Import.PyTorch.TorchExport.parsePayload json)
  let node ← IO.ofExcept (captured.graph.getNode captured.inputId)
  let some input := Import.PyTorch.parseTensor node.outShape (← readJson inputPath)
    | throw (IO.userError "the input does not have the graph's input shape")
  for id in captured.outputIds do
    let out ← IO.ofExcept (NN.IR.Graph.denote (α := Float) captured.graph payload
      (Spec.SomeTensor.ofTensor input) id)
    IO.println (repr out.tensor)

def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | ["replay", graph, input] => do replay graph input; pure 0
  | _ => do IO.eprintln "usage: adapter | replay <graph.json> <input.json>"; pure 2
