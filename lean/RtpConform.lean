import NN.Runtime.PyTorch.Export.TorchExport
import RunThePaper.Usage

/-- `lake exe rtp_conform <spec> <capture>`: judge a captured graph against a spec.
`lake exe rtp_conform adapter` prints the tensor library's graph adapter, the script the capture
offers each exported node to. -/
def main : List String → IO UInt32
  | ["adapter"] => do IO.print (Export.PyTorch.TorchExport.script {}); pure 0
  | _ => RunThePaper.usageExit "rtp_conform" "<spec> <capture> | adapter"
