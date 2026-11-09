import RunThePaper.Usage

/-- `lake exe rtp_vectors <spec>`: evaluate one spec on its input grid into a vector suite. -/
def main (_ : List String) : IO UInt32 :=
  RunThePaper.usageExit "rtp_vectors" "<spec>"
