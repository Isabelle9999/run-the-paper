import RunThePaper.Usage

/-- `lake exe rtp_export <spec>`: export one method spec as an artifact. -/
def main (_ : List String) : IO UInt32 :=
  RunThePaper.usageExit "rtp_export" "<spec>"
