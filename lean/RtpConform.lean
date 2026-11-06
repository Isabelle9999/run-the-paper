import RunThePaper.Usage

/-- `lake exe rtp_conform <spec> <capture>`: judge a captured graph against a spec. -/
def main (_ : List String) : IO UInt32 :=
  RunThePaper.usageExit "rtp_conform" "<spec> <capture>"
