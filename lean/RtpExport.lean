import RunThePaper.Usage
import RunThePaper.Artifact.Export

open RunThePaper RunThePaper.Artifact

/-- `lake exe rtp_export <spec>`, from `lean/`: print the spec's artifact as JSON; the usage and
exit 2 for an id `specs.json` does not list; the reason and exit 1 when the export fails. -/
unsafe def main : List String → IO UInt32
  | [id] => do
    try
      match ← exportSpec id with
      | some j =>
        IO.println j.compress
        return 0
      | none =>
        IO.eprintln s!"rtp_export: specs.json lists no spec {id}"
        usageExit "rtp_export" "<spec>"
    catch e =>
      IO.eprintln s!"rtp_export: {e}"
      return 1
  | _ => usageExit "rtp_export" "<spec>"
