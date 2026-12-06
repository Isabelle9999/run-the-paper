import RunThePaper.Vectors.Bind
import RunThePaper.Checks.Engines

/-!
# Checks of the linked specs

The registry's GRPO entry is read out of the definition's records: its inputs are the constant
`rtp_vectors_inputs` names, and the spec's reading gives every option `rtp_variant` records the
value recorded for it, while a reading that gives one option another value is refused, naming the
variant and the option. Then the enclosed engine's refusals: a drawn case with no determined value
and a case that fails to evaluate refuse the suite, naming the case, and the singular cases are the
only ones written with no output.
-/

open Lean Meta RunThePaper RunThePaper.Vectors

/-- the GRPO entry of the registry -/
def grpoLinked : Option Linked := registry.lookup "rtp:grpo"

example : grpoLinked.map (·.inputs) = some GRPO.vectors := rfl

/-- info: the registry links RunThePaper.GRPO.vectors, the inputs RunThePaper.GRPO.grpoObjective records -/
#guard_msgs in
#eval show MetaM Unit from do
  let some l := grpoLinked | throwError "the registry links no rtp:grpo"
  let es := Artifact.declared (← getEnv) l.decl
  unless es.any (· == .inputs l.inputsName) do
    throwError "{l.inputsName} is not the inputs {l.decl} records"
  logInfo m!"the registry links {l.inputsName}, the inputs {l.decl} records"

/-- info: [(lengthNorm, [false, true]), (stdNorm, [false, true]), (stdSample, [false, true]), (clip, [1/5, none]), (kl, [1/25, none])] -/
#guard_msgs in
#eval IO.println (grpoLinked.map recorded |>.getD [])

/-- info: agrees -/
#guard_msgs in
#eval IO.println (match grpoLinked.map (agrees · paperReading) with
  | some (.ok ()) => "agrees"
  | some (.error e) => e
  | none => "no entry")

/-- the GRPO reading with the option `none` of `kl` read as the paper's coefficient -/
def keptKl (opt : String → Option String) : Except String GRPO.Variants := do
  let v ← GRPO.reading opt
  return if opt "kl" == some "none" then { v with kl := some (1 / 25) } else v

/-- info: the reading of kl=none is not the value rtp_variant records for it -/
#guard_msgs in
#eval IO.println (match agrees (linked% GRPO.grpoObjective keptKl grpo_sound) paperReading with
  | .ok () => "agrees"
  | .error e => e)

/-- a spec document's `lean` record, with the source digest when one is given -/
def leanDoc (source : Option String) : Json :=
  Json.mkObj [("lean", Json.mkObj ([("module", toJson "RunThePaper.Spec.GRPO")] ++
    (source.map fun s => [("source", toJson s)]).getD []))]

/--
info: ok
the spec document's source is not the text of RunThePaper.Spec.GRPO; run rtp export
the spec document records no source of RunThePaper.Spec.GRPO; run rtp export
-/
#guard_msgs in
#eval for (d, t) in [(leanDoc (some (Artifact.Sha256.digest "text")), "text"),
    (leanDoc (some (Artifact.Sha256.digest "text")), "text edited"), (leanDoc none, "text")] do
  IO.println (match current d t with
    | .ok () => "ok"
    | .error e => e)

/-- info: [zero mask, equal rewards] -/
#guard_msgs in
#eval IO.println (match grpoEnclosed with
  | .ok s => toString (((labels GRPO.vectors).zip s.cases).filterMap
      fun (p : (String × Case) × Row) => if p.2.out.isNone then some p.1.1 else none)
  | .error e => e)

/-- info: grid case 1: the definition determines no enclosure -/
#guard_msgs in
#eval IO.println (match enclosedSuite { GRPO.vectors with grid.seed := 1 } paperReading with
  | .ok _ => "a suite"
  | .error e => e)

/-- info: no reward: the case has no input reward of one dimension -/
#guard_msgs in
#eval IO.println (match enclosedSuite { GRPO.vectors with singular := [("no reward", [])] }
    paperReading with
  | .ok _ => "a suite"
  | .error e => e)
