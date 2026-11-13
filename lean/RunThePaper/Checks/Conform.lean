import RunThePaper.Conform.Ieee
import RunThePaper.Conform.Graph
import RunThePaper.Checks.Engines

/-!
# Checks of graph evaluation and the clause map

A small graph, read from the JSON a capture writes, is evaluated at the enclosed engine and at the
IEEE carrier in binary64 and in binary32, its output pinned: the enclosed bounds widened onto the
suites' grid, the IEEE bounds as the carrier holds them. A graph with a kind the evaluator does not
evaluate is refused naming the node. Then every entry of the GRPO clause map on the first drawn
case at the paper's reading, and the map's own check, so a change to a probe, to the evaluator or
to a carrier fails the build.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform
open FloatLib.Floats.Formats.BinaryInterchange

/-- a graph of the shape a capture writes: `exp (x - 1/3)` over its sum, through a broadcast
constant, a reduction and a reciprocal -/
def smallGraph : String :=
  "{\"shapes\": {\"x\": [2]}, \"inputs\": {\"x\": 0}, \"output\": 8, \"nodes\": [" ++
  "{\"id\": 0, \"kind\": \"input\", \"parents\": [], \"shape\": [2], \"port\": \"x\", \"aten\": \"\", \"source\": \"\"}," ++
  "{\"id\": 1, \"kind\": \"const\", \"parents\": [], \"shape\": [], \"value\": {\"shape\": [], \"data\": [\"1/3\"]}, \"aten\": \"\", \"source\": \"\"}," ++
  "{\"id\": 2, \"kind\": \"broadcast_to\", \"parents\": [1], \"shape\": [2], \"aten\": \"aten.sub.Tensor\", \"source\": \"\"}," ++
  "{\"id\": 3, \"kind\": \"sub\", \"parents\": [0, 2], \"shape\": [2], \"aten\": \"aten.sub.Tensor\", \"source\": \"\"}," ++
  "{\"id\": 4, \"kind\": \"exp\", \"parents\": [3], \"shape\": [2], \"aten\": \"aten.exp.default\", \"source\": \"\"}," ++
  "{\"id\": 5, \"kind\": \"reduce_sum\", \"parents\": [4], \"shape\": [], \"axes\": [0], \"keepdim\": false, \"aten\": \"aten.sum.default\", \"source\": \"\"}," ++
  "{\"id\": 6, \"kind\": \"broadcast_to\", \"parents\": [5], \"shape\": [2], \"aten\": \"aten.div.Tensor\", \"source\": \"\"}," ++
  "{\"id\": 7, \"kind\": \"inv\", \"parents\": [6], \"shape\": [2], \"aten\": \"aten.div.Tensor\", \"source\": \"\"}," ++
  "{\"id\": 8, \"kind\": \"mul_elem\", \"parents\": [4, 7], \"shape\": [2], \"aten\": \"aten.div.Tensor\", \"source\": \"\"}]}"

/-- the graph with its exponential replaced by a kind the evaluator does not evaluate -/
def reluGraph : String := smallGraph.replace "\"exp\"" "\"relu\""

/-- the bounds of a tensor of enclosures, `none` where there are none -/
def bounds (wide : Bool) (d : Dense Encl) : String :=
  s!"{d.shape} " ++ ", ".intercalate (d.data.toList.map fun
    | some I => let J := if wide then Encl.coarse I else I; s!"[{J.lo}, {J.hi}]"
    | none => "none")

/-- the input `x = [0, 1]` at a carrier -/
def smallInput {α : Type} [Context α] : List (String × Dense α) :=
  [("x", ⟨[2], #[(0 : ℚ), (1 : ℚ)].map (fun q : ℚ => (q : α))⟩)]

/-- evaluate a graph's text at a carrier and print its output node's bounds -/
def run {α : Type} [Context α] (text : String) (sum : Array α → α) (enc : α → Encl)
    (wide : Bool) : String :=
  match Json.parse text >>= Graph.read >>= fun g => (eval sum g smallInput).map (·, g.output) with
  | .ok (vals, out) => (vals[out]?.map fun d => bounds wide ⟨d.shape, d.data.map enc⟩).getD "none"
  | .error e => e

/-- info: [2] [72193413/268435456, 1155094611/4294967296], [3139872685/4294967296, 196242043/268435456] -/
#guard_msgs in
#eval IO.println (run smallGraph (fun xs : Array Encl => xs.foldl (· + ·) 0) id true)

/-- info: [2] [1211204485066401/4503599627370496, 605602242533201/2251799813685248], [3292395142304093/4503599627370496, 102887348197003/140737488355328] -/
#guard_msgs in
#eval IO.println (run smallGraph (Ieee.sum FloatFormat.binary64) Ieee.enc false)

/-- info: [2] [4512087/16777216, 2256045/8388608], [3066281/4194304, 3066283/4194304] -/
#guard_msgs in
#eval IO.println (run smallGraph (Ieee.sum FloatFormat.binary32) Ieee.enc false)

/-- info: node 4 (relu): the kind is not evaluated -/
#guard_msgs in
#eval IO.println (run reluGraph (Ieee.sum FloatFormat.binary32) Ieee.enc false)

/-- the first drawn case of the GRPO vectors at the enclosed engine -/
def firstCase : List (String × Dense Encl) :=
  enclCase ((cases GRPO.vectors.grid).headD [])

/-- info: true -/
#guard_msgs in
#eval IO.println (GRPO.clauses.check.toBool)

/--
info: c1: [] [6442450943/4294967296, 6442450945/4294967296]
c2: [] [6442450943/4294967296, 6442450945/4294967296]
c3: [2] [4294967295/4294967296, 4294967297/4294967296], [-4294967297/4294967296, -4294967295/4294967296]
c4: [2, 1] [7933938573/1073741824, 31735754295/4294967296], [1580030167/4294967296, 790015085/2147483648]
c6: [2, 1] [2576980377/2147483648, 5153960757/4294967296], [3435973835/4294967296, 1717986919/2147483648]
c5: [2, 1] [2576980377/2147483648, 5153960757/4294967296], [-1717986919/2147483648, -3435973835/4294967296]
c7: [2, 1] [-1/4294967296, 1/4294967296], [1580030167/4294967296, 790015085/2147483648]
c9: [2, 1] [-1/4294967296, 1/4294967296], [63201205/4294967296, 7900151/536870912]
c8: [2, 1] [2576980377/2147483648, 5153960757/4294967296], [-3499175045/4294967296, -1749587521/2147483648]
c12: [2] [4294967295/4294967296, 4294967297/4294967296], [4294967295/4294967296, 4294967297/4294967296]
c10: [2] [2576980377/2147483648, 5153960757/4294967296], [-3499175045/4294967296, -1749587521/2147483648]
c11: [] [413696427/2147483648, 827392857/4294967296]
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (GRPO.clauses.entries.map fun e =>
  s!"c{e.clause}: " ++ match e.probe (List.lookup · paperReading) firstCase with
    | .ok d => bounds true d
    | .error m => m))
