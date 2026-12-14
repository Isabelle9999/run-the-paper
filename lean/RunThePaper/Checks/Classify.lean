import RunThePaper.Conform.Classify
import RunThePaper.Checks.Engines

/-!
# Checks of classification

Captures written in the module, of graphs over the first two drawn cases of the GRPO vectors, one
per shape, judged against the suite of the paper's reading of those cases, every verdict line
pinned: the GRPO objective written as a graph is consistent; with its clipping bound a binary32
rounding of the paper's, judged at binary32, unsupported for want of a proved bound on the IEEE
execution; the Dr. GRPO objective a variant, once
per reading of the standard deviation, which it does not compute, and at binary32 unsupported for
the same want, naming the first reading it accords with at the IEEE carrier; the variance a sum
over the group, at two outputs the sample variance, a variant at the sample reading, and at
binary32 unsupported naming it; with the importance ratio
inverted structural, at the ratio's clause and the node that inverts it; with the ratio reading
`logpRef` for `logpOld`, or the KL estimate reading `logpOld` for `logpRef`, structural at the
ratio's or the estimator's clause and the first node that separates from that clause's
sub-computation, no node computing it from its own ports; with the upper clipping bound `13/10`
structural at the epsilon's clause and the `min_elem` that applies the bound, and with the KL
estimate's constant zero at the estimator's clause and the subtraction of that constant, the nodes
whose replacement by the clause's value brings the output into accord; with
`c * c - c * c`, `c = 2 ^ 100`, added inside the ratio or to the output, which is zero over the
reals and overflows binary32, unsupported at binary32 as too wide, an enclosure with no bounds
showing no separation, and consistent at binary64; the objective plus one plus `e - e`,
`e = exp 100`, wide at both carriers, unsupported as too wide; plus one plus `s - s` of a sum of
`2 ^ 100`, exact over the reals and apart from the suite, structural at the group mean's clause
and the node that adds the one; the objective as `o + (((0 * o + b) + 1) - b) - 1`, `b = 2 ^ 60`,
exact over the reals and one off in every execution, and as `o + 2 ^ 32 * (o - o)`, never
consistent or structural, its enclosure wider than the suite's, unsupported for the same want,
where `o + (o - o)`, three times as wide, still fits; the Dr. GRPO objective one off in every
execution, as above, no variant, its IEEE enclosure outside Dr. GRPO's suite, unsupported for the
same want, naming Dr. GRPO's reading; and unsupported,
naming the reason, for a rejection, a port the capture lacks, a kind the evaluator does not
evaluate, graphs that differ in a constant across the shapes, an output reshaped to `[1]`, the
same values at a shape not the suite's, a variant of 1025 options beside the spec's, and the
inverted ratio judged with no clause map entry, a separation no clause covers. A check
graph records its wire kind as its operator. Each capture is judged beside the run of its own
graph, on every case the lower bound of its output's enclosure at the IEEE carrier; the GRPO
objective beside a run of the suite's midpoints shifted by one, or of a target that did not load,
is unsupported, the target's outputs outside the graph's enclosure at the first case.

Run records of the same cases are judged in black mode: the suite's own midpoints are consistent; the upper bound of the paper's reading at
the binary32 carrier, judged at binary32, unsupported for want of a proved bound, and Dr. GRPO's
the same, naming its reading; the midpoints of Dr. GRPO's suite a variant,
once per reading of the standard deviation; the midpoints shifted by one, and the midpoints with
the first case not finite, unsupported, never structural, a value outside both enclosures saying
nothing of the structure; and a target that did not load, or that raised on every case,
unsupported, naming the reason.

The binding `rtp_conform` makes before it judges: a capture and a run in files named by their
digests bind, and are refused in a file of another name, of another spec or of another suite; the
engine writes the default suite again, and one of another digest is refused; a capture beside the
run of its own graph and a run alone are judged, and a capture beside a run of another format,
target or ports, a capture alone or beside a capture, and a run beside a second run are refused.

An assignment named as `rtp_vectors` and `rtp_conform` read it: the defaults with the options the
pairs name, and refused for an option the variant lacks, a variant the spec lacks or a pair with
no `=`. Judged at Dr. GRPO's reading, on that reading's suite: the Dr. GRPO objective consistent,
naming the reading under `at`, and at binary32 unsupported for want of a proved bound, naming no
other reading, as no other is searched; the GRPO objective structural, localized at that reading,
at the clip's clause; the Dr. GRPO objective one off in every execution unsupported for the same
want, naming no reading.
-/

open Lean RunThePaper RunThePaper.Vectors RunThePaper.Conform RunThePaper.Artifact

/-- a node of a check graph: its kind, its parents, its symbolic shape and its attributes -/
abbrev Spec := String × List Nat × List String × List (String × Json)

/-- an input node of a port -/
def inp (p : String) (shape : List String) : Spec := ("input", [], shape, [("port", toJson p)])

/-- a scalar constant -/
def cst (q : String) : Spec :=
  ("const", [], [], [("value", Json.mkObj [("shape", toJson ([] : List Nat)), ("data", toJson [q])])])

/-- a reduction over one axis -/
def red (kind : String) (p axis : Nat) (shape : List String) : Spec :=
  (kind, [p], shape, [("axes", toJson [axis]), ("keepdim", toJson false)])

/-- a node with no attribute -/
def op (kind : String) (ps : List Nat) (shape : List String) : Spec := (kind, ps, shape, [])

/-- the shapes of a check graph's values -/
def gt : List String := ["g", "t"]
/-- one value per output -/
def gs : List String := ["g"]

/-- the five input nodes, the spec's ports in its order -/
def ins : List Spec :=
  [inp "logp" gt, inp "logpOld" gt, inp "logpRef" gt, inp "reward" gs, inp "mask" gt]

/-- the GRPO objective, the ratio's subtraction reading `ratio` and the upper clipping bound `hi` -/
def grpoNodes (ratio : List Nat) (hi : String) : List Spec := ins ++ [
  op "sub" ratio gt, op "exp" [5] gt,
  red "reduce_mean" 3 0 [], op "broadcast_to" [7] gs, op "sub" [3, 8] gs,
  op "mul_elem" [9, 9] gs, red "reduce_mean" 10 0 [], op "sqrt" [11] [],
  op "broadcast_to" [12] gs, op "inv" [13] gs, op "mul_elem" [9, 14] gs,
  op "reshape" [15] ["g", "1"], op "broadcast_to" [16] gt,
  cst "4/5", op "broadcast_to" [18] gt, cst hi, op "broadcast_to" [20] gt,
  op "max_elem" [6, 19] gt, op "min_elem" [22, 21] gt,
  op "mul_elem" [6, 17] gt, op "mul_elem" [23, 17] gt, op "min_elem" [24, 25] gt,
  op "sub" [2, 0] gt, op "exp" [27] gt, op "sub" [28, 27] gt, cst "1", op "broadcast_to" [30] gt,
  op "sub" [29, 31] gt, cst "1/25", op "broadcast_to" [33] gt, op "mul_elem" [34, 32] gt,
  op "sub" [26, 35] gt, op "mul_elem" [4, 36] gt, red "reduce_sum" 37 1 gs,
  red "reduce_sum" 4 1 gs, op "inv" [39] gs, op "mul_elem" [38, 40] gs, red "reduce_mean" 41 0 []]

/-- the Dr. GRPO objective: no standard deviation, no length, no KL term -/
def drNodes : List Spec := ins ++ [
  op "sub" [0, 1] gt, op "exp" [5] gt,
  red "reduce_mean" 3 0 [], op "broadcast_to" [7] gs, op "sub" [3, 8] gs,
  op "reshape" [9] ["g", "1"], op "broadcast_to" [10] gt,
  cst "4/5", op "broadcast_to" [12] gt, cst "6/5", op "broadcast_to" [14] gt,
  op "max_elem" [6, 13] gt, op "min_elem" [16, 15] gt,
  op "mul_elem" [6, 11] gt, op "mul_elem" [17, 11] gt, op "min_elem" [18, 19] gt,
  op "mul_elem" [4, 20] gt, red "reduce_sum" 21 1 gs, red "reduce_mean" 22 0 []]

/-- one graph as a capture writes it, at `g` outputs of `t` tokens -/
def graph (ns : List Spec) (g t : Nat) : Json :=
  let size : String → Nat := fun | "g" => g | "t" => t | _ => 1
  Json.mkObj [
    ("shapes", Json.mkObj [("logp", toJson [g, t]), ("logpOld", toJson [g, t]),
      ("logpRef", toJson [g, t]), ("reward", toJson [g]), ("mask", toJson [g, t])]),
    ("inputs", Json.mkObj [("logp", toJson 0), ("logpOld", toJson 1), ("logpRef", toJson 2),
      ("reward", toJson 3), ("mask", toJson 4)]),
    ("output", toJson (ns.length - 1)),
    ("nodes", toJson (ns.zipIdx.map fun ((kind, ps, s, more), k) => Json.mkObj ([
      ("id", toJson k), ("kind", toJson kind), ("parents", toJson ps), ("shape", toJson (s.map size)),
      ("aten", toJson kind), ("source", toJson s!"grpo.py:{k}")] ++ more)))]

/-- a capture of a graph in a format, at the shapes of the first two drawn cases -/
def capture (format : String) (ns : List Spec) : Json :=
  Json.mkObj [("specHash", toJson "spec"), ("vectorsHash", toJson "suite"),
    ("target", Json.mkObj [("repository", toJson "grpo.py"), ("entry", toJson "grpo")]),
    ("format", toJson format), ("lowered", toJson ([] : List String)),
    ("ports", Json.mkObj (["logp", "logpOld", "logpRef", "reward", "mask"].map fun p => (p, toJson p))),
    ("graphs", Json.arr #[graph ns 2 1, graph ns 2 2]), ("rejection", .null)]

/-- the first two drawn cases of the GRPO vectors -/
def few : Inputs := { GRPO.vectors with grid.sizes := [("g", [2]), ("t", [1, 2])], singular := [] }

/-- the GRPO variants, as the spec document lists them, the paper's reading the default -/
def grpoVars : List Var :=
  ((registry.lookup "rtp:grpo").map recorded |>.getD []).map fun (n, os) =>
    { id := s!"rtp:grpo:v:{n}", name := n, options := os, dflt := paperReading.lookup n }

/-- what a check capture is judged against: the two cases at the paper's reading -/
def checkJudge (s : Suite) : Judge :=
  { id := "rtp:grpo", specHash := "spec", vectorsHash := "suite", inputs := few,
    map := GRPO.clauses, vars := grpoVars, ports := ["logp", "logpOld", "logpRef", "reward", "mask"],
    base := s }

/-- a run record in a format, one output per case, none where no finite value came back -/
def runOf (format : String) (outs : List (Option (Dense ℚ))) : Json :=
  Json.mkObj [("specHash", toJson "spec"), ("vectorsHash", toJson "suite"),
    ("target", Json.mkObj [("repository", toJson "grpo.py"), ("entry", toJson "grpo")]),
    ("format", toJson format),
    ("ports", Json.mkObj (["logp", "logpOld", "logpRef", "reward", "mask"].map fun p => (p, toJson p))),
    ("outputs", toJson (outs.map fun
      | some d => Json.mkObj [("value", d.json)]
      | none => Json.mkObj [("notFinite", toJson "entry 0 is nan")])),
    ("reason", .null)]

/-- the run of a capture's own graph: on every case the lower bound of the output's enclosure at
the IEEE carrier, zero where it has none, no value where the graph does not evaluate -/
def own (cap : Json) : Json :=
  match defaults grpoVars >>= suite few, Capture.read cap with
  | .ok s, .ok c => runOf ((toJson c.format).getStr?.toOption.getD "") (s.cases.map fun r =>
      (graphOf c r.inputs).bind fun g => (values (floatFormat c.format) g r.inputs).toOption.map
        fun v => let e := v.ieee.getD g.output none'; ⟨e.shape, e.data.map (·.elim 0 (·.lo))⟩)
  | _, _ => .null

/-- the verdict lines of a capture, judged by `k` of the check judge beside a run, by default the
run of its own graph -/
def lines (cap : Json) (k : Judge → Judge := id) (run : Json := own cap) : String :=
  match defaults grpoVars >>= suite few, Capture.read cap, Run.read run with
  | .ok s, .ok c, .ok r =>
    "\n".intercalate ((classify (k (checkJudge s)) c "capture" r "run").map (·.compress))
  | .error e, _, _ | _, .error e, _ | _, _, .error e => e

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"consistent","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"suite","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5")))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" (grpoNodes [0, 1] "5033165/4194304")))

/--
info: {"assignment":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"variant","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"547087f62079a112608f08fda3ddb7faaa221f6d7930cd3efad37ec7cf0e436f","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"}
{"assignment":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"true"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"variant","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"eff91019f43e3989d21fd1fb222f64791a7c7f38ea7930c7840dfe0eaa6c2be1","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"}
-/
#guard_msgs in
#eval IO.println (lines (capture "binary64" drNodes))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32, where the output accords with clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=false","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" drNodes))

/-- the GRPO objective with the variance a sum over the group, at two outputs the sample variance -/
def sampleStd : List Spec := (grpoNodes [0, 1] "6/5").set 11 (red "reduce_sum" 10 0 [])

/-- info: {"assignment":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"1/25","rtp:grpo:v:lengthNorm":"true","rtp:grpo:v:stdNorm":"true","rtp:grpo:v:stdSample":"true"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"variant","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"c201c0fcea4a09c2cabe07d8c0d188bf39928710b93188418f6f692c76fd0489","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" sampleStd))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32, where the output accords with clip=1/5,kl=1/25,lengthNorm=true,stdNorm=true,stdSample=true","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" sampleStd))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c4","code":"sub at grpo.py:5","node":5},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [1, 0] "6/5")))

/-- the GRPO objective with the KL estimate's log difference reading `logpOld` for `logpRef` -/
def klOld : List Spec := (grpoNodes [0, 1] "6/5").set 27 (op "sub" [1, 0] gt)

/-- the GRPO objective with the KL estimate's constant zero, not one -/
def klZero : List Spec := (grpoNodes [0, 1] "6/5").set 30 (cst "0")

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c4","code":"sub at grpo.py:5","node":5},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 2] "6/5")))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c7","code":"sub at grpo.py:27","node":27},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" klOld))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c6","code":"min_elem at grpo.py:23","node":23},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "13/10")))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c7","code":"sub at grpo.py:32","node":32},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" klZero))

/-- `c * c - c * c` with `c = 2 ^ 100`, as nodes from `k`, then broadcast to the per-token shape -/
def overflow (k : Nat) (shape : List String) : List Spec :=
  [cst "1267650600228229401496703205376", op "mul_elem" [k, k] [], op "sub" [k + 1, k + 1] [],
    op "broadcast_to" [k + 2] shape]

/-- the GRPO objective with the overflow added to the ratio's log difference -/
def ratioOverflow : List Spec :=
  ins ++ overflow 5 gt ++ [op "sub" [0, 1] gt, op "add" [9, 8] gt] ++
    ((grpoNodes [0, 1] "6/5").drop 6).map fun (kind, ps, s, more) =>
      (kind, ps.map fun p => if p == 5 then 10 else if p > 5 then p + 5 else p, s, more)

/-- the GRPO objective with the overflow added to its output -/
def outputOverflow : List Spec :=
  grpoNodes [0, 1] "6/5" ++ (overflow 43 []).take 3 ++ [op "add" [42, 45] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the graph's enclosure is too wide to judge at node 47","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" ratioOverflow))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the graph's enclosure is too wide to judge at node 46","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" outputOverflow))

/-- the GRPO objective plus one plus `e - e`, `e = exp 100`: wide at both carriers, one off -/
def expOffByOne : List Spec :=
  grpoNodes [0, 1] "6/5" ++ [cst "100", op "exp" [43] [], op "sub" [44, 44] [], cst "1",
    op "add" [46, 45] [], op "add" [42, 47] []]

/-- the GRPO objective plus one plus `s - s`, `s` the sum of `2 ^ 100` once per output: exact at
the enclosed engine, wide at the IEEE carrier by the reordering bound, one off -/
def sumOffByOne : List Spec :=
  grpoNodes [0, 1] "6/5" ++ [cst "0", op "broadcast_to" [43] gs, op "mul_elem" [3, 44] gs,
    cst "1267650600228229401496703205376", op "broadcast_to" [46] gs, op "add" [45, 47] gs,
    red "reduce_sum" 48 0 [], op "sub" [49, 49] [], cst "1", op "add" [51, 50] [],
    op "add" [42, 52] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the graph's enclosure is too wide to judge at node 48","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" expOffByOne))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c11","code":"add at grpo.py:53","node":53},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" sumOffByOne))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c11","code":"add at grpo.py:53","node":53},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" sumOffByOne))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"consistent","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"suite","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" outputOverflow))

/-- the GRPO objective `o` as `o + (((0 * o + b) + 1) - b) - 1`, `b = 2 ^ 60`: exact over the
reals, one off in every execution of either format -/
def floatOffByOne : List Spec :=
  grpoNodes [0, 1] "6/5" ++ [cst "0", op "mul_elem" [43, 42] [], cst "1152921504606846976",
    op "add" [44, 45] [], cst "1", op "add" [46, 47] [], op "sub" [48, 45] [],
    op "sub" [49, 47] [], op "add" [42, 50] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary64","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" floatOffByOne))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" floatOffByOne))

/-- the GRPO objective `o` as `o + (o - o)`: the objective, its enclosure over the reals three
times as wide and still within the suite's -/
def selfSub : List Spec := grpoNodes [0, 1] "6/5" ++ [op "sub" [42, 42] [], op "add" [42, 43] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"consistent","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"suite","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" selfSub))

/-- the GRPO objective `o` as `o + 2 ^ 32 * (o - o)`: the objective, its enclosure over the reals
wider than the suite's -/
def wideSub : List Spec := grpoNodes [0, 1] "6/5" ++
  [op "sub" [42, 42] [], cst "4294967296", op "mul_elem" [44, 43] [], op "add" [42, 45] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary64","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" wideSub))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the capture rejects aten.gather.default at grpo.py:3: NotImplementedError: unsupported PyTorch op: aten.gather.default","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines ((capture "binary64" drNodes).mergeObj (Json.mkObj [("graphs", .null),
  ("rejection", Json.mkObj [("operator", toJson "aten.gather.default"),
    ("source", toJson "grpo.py:3"),
    ("reason", toJson "NotImplementedError: unsupported PyTorch op: aten.gather.default")])])))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the capture gives the spec's input mask no argument","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines ((capture "binary64" drNodes).mergeObj (Json.mkObj [("ports",
  Json.mkObj (["logp", "logpOld", "logpRef", "reward"].map fun p => (p, toJson p)))])))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"node 6 (relu): the kind is not evaluated","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (drNodes.set 6 (op "relu" [5] gt))))

/-- the Dr. GRPO objective `o` as `o + (((0 * o + b) + 1) - b) - 1`, `b = 2 ^ 60`: Dr. GRPO's
value over the reals, one off in every execution -/
def drOffByOne : List Spec :=
  drNodes ++ [cst "0", op "mul_elem" [24, 23] [], cst "1152921504606846976",
    op "add" [25, 26] [], cst "1", op "add" [27, 28] [], op "sub" [29, 26] [],
    op "sub" [30, 28] [], op "add" [23, 31] []]

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary64, where the output accords with clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=false","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" drOffByOne))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the capture's graphs differ across the suite's shapes","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines ((capture "binary64" (grpoNodes [0, 1] "6/5")).mergeObj (Json.mkObj
  [("graphs", Json.arr #[graph (grpoNodes [0, 1] "6/5") 2 1,
    graph (grpoNodes [0, 1] "13/10") 2 2])])))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the graph's output has shape [1], the signature's is []","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5" ++ [op "reshape" [42] ["1"]])))

/-- a variant of 1025 options beside the GRPO variants -/
def pad (j : Judge) : Judge :=
  let v : Var := { id := "rtp:grpo:v:pad", name := "pad", options := (List.range 1025).map toString
                   dflt := some "0" }
  { j with vars := j.vars ++ [v] }

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the spec's variants give 32800 assignments, more than 1024","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5")) pad)

/-- the judge with no clause map entry -/
def unmapped (j : Judge) : Judge := { j with map := ⟨[]⟩ }

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the graph separates at node 42, which no clause covers","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [1, 0] "6/5")) unmapped)

/-- the midpoint of every enclosure -/
def mid (d : Dense (ℚ × ℚ)) : Dense ℚ := ⟨d.shape, d.data.map fun (lo, hi) => (lo + hi) / 2⟩

/-- the outputs of the two cases at the paper's reading but for `a`, each enclosure read by `f` -/
def outputsAt (a : List (String × String)) (f : Dense (ℚ × ℚ) → Dense ℚ) :
    List (Option (Dense ℚ)) :=
  let c := grpoVars.map fun v => (v, (a.lookup v.name).getD ((paperReading.lookup v.name).getD ""))
  match suite few c with
  | .ok s => s.cases.map (·.out.map f)
  | .error _ => []

/-- the upper bound of the paper's reading but for `a` at the binary32 carrier, on every judged
case -/
def binary32Hi (a : List (String × String) := []) : List (Option (Dense ℚ)) :=
  match defaults grpoVars >>= suite few with
  | .ok s => s.cases.map fun r => r.out.bind fun _ =>
    match few.eval (fun n => a.lookup n <|> paperReading.lookup n) (ieeeCase .binary32 r.inputs) with
    | .ok d => some ⟨d.shape, (ieeeEncl d).data.map fun e => (e.map (·.hi)).getD 0⟩
    | .error _ => none
  | .error _ => []

/-- the black verdict lines of a run record -/
def blackLines (run : Json) : String :=
  match defaults grpoVars >>= suite few, Run.read run with
  | .ok s, .ok r => "\n".intercalate ((classifyRun (checkJudge s) r "run").map (·.compress))
  | .error e, _ | _, .error e => e

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"consistent","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"suite","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary64" (outputsAt [] mid)))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary32" binary32Hi))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32, where the output accords with clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=false","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary32"
  (binary32Hi [("lengthNorm", "false"), ("stdNorm", "false"), ("kl", "none")])))

/--
info: {"assignment":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"variant","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"547087f62079a112608f08fda3ddb7faaa221f6d7930cd3efad37ec7cf0e436f","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"}
{"assignment":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"true"},"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"variant","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"eff91019f43e3989d21fd1fb222f64791a7c7f38ea7930c7840dfe0eaa6c2be1","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"}
-/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary64"
  (outputsAt [("lengthNorm", "false"), ("stdNorm", "false"), ("kl", "none")] mid)))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"the run's value lies outside the suite and the spec's IEEE enclosure at binary64; without a graph a numerical and a structural difference look alike","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary64"
  (outputsAt [] fun d => ⟨d.shape, (mid d).data.map (· + 1)⟩)))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"the run's value lies outside the suite and the spec's IEEE enclosure at binary64; without a graph a numerical and a structural difference look alike","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines (runOf "binary64" ((outputsAt [] mid).set 0 none)))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"the run has no outputs: ModuleNotFoundError: No module named 'grpo'","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines ((runOf "binary64" []).mergeObj (Json.mkObj [("outputs", .null),
  ("reason", toJson "ModuleNotFoundError: No module named 'grpo'")])))

/-- info: {"assignment":null,"captureHash":null,"inputsHash":"run","localization":null,"mode":"black","outcome":"unsupported","reason":"the target raised on case 1: PermissionError: write refused","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (blackLines ((runOf "binary64" []).mergeObj (Json.mkObj [("outputs",
  toJson ((outputsAt [] mid).map fun _ =>
    Json.mkObj [("reason", toJson "PermissionError: write refused")]))])))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the target's outputs do not lie in its captured graph's enclosure at case 1","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5"))
  (run := runOf "binary64" (outputsAt [] fun d => ⟨d.shape, (mid d).data.map (· + 1)⟩)))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the run records 0 outputs for the suite's 2 cases","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5"))
  (run := (runOf "binary64" []).mergeObj (Json.mkObj [("outputs", .null),
    ("reason", toJson "ModuleNotFoundError: No module named 'grpo'")])))

/-- info: {"assignment":null,"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"the run records 1 outputs for the suite's 2 cases","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5"))
  (run := runOf "binary64" ((outputsAt [] mid).take 1)))

/-- how a record of text `doc` binds in a file named by `name` of its digest, the spec `sh` and
the suite `vh` named, the digest written `h` -/
def binds (name : String → String) (doc : Json) (sh : String := "spec") (vh : String := "suite") :
    String :=
  let h := Sha256.digest doc.compress
  match bindRecord sh vh (name h) doc.compress with
  | .ok (.inl _, g) => s!"a capture of {if g == h then "h" else g}"
  | .ok (.inr _, g) => s!"a run of {if g == h then "h" else g}"
  | .error e => e.replace h "h"

/-- the Dr. GRPO objective in binary64 as a check capture writes it -/
def drCap : Json := capture "binary64" drNodes

/-- info: a capture of h -/
#guard_msgs in
#eval IO.println (binds (s!"capture.{·}.json") drCap)

/-- info: a run of h -/
#guard_msgs in
#eval IO.println (binds (s!"run.{·}.json") (own drCap))

/-- info: capture.aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa.json holds the capture or run of h -/
#guard_msgs in
#eval IO.println (binds (fun _ => s!"capture.{"".pushn 'a' 64}.json") drCap)

/-- info: run.h.json.txt holds the capture or run of h -/
#guard_msgs in
#eval IO.println (binds (s!"run.{·}.json.txt") (own drCap))

/-- info: the capture is of the spec spec, latest.json names another -/
#guard_msgs in
#eval IO.println (binds (s!"capture.{·}.json") drCap (sh := "another"))

/-- info: the run is of the suite suite, latest.json names stale -/
#guard_msgs in
#eval IO.println (binds (s!"run.{·}.json") (own drCap) (vh := "stale"))

/-- the outcomes of a capture or a run, each a kind and a document, judged by the check judge
beside a record or none, or why they are not judged -/
def paired (d : String × Json) (r? : Option (String × Json)) : String :=
  let held (k : String) (x : Json) :=
    bindRecord "spec" "suite" s!"{k}.{Sha256.digest x.compress}.json" x.compress
  let out := do
    let s ← defaults grpoVars >>= suite few
    verdicts (checkJudge s) (← held d.1 d.2) (← r?.mapM fun (k, x) => held k x)
  match out with
  | .ok vs => ",".intercalate (vs.map fun v => (v.getObjValAs? String "outcome").toOption.getD "")
  | .error e => e

/-- the GRPO objective in binary64 as a check capture writes it -/
def grpoCap : Json := capture "binary64" (grpoNodes [0, 1] "6/5")

/-- info: consistent -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) (some ("run", own grpoCap)))

/-- info: consistent -/
#guard_msgs in
#eval IO.println (paired ("run", runOf "binary64" (outputsAt [] mid)) none)

/-- info: the run is of another target, format or ports than the capture -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) (some ("run", (own grpoCap).mergeObj
  (Json.mkObj [("format", toJson "binary32")]))))

/-- info: the run is of another target, format or ports than the capture -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) (some ("run", (own grpoCap).mergeObj
  (Json.mkObj [("target", Json.mkObj [("repository", toJson "other.py"),
    ("entry", toJson "grpo")])]))))

/-- info: the run is of another target, format or ports than the capture -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) (some ("run", (own grpoCap).mergeObj
  (Json.mkObj [("ports", Json.mkObj (["logp", "logpOld", "logpRef", "reward", "weights"].map
    fun p => (p, toJson p)))]))))

/-- info: a capture is judged beside a run record of its target -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) none)

/-- info: a capture is judged beside a run record of its target -/
#guard_msgs in
#eval IO.println (paired ("capture", grpoCap) (some ("capture", grpoCap)))

/-- info: a run record is judged alone -/
#guard_msgs in
#eval IO.println (paired ("run", own grpoCap) (some ("run", own grpoCap)))

/-- whether the engine writes the default suite of the two cases again, as the suite of digest
`vh`, its own digest written `h` -/
def again (vh : String → String) : String :=
  match defaults grpoVars >>= suite few with
  | .ok s =>
    let h := Sha256.digest (vectorsDoc "spec" s).compress
    match reproduces "spec" (vh h) s with
    | .ok () => "reproduced"
    | .error e => e.replace h "h"
  | .error e => e

/-- info: reproduced -/
#guard_msgs in
#eval IO.println (again id)

/-- info: the engine writes the suite h, not the committed suite -/
#guard_msgs in
#eval IO.println (again fun _ => "suite")

/-- the assignment the pairs `a` name, as `rtp_vectors` and `rtp_conform` read it, or why none -/
def reads (a : String) : String :=
  match named grpoVars a with
  | .ok c => ",".intercalate (c.map fun (v, o) => s!"{v.name}={o}")
  | .error e => e

/-- info: lengthNorm=false,stdNorm=false,stdSample=false,clip=1/5,kl=none -/
#guard_msgs in
#eval IO.println (reads "lengthNorm=false,stdNorm=false,kl=none")

/-- info: maybe is no option of rtp:grpo:v:lengthNorm -/
#guard_msgs in
#eval IO.println (reads "lengthNorm=maybe")

/-- info: the spec declares no variant width -/
#guard_msgs in
#eval IO.println (reads "width=1")

/-- info: lengthNorm is no name=option -/
#guard_msgs in
#eval IO.println (reads "lengthNorm")

/-- the check judge at the reading the pairs `a` name, on that reading's suite of the two cases -/
def atReading (a : String) (j : Judge) : Judge :=
  match named grpoVars a >>= fun c => (suite few c).map (c, ·) with
  | .ok (c, s) => { j with reading := some c, base := s }
  | .error _ => j

/-- Dr. GRPO's reading: no length or standard deviation normalization, no KL term -/
def drReading : String := "lengthNorm=false,stdNorm=false,kl=none"

/-- info: {"assignment":null,"at":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"consistent","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"suite","source":"enclosure","theorem":"RunThePaper.Conform.within_sound","width":"3/4294967296"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" drNodes) (atReading drReading))

/-- info: {"assignment":null,"at":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary32","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary32" drNodes) (atReading drReading))

/-- info: {"assignment":null,"at":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":"capture","inputsHash":"capture","localization":{"clause":"rtp:grpo:c5","code":"min_elem at grpo.py:26","node":26},"mode":"white","outcome":"structural","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":{"id":"RunThePaper.Conform.apart_sound","source":"proved_bound"},"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" (grpoNodes [0, 1] "6/5")) (atReading drReading))

/-- info: {"assignment":null,"at":{"rtp:grpo:v:clip":"1/5","rtp:grpo:v:kl":"none","rtp:grpo:v:lengthNorm":"false","rtp:grpo:v:stdNorm":"false","rtp:grpo:v:stdSample":"false"},"captureHash":"capture","inputsHash":"capture","localization":null,"mode":"white","outcome":"unsupported","reason":"no proved bound for the IEEE execution at binary64","runHash":"run","schemaVersion":"1.6.0","specHash":"spec","target":{"entry":"grpo","repository":"grpo.py"},"tolerance":null,"vectorsHash":"suite"} -/
#guard_msgs in
#eval IO.println (lines (capture "binary64" drOffByOne) (atReading drReading))
