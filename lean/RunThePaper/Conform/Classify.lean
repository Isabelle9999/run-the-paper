import RunThePaper.Conform.Graph
import RunThePaper.Conform.Ieee
import RunThePaper.Vectors.Bind

/-!
# Classification

A capture judged against a spec: its graphs evaluated on every case of the default assignment's
suite at the enclosed engine and at the IEEE carrier of the capture's format, then the outcome.
A judged case is one whose suite case has an output. An enclosure fits a reference when it meets
it and is no wider, and is apart from it when both have bounds and they do not meet; one with no
bounds, an overflow, is neither. On a judged case a node accords with a reference when its
enclosure at the enclosed engine fits the reference and its enclosure at the IEEE carrier meets
it. The width bound is what makes agreement a tolerance: the node's value over the reals then lies
within twice the reference's width of the reference (`within_sound`), and apart enclosures hold
different values (`apart_sound`), where meeting alone would let a wide
enclosure, `x - x` of a wide `x`, pass any value. The outcomes are decided in this order:

- `unsupported`, naming the reason: the capture's rejection, a port the spec's signature does not
  have or lacks, a kind the evaluator does not evaluate, graphs that differ across shapes, more
  than 1024 assignments, a case with no graph or a graph that does not evaluate, an output whose
  shape on a judged case is not the suite's;
- `unsupported`, `the run records <m> outputs for the suite's <n> cases`: the run of the same
  target beside the capture, a short one or one with no outputs, records another number of outputs
  than the suite has cases, checked before any output is compared;
- `unsupported`, `the target's outputs do not lie in its captured graph's enclosure at case <n>`:
  the run of the same target beside the capture, its outputs as a black box, has on judged case
  `n`, counted from 1, no finite value of the output's shape, or one outside the output's
  enclosure at the IEEE carrier of the format. This checks the captured graph against the code's
  own outputs, which catches a real divergence, such as a lowering that differs from the eager
  kernel; it is no check of good faith. The sandbox protects the repository, the checker, the
  artifacts, the user's files, terminal and network from the target; a verdict is about the code
  as it runs and assumes the code does not act against the judge: the target runs in the process
  that writes each record, so code that detects it is judged can return any values, and no check
  in its own process can prevent that;
- `consistent`: the graph's output fits the suite's enclosures at both carriers, over the reals
  and in every execution of the format, the tolerance the suite's enclosures under `within_sound`,
  with the suite's widest enclosure, the width it doubles;
- `unsupported`, `no proved bound for the IEEE execution at <format>`: it accords with the spec at
  the IEEE carrier of the format, a comparison no theorem bounds, so `numerical` is not emitted;
- `variant`: every other assignment of the document's variants, in its order, whose suite's
  enclosures the output fits at both carriers, one verdict per such assignment, the tolerance
  that suite's enclosures under `within_sound`, with that suite's widest enclosure;
- `unsupported`, `no proved bound for the IEEE execution at <format>, where the output accords
  with <assignment>`: no other assignment's suite encloses it, and it accords with the spec at
  the IEEE carrier at one of them, the first in the document's order, so a reading the paper
  leaves open is never `structural` for want of a bound, as at binary32, where a unit in the last
  place is wider than a suite;
- `unsupported`, `the graph's enclosure is too wide to judge at node <n>`, the output: on no
  judged case is an enclosure of the output, at either carrier, apart from the suite's, so nothing
  shows a separation;
- `structural`: the tolerance `apart_sound`, localized at the default assignment, over the nodes
  that are the output or one of its ancestors. An entry of the clause map is realized by such a node when its shape, unit axes
  dropped, is the entry's and it accords with the entry at the IEEE carrier on every judged case;
  the clause is the first entry no node realizes and no realized entry consumes, directly or
  through other entries, as a realized consumer shows the graph computes the entry's value
  factored another way, passing over one with candidates none of whose replacements by the
  entry's probe, as below, brings a separated case, a judged one whose output does not accord
  with the spec at the IEEE carrier, into accord, when a later such entry has a candidate whose
  replacement brings the output into accord: the separation is first explained at that later
  entry, and a fault inside the passed entry's other form is named there too, since the later
  entry's probe repairs it as well. Its candidates are
  the nodes that have that entry's shape, realize no entry, are no input, descend from exactly
  the ports the entry's sub-computation reads (`reads`, the probe evaluated over the ports), and
  descend from a realizer of each entry the clause's entry consumes that some node realizes (one
  no node realizes is computed inside its realized consumer); a node that only moves
  values, `broadcast_to` or `reshape`, is none. The node is the latest candidate whose value,
  replaced by the entry's probe at the node's shape on every judged case at both carriers,
  brings the output into accord with the spec at the IEEE carrier: the node that changed. From
  it the node moves up to its operand, looking through the moves, while it takes one operand
  computed from the ports and no constant, an `exp`, a `sqrt`, an `inv` or a reduction, and that
  operand is a candidate. When no candidate's replacement brings the output into accord, the
  node is the first candidate that is the output, or that is read, looking through the moves, by
  a node that is no candidate or by one that combines it with no other value computed from the
  ports. When no candidate is the node, it is the first separated node of the clause's entry, a
  node that reads another port than the entry's sub-computation does among them: the first node
  of the entry's shape that realizes no entry, is no input and no move, descends from a realizer
  of each entry the entry consumes that some node realizes, is no ancestor of a realizer of an
  entry it does not consume and is apart, at either carrier, from the entry's probe on a judged
  case. When no such entry is left, each entry realized or consumed, directly or through others,
  by a realized one, the clause
  is the first entry no other entry consumes whose shape is the output's, and the node the first
  that descends from one of its realizers, has its shape and does not realize it. An entry the
  default assignment does not compute is left out. A structural verdict always names its clause:
  where none is placed, no candidate and no separated node of the unrealized entry, no top entry
  or no node of it, or no entry left, it is `unsupported`, `the graph separates at node <n>,
  which no clause covers`, `n` that entry's first separated node or the output. Beside its clause
  it names the alternatives, in the map's order: the entries the clause's entry consumes, directly
  or through others, that no node shows, as no node realizes them or every node that realizes one
  also realizes an entry it consumes, its value that entry's on every judged case, as a factor
  whose value at the assignment is one. The clause is where the separation is first explained; an
  alternative is a clause computed inside it with no value the map can check, so a fault there
  brings the same observations, and any of them may hold the fault. Code that computes each entry
  the clause consumes on a node of its own, with a value apart from what that entry consumes, has
  none.

A run record, what a target gave on every case of the suite, is judged in black mode by the same
rules with each recorded value, a point, in place of the graph's output enclosures: `unsupported`
when the target did not load, its ports are not the spec's inputs, it gives another number of
outputs than the suite has cases or it raised on a case the suite judges; `consistent` when every
point lies in the suite's enclosure; `unsupported` when it lies in the spec evaluated at the IEEE
carrier of the record's format; then `variant` over the assignments, `unsupported` when it lies
in the spec at the IEEE carrier at another assignment, and otherwise `unsupported`,
never `structural`: a point outside the suite's enclosure and outside the spec's IEEE evaluation
at the format says the values differ, and without a graph a structural difference and a numerical
one, the reference computed at a lower precision, look alike. A case with no finite value lies
outside when the suite judges it.

Before either is judged, each record is bound to the documents `latest.json` names
(`bindRecord`): its file name says the digest of its text, its spec hash is the spec document's
and its suite hash the default suite's; the engine must write that suite again (`reproduces`);
and a capture is judged beside a run of its own target, format and ports, a run alone
(`verdicts`).

A judge may name an assignment other than the default (`Judge.reading`): its suite is that
assignment's, every rule above reads that assignment where it reads the default, localization
too, no other assignment is searched, so no verdict is a `variant`, and every verdict names the
assignment under `at`. Such a verdict says what the code computes at that reading on that
reading's suite and nothing of the default one.
-/

open Lean NN.IR RunThePaper.Vectors RunThePaper.Artifact
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Interval

namespace RunThePaper.Conform

/-- what a capture is judged against -/
structure Judge where
  /-- the spec id -/
  id : String
  /-- the hash of the spec document -/
  specHash : String
  /-- the hash of the default assignment's suite -/
  vectorsHash : String
  /-- the linked inputs -/
  inputs : Inputs
  /-- the linked clause map -/
  map : ClauseMap
  /-- the variants of the document -/
  vars : List Var
  /-- the input ports of the document's signature -/
  ports : List String
  /-- the suite of the assignment judged at -/
  base : Suite
  /-- the assignment judged at, named in place of the default; none for the default -/
  reading : Option Choice := none

/-- the assignment a judge judges at: the one it names, or the default -/
def Judge.choice (j : Judge) : Except String Choice :=
  match j.reading with
  | some c => pure c
  | none => defaults j.vars

/-- the binary format of a capture -/
def floatFormat : Precision → FloatFormat
  | .binary32 => .binary32
  | _ => .binary64

/-- two enclosures meet: both have bounds, and the bounds intersect -/
def touch (a b : Encl) : Bool := (Encl.bin (intersect? Encl.R) a b).isSome

/-- an enclosure lies within reach of another: they meet, and it is no wider -/
def within : Encl → Encl → Bool
  | some x, some y => touch (some x) (some y) && decide (x.hi - x.lo ≤ y.hi - y.lo)
  | _, _ => false

/-- two tensors of enclosures, entry by entry: one shape, and `r` holds of every pair -/
def pairs (r : Encl → Encl → Bool) (a b : Dense Encl) : Bool :=
  a.shape == b.shape && a.data.size == b.data.size && (a.data.zip b.data).all fun (x, y) => r x y

/-- two tensors of enclosures meet: one shape, and every entry's enclosures meet -/
def meets : Dense Encl → Dense Encl → Bool := pairs touch

/-- a tensor of enclosures fits another: one shape, and every entry lies within reach of its own -/
def snug : Dense Encl → Dense Encl → Bool := pairs within

/-- two tensors of enclosures are apart: as many entries, and one whose enclosures are both
bounded and do not meet; an entry with no bounds is never apart, nor are tensors of other sizes -/
def apart (a b : Dense Encl) : Bool :=
  a.data.size == b.data.size &&
    (a.data.zip b.data).any fun (x, y) => Encl.lt? x y || Encl.lt? y x

/-- an enclosure that lies within reach of a reference bounds its value within twice the
reference's width of any value the reference encloses -/
theorem within_sound {a b : Encl} {x y : ℝ} (ha : Encl.Encloses a x) (hb : Encl.Encloses b y)
    (h : within a b = true) : ∃ B : Itv, b = some B ∧ |x - y| ≤ 2 * ((B.hi : ℝ) - B.lo) := by
  rcases a with _ | A
  · simp [within] at h
  rcases b with _ | B
  · simp [within] at h
  simp only [within, touch, Encl.bin, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨K, hK⟩, hw⟩ := h
  simp [intersect?, FloatLib.Numerics.Interval.decode?, Encl.R,
    Internal.rationalOutwardRounding] at hK
  obtain ⟨⟨⟨-, h1⟩, h2, -⟩, -⟩ := hK
  simp only [Encl.Encloses, containsReal_some_iff] at ha hb
  have h1' : (B.lo : ℝ) ≤ A.hi := by exact_mod_cast h1
  have h2' : (A.lo : ℝ) ≤ B.hi := by exact_mod_cast h2
  have hw' : (A.hi : ℝ) - A.lo ≤ B.hi - B.lo := by exact_mod_cast hw
  refine ⟨B, rfl, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- info: 'RunThePaper.Conform.within_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms within_sound

/-- an enclosure below another encloses a smaller value -/
theorem lt_sound {p q : Encl} {u v : ℝ} (hp : Encl.Encloses p u) (hq : Encl.Encloses q v)
    (h : Encl.lt? p q = true) : u < v := by
  rcases p with _ | P
  · simp [Encl.lt?] at h
  rcases q with _ | Q
  · simp [Encl.lt?] at h
  simp only [Encl.lt?, decide_eq_true_eq] at h
  simp only [Encl.Encloses, containsReal_some_iff] at hp hq
  have h' : (P.hi : ℝ) < Q.lo := by exact_mod_cast h
  linarith [hp.2, hq.1]

/-- info: 'RunThePaper.Conform.lt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lt_sound

/-- two tensors of enclosures that are apart enclose tensors of different values -/
theorem apart_sound {a b : Dense Encl} {x y : Dense ℝ} (ha : DR Encl.Encloses a x)
    (hb : DR Encl.Encloses b y) (h : apart a b = true) : x.data ≠ y.data := by
  intro he
  simp only [apart, Bool.and_eq_true, beq_iff_eq, Array.any_eq_true] at h
  obtain ⟨hs, i, hi, hl⟩ := h
  have hia : i < a.data.size := by simp at hi; omega
  have hib : i < b.data.size := by omega
  have pa := ha.2.2 i hia (ha.2.1 ▸ hia)
  have pb := hb.2.2 i hib (hb.2.1 ▸ hib)
  simp only [Array.getElem_zip, Bool.or_eq_true] at hl
  have e : x.data[i]'(ha.2.1 ▸ hia) = y.data[i]'(hb.2.1 ▸ hib) := by simp [he]
  rcases hl with hl | hl
  · exact absurd e (ne_of_lt (lt_sound pa pb hl))
  · exact absurd e (ne_of_gt (lt_sound pb pa hl))

/-- info: 'RunThePaper.Conform.apart_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms apart_sound

/-- an output of a suite as enclosures -/
def bounds (d : Dense (ℚ × ℚ)) : Dense Encl := ⟨d.shape, d.data.map fun (lo, hi) => some ⟨lo, hi⟩⟩

/-- a case's inputs at the IEEE carrier, every entry rounded outward into the format -/
def ieeeCase (f : FloatFormat) (c : Case) : List (String × Dense (Ieee f)) :=
  c.map fun (n, d) => (n, ⟨d.shape, d.data.map fun q => (Rat.cast q : Ieee f)⟩)

/-- a tensor of the IEEE carrier as enclosures -/
def ieeeEncl {f : FloatFormat} (d : Dense (Ieee f)) : Dense Encl := ⟨d.shape, d.data.map Ieee.enc⟩

/-- the empty tensor, read where a node has no value -/
def none' : Dense Encl := ⟨[], #[]⟩

/-- every node's value on one case, at the enclosed engine and at the IEEE carrier -/
structure Values where
  /-- at the enclosed engine -/
  encl : Array (Dense Encl)
  /-- at the IEEE carrier -/
  ieee : Array (Dense Encl)

/-- a graph's values on one case -/
def values (f : FloatFormat) (g : Graph) (c : Case) : Except String Values := do
  return { encl := ← eval (fun xs : Array Encl => xs.foldl (· + ·) 0) g (enclCase c)
           ieee := (← eval (Ieee.sum f) g (ieeeCase f c)).map ieeeEncl }

/-- two graphs are one graph at two shapes: the same nodes but for their shapes -/
def Graph.same (a b : Graph) : Bool :=
  a.inputs == b.inputs && a.output == b.output && a.nodes.size == b.nodes.size &&
    (a.nodes.zip b.nodes).all fun (m, n) =>
      m.kind == n.kind && m.parents == n.parents && m.axes == n.axes && m.keepdim == n.keepdim &&
        m.axis == n.axis && m.port == n.port && m.value == n.value && m.aten == n.aten &&
        m.source == n.source

/-- the graph of a capture for the shapes of a case's inputs -/
def graphOf (c : Capture) (r : Case) : Option Graph :=
  c.graphs.find? fun g =>
    g.shapes.length == r.length && r.all fun (n, d) => g.shapes.lookup n == some d.shape

/-- every assignment of the variants, the first variant's options outermost -/
def product (vs : List Var) : List Choice :=
  vs.foldr (fun v rest => v.options.flatMap fun o => rest.map ((v, o) :: ·)) [[]]

/-- an assignment by the names the engines read -/
def names (c : Choice) : List (String × String) := c.map fun (v, o) => (v.name, o)

/-- node `n` accords with a reference: at the enclosed engine it fits the reference, at the IEEE
carrier it meets it, so its value over the reals is within twice the reference's width of the
reference (`within_sound`) and an execution lies in what meets -/
def accords (v : Values) (n : Nat) (ref : Dense Encl) : Bool :=
  snug (v.encl.getD n none') ref && meets (v.ieee.getD n none') ref

/-- the graph's output fits the suite's enclosure at both carriers on every judged case: over the
reals and in every execution of the format, each entry within twice the suite's width of the
spec's value (`within_sound`) -/
def enclosed (s : Suite) (vals : List Values) (out : Nat) : Bool :=
  (s.cases.zip vals).all fun (r, v) => r.out.all fun d =>
    snug (v.encl.getD out none') (bounds d) && snug (v.ieee.getD out none') (bounds d)

/-- the graph's output accords with the spec at the IEEE carrier, at an assignment, on every case
its suite judges -/
def rounded (i : Inputs) (f : FloatFormat) (a : List (String × String)) (s : Suite)
    (vals : List Values) (out : Nat) : Bool :=
  (s.cases.zip vals).all fun (r, v) => r.out.isNone ||
    match i.eval (List.lookup · a) (ieeeCase f r.inputs) with
    | .ok d => accords v out (ieeeEncl d)
    | .error _ => false

/-- the graph's output is apart from the suite's enclosure, at either carrier, on a judged case, so
its value there is not the spec's (`apart_sound`) -/
def separates (s : Suite) (vals : List Values) (out : Nat) : Bool :=
  (s.cases.zip vals).any fun (r, v) => r.out.any fun d =>
    apart (v.encl.getD out none') (bounds d) || apart (v.ieee.getD out none') (bounds d)

/-- the ancestors of every node -/
def ancestors (g : Graph) : Array (List Nat) :=
  g.nodes.foldl (fun up n => up.push (n.parents.flatMap fun p => p :: up.getD p []).eraseDups) #[]

/-- a shape with its unit axes dropped -/
def flatShape (s : List Nat) : List Nat := s.filter (· != 1)

/-- the ports a value is computed from, every operation the union of its operands' -/
def Deps := List String

/-- the ports of two values -/
def Deps.join (a b : Deps) : Deps := (List.append a b).eraseDups

instance : Inhabited Deps := ⟨[]⟩
instance : Zero Deps := ⟨[]⟩
instance : One Deps := ⟨[]⟩
instance : Add Deps := ⟨Deps.join⟩
instance : Sub Deps := ⟨Deps.join⟩
instance : Mul Deps := ⟨Deps.join⟩
instance : Div Deps := ⟨Deps.join⟩
instance : Min Deps := ⟨Deps.join⟩
instance : Max Deps := ⟨Deps.join⟩
instance : Neg Deps := ⟨id⟩
instance : Pow Deps Deps := ⟨Deps.join⟩
instance : NatCast Deps := ⟨fun _ => []⟩
instance : RatCast Deps := ⟨fun _ => []⟩
instance : BEq Deps := ⟨fun _ _ => false⟩
instance : LT Deps := ⟨fun _ _ => False⟩
instance : LE Deps := ⟨fun _ _ => False⟩

instance : MathFunctions Deps where
  exp := id
  tanh := id
  cosh := id
  sqrt := id
  abs := id
  log := id
  pi := []
  cos := id
  sin := id
  sinh := id

/-- the dependency carrier as a scalar of the tensor library: a comparison never holds, so it
reads the ports of a definition that does not branch on its scalars -/
instance : Context Deps where
  defaultEpsilon := []
  decidableGT _ _ := isFalse id

/-- the ports a map entry's sub-computation reads on a case at an assignment, every port when the
probe does not evaluate -/
def reads (j : Judge) (e : MapEntry) (a : List (String × String)) (c : Case) : List String :=
  let ins : List (String × Dense Deps) := c.map fun (n, d) => (n, ⟨d.shape, d.data.map fun _ => [n]⟩)
  match e.probe (List.lookup · a) ins with
  | .ok d => d.data.foldl Deps.join []
  | .error _ => j.ports

/-- every node's value on one case, node `n` taking the value `x` in place of its own -/
def evalAt {α : Type} [Context α] (sum : Array α → α) (g : Graph) (ins : List (String × Dense α))
    (n : Nat) (x : Dense α) : Except String (Array (Dense α)) :=
  g.nodes.foldlM (init := #[]) fun vals m =>
    return vals.push (← if m.id == n then pure x else step sum ins vals m)

/-- a graph's values on one case at both carriers, node `n` taking a map entry's probe at an
assignment, at the node's shape -/
def swapped (f : FloatFormat) (g : Graph) (c : Case) (n : Nat) (e : MapEntry)
    (a : List (String × String)) : Except String Values := do
  let some x := g.nodes[n]? | throw s!"node {n} is no node of the graph"
  let pe ← e.probe (List.lookup · a) (enclCase c)
  let pi ← e.probe (List.lookup · a) (ieeeCase f c)
  return { encl := ← evalAt (fun xs : Array Encl => xs.foldl (· + ·) 0) g (enclCase c) n
             ⟨x.shape, pe.data⟩
           ieee := (← evalAt (Ieee.sum f) g (ieeeCase f c) n ⟨x.shape, pi.data⟩).map ieeeEncl }

/-- the clause, when one is placed, with its alternatives, and the node where a graph separates
from the spec at an assignment; `gs` the graph of each case of the suite, `g` the first -/
def localize (j : Judge) (f : FloatFormat) (gs : List Graph) (g : Graph) (vals : List Values)
    (a : List (String × String)) : Option (Nat × List Nat) × Nat := Id.run do
  let rows : List (Case × Values) :=
    ((j.base.cases.zip vals).filter (·.1.out.isSome)).map fun (r, v) => (r.inputs, v)
  let ps : List (MapEntry × List (Dense Encl)) := j.map.entries.filterMap fun e =>
    match rows.mapM fun (c, _) => (e.probe (List.lookup · a) (ieeeCase f c)).toOption with
    | some ds => some (e, ds.map ieeeEncl)
    | none => none
  let shaped (n : Nat) (ds : List (Dense Encl)) : Bool := (rows.zip ds).all fun ((_, v), p) =>
    flatShape (v.ieee.getD n none').shape == flatShape p.shape
  let flat (v : Values) : Values :=
    { encl := v.encl.map fun d => ⟨[], d.data⟩, ieee := v.ieee.map fun d => ⟨[], d.data⟩ }
  let realizes (n : Nat) (ds : List (Dense Encl)) : Bool := shaped n ds && (rows.zip ds).all
    fun ((_, v), p) => accords (flat v) n ⟨[], p.data⟩
  let up := ancestors g
  let idx := (List.range g.nodes.size).filter fun n =>
    n == g.output || (up.getD g.output []).contains n
  let rz := ps.map fun (e, ds) => (e, ds, idx.filter (realizes · ds))
  let port (m : Nat) : Option String :=
    g.nodes[m]?.bind fun x => if x.kind == .input then some x.port else none
  let moves (m : Nat) : Bool :=
    (g.nodes[m]?.map fun x => x.kind == .broadcastTo || x.kind == .reshape).getD false
  -- the first separated node
  let first (e : MapEntry) (ds : List (Dense Encl)) : Option Nat := idx.find? fun n =>
      shaped n ds && (port n).isNone && !moves n && !rz.any (·.2.2.contains n) &&
      rz.all (fun (u, _, rs) => if e.uses.contains u.clause
        then rs.isEmpty || rs.any (up.getD n []).contains
        else !rs.any fun r => (up.getD r []).contains n) &&
      (rows.zip ds).any fun ((_, v), p) =>
        apart ((flat v).encl.getD n none') ⟨[], p.data⟩ ||
          apart ((flat v).ieee.getD n none') ⟨[], p.data⟩
  -- consumed entries, through others
  let under : List (Nat × List Nat) := j.map.entries.foldl (init := []) fun acc e =>
    acc ++ [(e.clause, (e.uses.flatMap fun u => u :: (List.lookup u acc).getD []).eraseDups)]
  -- unrealized, and no realized entry consumes it
  let opens := rz.filter fun (e, _, rs) => rs.isEmpty &&
      !rz.any fun (u, _, us) => !us.isEmpty &&
        ((List.lookup u.clause under).getD []).contains e.clause
  -- consumed entries no node shows apart from what they consume
  let alts (k : Nat) : List Nat := rz.filterMap fun (e, _, rs) =>
    let below := (List.lookup e.clause under).getD []
    if ((List.lookup k under).getD []).contains e.clause &&
        rs.all (fun n => rz.any fun (u, _, us) => below.contains u.clause && us.contains n)
    then some e.clause else none
  let named (k n : Nat) : Option (Nat × List Nat) × Nat := (some (k, alts k), n)
  let candsOf (e : MapEntry) (ds : List (Dense Encl)) : List Nat :=
    let needs := (rows.map fun (c, _) => reads j e a c).foldl Deps.join []
    idx.filter fun n =>
      let from_ := (up.getD n []).filterMap port
      shaped n ds && (port n).isNone && from_.all needs.contains && needs.all from_.contains &&
        !rz.any (·.2.2.contains n) && !moves n &&
        e.uses.all fun u => (rz.find? (·.1.clause == u)).all fun (_, _, rs) =>
          rs.isEmpty || rs.any (up.getD n []).contains
  let parents (m : Nat) : List Nat := (g.nodes[m]?.map (·.parents)).getD []
  let computed (p : Nat) : Bool := (p :: up.getD p []).any fun q => (port q).isSome
  let combines (m : Nat) : Bool := ((parents m).eraseDups.filter computed).length ≥ 2
  -- readers, through moves
  let ahead := (List.range g.nodes.size).reverse.foldl (init := Array.replicate g.nodes.size [])
    fun (o : Array (List Nat)) n => o.set! n ((idx.filter (parents · |>.contains n)).flatMap
      fun m => if moves m && m != g.output then o.getD m [] else [m])
  -- the output accords once the node is the probe
  let swapsOf (e : MapEntry) (n : Nat) : Bool :=
    match (j.base.cases.zip (gs.zip vals)).mapM fun (r, h, v) =>
        if r.out.isNone then pure v else swapped f h r.inputs n e a with
    | .ok vs => rounded j.inputs f a j.base vs g.output
    | .error _ => false
  -- each node with moves looked through
  let root := g.nodes.foldl (init := #[]) fun (o : Array Nat) x =>
    o.push (if moves x.id then (x.parents.head?.bind (o[·]?)).getD x.id else x.id)
  -- up through steps of one computed operand and no constant
  let liftIn (cs : List Nat) (n : Nat) : Nat := (List.range g.nodes.size).foldl (init := n)
    fun m _ => match ((parents m).map fun p => root.getD p p).eraseDups with
      | [p] => if computed p && cs.contains p then p else m
      | _ => m
  let acc (c : Case) (v : Values) : Bool :=
    match j.inputs.eval (List.lookup · a) (ieeeCase f c) with
    | .ok d => accords v g.output (ieeeEncl d)
    | .error _ => false
  -- a separated case accords once node n is the probe
  let mends (e : MapEntry) (n : Nat) : Bool :=
    (j.base.cases.zip (gs.zip vals)).any fun (r, h, v) => r.out.isSome && !acc r.inputs v &&
      match swapped f h r.inputs n e a with
      | .ok w => acc r.inputs w
      | .error _ => false
  -- candidates, and none mends a case
  let skip (e : MapEntry) (ds : List (Dense Encl)) : Bool :=
    let cs := candsOf e ds
    !cs.isEmpty && !cs.any (mends e)
  let hit : Option (MapEntry × Nat) := opens.findSome? fun (e, ds, _) =>
    let cs := candsOf e ds
    (cs.reverse.find? (swapsOf e)).map fun n => (e, liftIn cs n)
  let chosen : Option (MapEntry × List (Dense Encl) × List Nat) := match hit with
    | some (h, _) => (opens.takeWhile (·.1.clause != h.clause)).find? fun (e, ds, _) => !skip e ds
    | none => opens.head?
  if let (some (h, n), none) := (hit, chosen) then return named h.clause n
  let some (e, ds, _) := chosen | do
    let top := rz.find? fun (e, ds, _) =>
      shaped g.output ds && !ps.any (·.1.uses.contains e.clause)
    let some (e, ds, rs) := top | return (none, g.output)
    let some n := idx.find? fun n => rs.any (up.getD n []).contains && shaped n ds && !realizes n ds
      | return (none, (first e ds).getD g.output)
    return named e.clause n
  let cands := candsOf e ds
  let found := match cands.reverse.find? (swapsOf e) with
    | some n => some (liftIn cands n)
    | none => cands.find? fun n => n == g.output ||
        (ahead.getD n []).any fun m => !cands.contains m || !combines m
  match found <|> first e ds with
  | some n => return named e.clause n
  | none => return (none, g.output)

/-- a run record: what a target gave on every case of the default suite, or why it gave nothing -/
structure Run where
  /-- the hash of the spec -/
  specHash : String
  /-- the hash of the suite -/
  vectorsHash : String
  /-- the target, as the record writes it -/
  target : Json
  /-- the binary format the target computed in -/
  format : Precision
  /-- the spec's port each argument of the target receives -/
  ports : List (String × String)
  /-- one output per case of the suite, none where no finite value came back -/
  outputs : List (Option (Dense ℚ))
  /-- per case, why the call raised, none where it returned -/
  raised : List (Option String)
  /-- why the target gave nothing -/
  reason : Option String

/-- read a run record -/
def Run.read (j : Json) : Except String Run := do
  let format ← j.getObjValAs? Precision "format"
  if format == .exact then throw "a run is in a binary format"
  let value (o : Json) : Except String (Option (Dense ℚ)) := match o.getObjVal? "value" with
    | .error _ => pure none
    | .ok v => do
      let data ← (← v.getObjValAs? (Array String) "data").mapM fun d =>
        (rat? d).elim (throw s!"{d} is not a rational") pure
      return some ⟨← v.getObjValAs? (List Nat) "shape", data⟩
  let raised (o : Json) : Except String (Option String) := match o.getObjValD "reason" with
    | .null => pure none
    | r => some <$> r.getStr?
  let os ← match j.getObjValD "outputs" with
    | .null => pure []
    | os => do pure (← os.getArr?).toList
  return { format, reason := ← raised j
           outputs := ← os.mapM value
           raised := ← os.mapM raised
           specHash := ← j.getObjValAs? String "specHash"
           vectorsHash := ← j.getObjValAs? String "vectorsHash"
           target := ← j.getObjVal? "target"
           ports := ← entries (← j.getObjVal? "ports") fromJson? }

/-- a recorded value lies in an enclosure: between its bounds, anywhere in one with none, which
claims nothing (`Encl.Encloses`) -/
def holds (q : ℚ) : Encl → Bool
  | some I => decide (I.lo ≤ q ∧ q ≤ I.hi)
  | none => true

/-- the target's own outputs, run as a black box, lie in the enclosure of the graph's output at
the IEEE carrier on every judged case: a finite value of its shape, every entry between its
bounds. A graph judged white gives at least what the code returns, which catches a lowering that
differs from the eager kernel; the target writes both records, so this is no check of good faith -/
def ran (j : Judge) (r : Run) (vals : List Values) (out : Nat) : Except String Unit := do
  unless r.outputs.length == j.base.cases.length do
    throw s!"the run records {r.outputs.length} outputs for the suite's {j.base.cases.length} cases"
  for ((c, v), k) in (j.base.cases.zip vals).zipIdx do
    let e := v.ieee.getD out none'
    let inside := match r.outputs[k]? with
      | some (some d) => d.shape == e.shape && d.data.size == e.data.size &&
          (d.data.zip e.data).all fun (q, x) => holds q x
      | _ => false
    if c.out.isSome && !inside then
      throw s!"the target's outputs do not lie in its captured graph's enclosure at case {k + 1}"

/-- a verdict over inputs of digest `h`: the target, the mode, the capture, an outcome with its
fields -/
def doc (j : Judge) (target : Json) (mode h : String) (capture : Json) (outcome : String)
    (fields : List (String × Json)) : Json :=
  (Json.mkObj [("schemaVersion", toJson schemaVersion), ("specHash", toJson j.specHash),
    ("vectorsHash", toJson j.vectorsHash), ("target", target), ("mode", toJson mode),
    ("outcome", toJson outcome), ("assignment", .null), ("localization", .null),
    ("tolerance", .null), ("inputsHash", toJson h), ("captureHash", capture)]).mergeObj
    (Json.mkObj (fields ++ (j.reading.map fun c =>
      ("at", Json.mkObj (c.map fun (v, o) => (v.id, toJson o)))).toList))

/-- a verdict of a capture of digest `h` beside the run of digest `rh`: an outcome with its
fields -/
def verdict (j : Judge) (c : Capture) (h rh : String) (o : String) (fs : List (String × Json)) :
    Json :=
  doc j c.target "white" h (toJson h) o (("runHash", toJson rh) :: fs)

/-- a tolerance: its source, its id and what more it names -/
def tol (source id : String) (more : List (String × Json) := []) : List (String × Json) :=
  [("tolerance", Json.mkObj ([("source", toJson source), ("id", toJson id)] ++ more))]

/-- what the enclosure of a suite names beside its id: the theorem its comparison rests on, the
output within twice the suite's width of the spec's value, and that width, the widest enclosure of
the cases the suite judges -/
def reach (s : Suite) : List (String × Json) :=
  [("theorem", toJson (toString ``within_sound)), ("width", toJson (toString (maxWidth s)))]

/-- the tolerance of a separation: apart enclosures hold different values -/
def proved : List (String × Json) := tol "proved_bound" (toString ``apart_sound)

/-- the arguments of a target, by port, are the spec's inputs -/
def bind (j : Judge) (what : String) (ports : List (String × String)) : Except String Unit := do
  for (p, _) in ports do
    unless j.ports.contains p do throw s!"the spec's signature has no input {p}"
  for p in j.ports do
    unless ports.any (·.1 == p) do throw s!"the {what} gives the spec's input {p} no argument"

/-- the variants give at most 1024 assignments -/
def bounded (j : Judge) : Except String Unit := do
  let count := (j.vars.map (·.options.length)).foldl (· * ·) 1
  if count > 1024 then throw s!"the spec's variants give {count} assignments, more than 1024"

/-- the outcomes the output `out` of every case decides, each with its fields: `consistent`, or
`variant` once per other assignment whose suite encloses it; none when no suite does; an error
when only the spec at the IEEE carrier of format `p` meets it, at the assignment judged at or,
when no suite encloses it, at another, no theorem bounding that. A judge that names its
assignment searches no other -/
def compare (j : Judge) (p : Precision) (vals : List Values) (out : Nat) :
    Except String (List (String × List (String × Json))) := do
  let d ← j.choice
  let f := floatFormat p
  let fmt := (toJson p).getStr?.toOption.getD ""
  if enclosed j.base vals out then
    return [("consistent", tol "enclosure" j.vectorsHash (reach j.base))]
  if rounded j.inputs f (names d) j.base vals out then
    throw s!"no proved bound for the IEEE execution at {fmt}"
  if j.reading.isSome then return []
  let key (a : Choice) := a.map fun (v, o) => (v.id, o)
  let others := ((product j.vars).filter (key · != key d)).filterMap fun a =>
    (suite j.inputs a).toOption.map (a, ·)
  let found := others.filterMap fun (a, s) =>
    let as := [("assignment", Json.mkObj (key a |>.map fun (v, o) => (v, toJson o)))]
    if enclosed s vals out then
      some ("variant", as ++
        tol "enclosure" (Sha256.digest (vectorsDoc j.specHash s).compress) (reach s))
    else none
  if found.isEmpty then
    if let some (a, _) := others.find? fun (a, s) => rounded j.inputs f (names a) s vals out then
      let said := (names a).mergeSort (fun x y => decide (x.1 ≤ y.1)) |>.map fun (n, o) => s!"{n}={o}"
      throw s!"no proved bound for the IEEE execution at {fmt}, where the output accords with \
        {",".intercalate said}"
  return found

/-- the verdicts of a capture of digest `h`, judged beside the run `r` of digest `rh` of its
target, or why it cannot be judged -/
def judge (j : Judge) (c : Capture) (h : String) (r : Run) (rh : String) :
    Except String (List Json) := do
  if let some r := c.rejection then throw s!"the capture rejects {r.operator} at {r.source}: {r.reason}"
  bind j "capture" c.ports
  for g in c.graphs do
    unless g.inputs.length == j.ports.length && g.inputs.all (j.ports.contains ·.1) do
      throw s!"a graph's input nodes {g.inputs.map (·.1)} are not the spec's inputs {j.ports}"
    for n in g.nodes do
      unless supported.contains n.kind do
        throw s!"node {n.id} ({Interop.PyTorch.Wire.tag n.kind}): the kind is not evaluated"
  let some g := c.graphs[0]? | throw "the capture holds no graph"
  unless c.graphs.all g.same do throw "the capture's graphs differ across the suite's shapes"
  unless g.output < g.nodes.size do throw s!"the output {g.output} is no node of the graph"
  bounded j
  let f := floatFormat c.format
  let gvs ← j.base.cases.mapM fun r => do
    let some g := graphOf c r.inputs
      | throw s!"the capture has no graph of the shapes {r.inputs.map fun (n, d) => (n, d.shape)}"
    return (g, ← values f g r.inputs)
  let vals := gvs.map (·.2)
  for (r, v) in j.base.cases.zip vals do
    if let some d := r.out then
      let s := (v.encl.getD g.output none').shape
      unless s == d.shape do throw s!"the graph's output has shape {s}, the signature's is {d.shape}"
  ran j r vals g.output
  let found ← compare j c.format vals g.output
  unless found.isEmpty do return found.map fun (o, fs) => verdict j c h rh o fs
  unless separates j.base vals g.output do
    throw s!"the graph's enclosure is too wide to judge at node {g.output}"
  let (k, n) := localize j f (gvs.map (·.1)) g vals (names (← j.choice))
  let some (k, alts) := k | throw s!"the graph separates at node {n}, which no clause covers"
  let some node := g.nodes[n]? | throw s!"node {n} is no node of the graph"
  let others := if alts.isEmpty then []
    else [("alternatives", toJson (alts.map fun a => s!"{j.id}:c{a}"))]
  return [verdict j c h rh "structural" (proved ++ [("localization", Json.mkObj
    ([("node", toJson n), ("clause", toJson s!"{j.id}:c{k}"),
      ("code", toJson s!"{node.aten} at {node.source}")] ++ others))])]

/-- the verdicts of a capture of digest `h` beside the run of digest `rh` of its target: one per
line, an unsupported one naming its reason -/
def classify (j : Judge) (c : Capture) (h : String) (r : Run) (rh : String) : List Json :=
  match judge j c h r rh with
  | .ok vs => vs
  | .error e => [verdict j c h rh "unsupported" [("reason", toJson e)]]

/-- a recorded output as the values of a graph whose node 0 is the output: the point at both
carriers, no value where none came back -/
def point (o : Option (Dense ℚ)) : Values :=
  let v := o.toArray.map fun d => bounds ⟨d.shape, d.data.map fun q => (q, q)⟩
  { encl := v, ieee := v }

/-- a black verdict of a run of digest `h`: an outcome with its fields -/
def black (j : Judge) (r : Run) (h : String) : String → List (String × Json) → Json :=
  doc j r.target "black" h .null

/-- the verdicts of a run, or why it cannot be judged -/
def judgeRun (j : Judge) (r : Run) (h : String) : Except String (List Json) := do
  if let some why := r.reason then throw s!"the run has no outputs: {why}"
  bind j "run" r.ports
  unless r.outputs.length == j.base.cases.length do
    throw s!"the run records {r.outputs.length} outputs for the suite's {j.base.cases.length} cases"
  for ((c, why), k) in (j.base.cases.zip r.raised).zipIdx do
    if let (some _, some w) := (c.out, why) then throw s!"the target raised on case {k + 1}: {w}"
  bounded j
  let found ← compare j r.format (r.outputs.map point) 0
  if found.isEmpty then
    throw s!"the run's value lies outside the suite and the spec's IEEE enclosure at \
      {(toJson r.format).getStr?.toOption.getD ""}; without a graph a numerical and a structural \
      difference look alike"
  return found.map fun (o, fs) => black j r h o fs

/-- the black verdicts of a run of digest `h`: one per line, an unsupported one naming its reason -/
def classifyRun (j : Judge) (r : Run) (h : String) : List Json :=
  match judgeRun j r h with
  | .ok vs => vs
  | .error e => [black j r h "unsupported" [("reason", toJson e)]]

/-- a capture or a run record of text `text` in a file named `name`, bound to the spec of digest
`sh` and the suite of digest `vh`: the name says the digest of the text, which it gives with the
record -/
def bindRecord (sh vh name text : String) : Except String ((Capture ⊕ Run) × String) := do
  let h := Sha256.digest (text.dropSuffix "\n").toString
  let d : Capture ⊕ Run ← if name == s!"capture.{h}.json" then
      .inl <$> (Json.parse text >>= Capture.read)
    else if name == s!"run.{h}.json" then .inr <$> (Json.parse text >>= Run.read)
    else throw s!"{name} holds the capture or run of {h}"
  let (what, s, sv) := match d with
    | .inl c => ("capture", c.specHash, c.vectorsHash)
    | .inr r => ("run", r.specHash, r.vectorsHash)
  unless s == sh do throw s!"the {what} is of the spec {s}, latest.json names {sh}"
  unless sv == vh do throw s!"the {what} is of the suite {sv}, latest.json names {vh}"
  return (d, h)

/-- the engine writes the committed suite `vh` of the spec of digest `sh` again, the default's or
that of the assignment judged at, so the cases judged are the ones it states -/
def reproduces (sh vh : String) (s : Suite) : Except String Unit := do
  let again := Sha256.digest (vectorsDoc sh s).compress
  unless again == vh do throw s!"the engine writes the suite {again}, not the committed {vh}"

/-- the verdicts of bound records: a capture beside the run of its own target, format and ports,
or a run alone -/
def verdicts (j : Judge) : (Capture ⊕ Run) × String → Option ((Capture ⊕ Run) × String) →
    Except String (List Json)
  | (.inl c, h), some (.inr r, rh) => do
    unless r.target == c.target && r.format == c.format && r.ports == c.ports do
      throw "the run is of another target, format or ports than the capture"
    return classify j c h r rh
  | (.inr r, h), none => return classifyRun j r h
  | (.inl _, _), _ => throw "a capture is judged beside a run record of its target"
  | (.inr _, _), some _ => throw "a run record is judged alone"

end RunThePaper.Conform
