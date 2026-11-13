import Lean.Data.Json
import NN.Runtime.PyTorch.Wire
import RunThePaper.Vectors.Grid

/-!
# Captured graphs

The capture document as the conformance checker reads it, and the evaluation of one graph node by
node over any scalar of the tensor library. A node's kind is read through the IR's wire spelling,
its attributes by the keys the capture writes; a key a kind does not use is absent and reads as
its default. `eval` gives every node's value in graph order, entries in row-major order, and
refuses, naming the node, a kind it does not evaluate, a parent that is not an earlier node, a
missing port and operands or attributes whose shapes do not fit. A softmax is evaluated through
its decomposition `exp (x - max) / sum`, a mean as a sum divided by its count, and every sum
through the function given, so each carrier states its own sum.
-/

open Lean NN.IR RunThePaper.Vectors

namespace RunThePaper.Conform

/-- a rational as an artifact writes it: an integer, or one over a positive denominator -/
def rat? (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [n] => n.toInt?.map (↑)
  | [n, d] => do
    let n ← n.toInt?
    let d ← d.toNat?
    if d = 0 then none else some ((n : ℚ) / d)
  | _ => none

/-- one node of a captured graph -/
structure Node where
  /-- the node's position in the graph -/
  id : Nat
  /-- the operation -/
  kind : OpTag
  /-- the nodes it reads, each earlier -/
  parents : List Nat
  /-- the shape of its value -/
  shape : List Nat
  /-- the axes a reduction sums over -/
  axes : List Nat
  /-- whether a reduction keeps its axes, each of size one -/
  keepdim : Bool
  /-- the axis of a softmax -/
  axis : Nat
  /-- the port an input node reads -/
  port : String
  /-- the entries of a constant, in row-major order -/
  value : Array ℚ
  /-- the operator of the code the node came from -/
  aten : String
  /-- the line of the code the node came from -/
  source : String

/-- one graph: the shapes of its inputs, its nodes, its input node per port and its output -/
structure Graph where
  /-- the shape of each port -/
  shapes : List (String × List Nat)
  /-- the nodes, in order -/
  nodes : Array Node
  /-- the input node of each port -/
  inputs : List (String × Nat)
  /-- the output node -/
  output : Nat

/-- why a capture has no graph -/
structure Rejection where
  /-- the operator refused -/
  operator : String
  /-- where it is in the code -/
  source : String
  /-- why -/
  reason : String

/-- a capture document: one target captured against one spec and its default suite -/
structure Capture where
  /-- the hash of the spec -/
  specHash : String
  /-- the hash of the suite -/
  vectorsHash : String
  /-- the target, as the capture records it -/
  target : Json
  /-- the binary format the target computes in -/
  format : Precision
  /-- the lowerings applied -/
  lowered : List String
  /-- the spec's port each argument of the target receives -/
  ports : List (String × String)
  /-- one graph per shape of the suite, none for a rejection -/
  graphs : Array Graph
  /-- why there is no graph -/
  rejection : Option Rejection

/-- a key of an object, or `d` when the object has no such key -/
def opt {β : Type} [FromJson β] (j : Json) (k : String) (d : β) : Except String β :=
  match j.getObjVal? k with
  | .ok v => fromJson? v
  | .error _ => .ok d

/-- the entries of an object, each value read by `f` -/
def entries {β : Type} (j : Json) (f : Json → Except String β) : Except String (List (String × β)) :=
  do (← j.getObj?).toList.mapM fun (k, v) => return (k, ← f v)

/-- read one node -/
def Node.read (j : Json) : Except String Node := do
  let id ← j.getObjValAs? Nat "id"
  let s ← j.getObjValAs? String "kind"
  let some kind := Interop.PyTorch.Wire.parseTag? s | throw s!"node {id}: {s} is no kind of the IR"
  let value ← match j.getObjVal? "value" with
    | .ok v => do
      let data ← v.getObjValAs? (Array String) "data"
      data.mapM fun d => (rat? d).elim (throw s!"node {id}: {d} is not a rational") pure
    | .error _ => pure #[]
  return { id, kind, value
           parents := ← j.getObjValAs? (List Nat) "parents"
           shape := ← j.getObjValAs? (List Nat) "shape"
           axes := ← opt j "axes" []
           keepdim := ← opt j "keepdim" false
           axis := ← opt j "axis" 0
           port := ← opt j "port" ""
           aten := ← j.getObjValAs? String "aten"
           source := ← j.getObjValAs? String "source" }

/-- read one graph -/
def Graph.read (j : Json) : Except String Graph := do
  return { shapes := ← entries (← j.getObjVal? "shapes") fromJson?
           nodes := ← (← j.getObjValAs? (Array Json) "nodes").mapM Node.read
           inputs := ← entries (← j.getObjVal? "inputs") fromJson?
           output := ← j.getObjValAs? Nat "output" }

/-- read a capture document -/
def Capture.read (j : Json) : Except String Capture := do
  let format ← j.getObjValAs? Precision "format"
  if format == .exact then throw "a capture is in a binary format"
  let rejection ← match j.getObjValD "rejection" with
    | .null => pure none
    | r => pure (some { operator := ← r.getObjValAs? String "operator"
                        source := ← r.getObjValAs? String "source"
                        reason := ← r.getObjValAs? String "reason" })
  let graphs ← match j.getObjValD "graphs" with
    | .null => pure #[]
    | g => do (← g.getArr?).mapM Graph.read
  return { format, rejection, graphs
           specHash := ← j.getObjValAs? String "specHash"
           vectorsHash := ← j.getObjValAs? String "vectorsHash"
           target := ← j.getObjVal? "target"
           lowered := ← j.getObjValAs? (List String) "lowered"
           ports := ← entries (← j.getObjVal? "ports") fromJson? }

/-- the kinds `eval` evaluates -/
def supported : List OpTag :=
  [.input, .const, .detach, .add, .sub, .mulElem, .inv, .abs, .sqrt, .exp, .log, .maxElem,
    .minElem, .softmax, .reduceSum, .reduceMean, .sum, .broadcastTo, .reshape]

/-- the number of entries of a shape -/
def size (s : List Nat) : Nat := s.foldl (· * ·) 1

/-- the row-major coordinates of a flat index -/
def coords (s : List Nat) (k : Nat) : List Nat :=
  (s.foldr (fun d (k, cs) => (k / d, k % d :: cs)) (k, [])).2

/-- the flat index of row-major coordinates -/
def flat (s c : List Nat) : Nat := (s.zip c).foldl (fun k (d, i) => k * d + i) 0

/-- whether shape `a` broadcasts to `b`, its axes aligned to the right -/
def fits (a b : List Nat) : Bool :=
  a.length ≤ b.length && (a.reverse.zip b.reverse).all fun (x, y) => x == 1 || x == y

/-- the entry of `a` that broadcasting to `b` puts at flat index `k` -/
def spread (a b : List Nat) (k : Nat) : Nat :=
  flat a (((coords b k).drop (b.length - a.length)).zipWith (fun i d => if d == 1 then 0 else i) a)

/-- the shape a reduction over `axes` keeps, each reduced axis of size one -/
def kept (s axes : List Nat) : List Nat := s.zipIdx.map fun (d, i) => if i ∈ axes then 1 else d

/-- the flat index, in the kept shape, of the group an entry of `s` falls in -/
def group (s axes : List Nat) (k : Nat) : Nat :=
  flat (kept s axes) ((coords s k).zipIdx.map fun (c, i) => if i ∈ axes then 0 else c)

/-- the entries of `xs` in `n` groups, each in the order of its entries -/
def groups {α : Type} (n : Nat) (key : Nat → Nat) (xs : Array α) : Array (Array α) :=
  xs.zipIdx.foldl (fun b (x, j) => b.modify (key j) (·.push x)) (Array.replicate n #[])

/-- the axes a reduction node sums over, of an operand of shape `s` -/
def Node.over (n : Node) (s : List Nat) : List Nat :=
  if n.kind == .sum then List.range s.length else n.axes

/-- what `step` refuses of a node, from the shape and the number of entries of each operand and
of the input the node reads, the reason naming the node -/
def check (n : Node) (ps : List (List Nat × Nat)) (input : Option (List Nat × Nat)) :
    Except String Unit := do
  let fail {β : Type} (m : String) : Except String β :=
    throw s!"node {n.id} ({Interop.PyTorch.Wire.tag n.kind}): {m}"
  let same (d : List Nat × Nat) : Except String Unit := do
    unless d.1 == n.shape && d.2 == size n.shape do
      fail s!"an operand of shape {d.1} is not of the node's shape {n.shape}"
  let one : Except String (List Nat × Nat) := do
    let [a] := ps | fail s!"{ps.length} operands, not one"
    return a
  let two : Except String Unit := do
    let [a, b] := ps | fail s!"{ps.length} operands, not two"
    same a
    same b
  let reduced : Except String Unit := do
    let (s, k) ← one
    unless k == size s do fail "an operand's entries do not fill its shape"
    let axes := n.over s
    unless axes.all (· < s.length) do fail s!"an axis of {axes} is not one of {s}"
    let out := if n.keepdim then kept s axes
      else (s.zipIdx.filter fun (_, i) => i ∉ axes).map (·.1)
    unless out == n.shape do fail s!"the reduction gives shape {out}, not {n.shape}"
  match n.kind with
  | .input =>
    let some d := input | fail s!"the case has no input {n.port}"
    unless ps.isEmpty do fail "an input reads no node"
    same d
  | .const =>
    unless ps.isEmpty && n.value.size == size n.shape do fail "a constant's entries fill its shape"
  | .detach | .inv | .abs | .sqrt | .exp | .log => same (← one)
  | .add | .sub | .mulElem | .maxElem | .minElem => two
  | .reshape =>
    let (s, k) ← one
    unless k == size n.shape do fail s!"shape {s} is not reshaped to {n.shape}"
  | .broadcastTo =>
    let (s, k) ← one
    unless fits s n.shape && k == size s do fail s!"shape {s} does not broadcast to {n.shape}"
  | .reduceSum | .sum | .reduceMean => reduced
  | .softmax =>
    same (← one)
    unless n.axis < n.shape.length do fail s!"the axis {n.axis} is not one of {n.shape}"
  | _ => fail "the kind is not evaluated"

variable {α : Type} [Context α]

/-- the empty tensor -/
def empty : Dense α := ⟨[], #[]⟩

/-- the value of a node `check` admits, from its operands and the input it reads -/
def compute (sum : Array α → α) (n : Node) (ps : List (Dense α)) (input : Option (Dense α)) :
    Dense α :=
  let a := ps.headD empty
  let b := ps.getD 1 empty
  let unary (op : α → α) : Dense α := ⟨n.shape, a.data.map op⟩
  let binary (op : α → α → α) : Dense α := ⟨n.shape, a.data.zipWith op b.data⟩
  let axes := n.over a.shape
  let gs := groups (size n.shape) (group a.shape axes) a.data
  match n.kind with
  | .input => input.getD empty
  | .const => ⟨n.shape, n.value.map (fun q : ℚ => (q : α))⟩
  | .detach => unary id
  | .add => binary (· + ·)
  | .sub => binary (· - ·)
  | .mulElem => binary (· * ·)
  | .maxElem => binary max
  | .minElem => binary min
  | .inv => unary (1 / ·)
  | .abs => unary MathFunctions.abs
  | .sqrt => unary MathFunctions.sqrt
  | .exp => unary MathFunctions.exp
  | .log => unary MathFunctions.log
  | .reshape => ⟨n.shape, a.data⟩
  | .broadcastTo => ⟨n.shape, (Array.range (size n.shape)).map fun k =>
      a.data.getD (spread a.shape n.shape k) default⟩
  | .reduceSum | .sum => ⟨n.shape, gs.map sum⟩
  | .reduceMean =>
    let count := size (axes.map fun i => a.shape.getD i 0)
    ⟨n.shape, gs.map fun g => sum g / (count : α)⟩
  | .softmax =>
    let key := group n.shape [n.axis]
    let ms := (groups (size (kept n.shape [n.axis])) key a.data).map fun g =>
      g.foldl max (g.getD 0 default)
    let es := a.data.zipIdx.map fun (x, j) => MathFunctions.exp (x - ms.getD (key j) default)
    let ss := (groups ms.size key es).map sum
    ⟨n.shape, es.zipIdx.map fun (e, j) => e / ss.getD (key j) default⟩
  | _ => empty

/-- the shape and the number of entries of a tensor -/
def dims (d : Dense α) : List Nat × Nat := (d.shape, d.data.size)

/-- the value of one node, given the values of the nodes before it -/
def step (sum : Array α → α) (ins : List (String × Dense α)) (vals : Array (Dense α)) (n : Node) :
    Except String (Dense α) := do
  let fail {β : Type} (m : String) : Except String β :=
    throw s!"node {n.id} ({Interop.PyTorch.Wire.tag n.kind}): {m}"
  unless n.id == vals.size do fail "a node's id is its position"
  unless supported.contains n.kind do fail "the kind is not evaluated"
  let ps ← n.parents.mapM fun p => (vals[p]?).elim (fail s!"node {p} is not before it") pure
  let input := List.lookup n.port ins
  check n (ps.map dims) (input.map dims)
  return compute sum n ps input

/-- every node's value in graph order, on one case's inputs; `sum` sums an array of the carrier -/
def eval (sum : Array α → α) (g : Graph) (ins : List (String × Dense α)) :
    Except String (Array (Dense α)) :=
  g.nodes.foldlM (fun vals n => return vals.push (← step sum ins vals n)) #[]

end RunThePaper.Conform
