import RunThePaper.Conform.Graph
import RunThePaper.Conform.Ieee
import RunThePaper.Vectors.Bind

/-!
# Classification

A capture judged against a spec: its graphs evaluated on every case of the default assignment's
suite at the enclosed engine and at the IEEE carrier of the capture's format, then the outcome.
A judged case is one whose suite case has an output; on a judged case a graph value with no
bounds, or bounds disjoint from the spec's, separates. The outcomes are decided in this order:

- `unsupported`, naming the reason: the capture's rejection, a port the spec's signature does not
  have or lacks, a kind the evaluator does not evaluate, graphs that differ across shapes, more
  than 1024 assignments, a case with no graph or a graph that does not evaluate;
- `consistent`: the graph at the enclosed engine meets the suite, the tolerance its enclosures;
- `numerical`: the graph at the IEEE carrier meets the spec at the same carrier, the tolerance the
  bound `Ieee.ops_encloses` proves;
- `variant`: every other assignment of the document's variants, in its order, compared the same
  way against its own suite, one verdict per assignment that meets;
- `structural`: localized at the default assignment. An entry of the clause map is realized by a
  node whose shape, unit axes dropped, is the entry's and whose IEEE enclosure meets the entry's
  on every judged case; the clause is the first entry no node realizes. The node is the first that
  has that entry's shape, realizes no entry, descends from an input, is the output or one of its
  ancestors, and descends from a realizer of each entry the clause's entry consumes; the output
  when none does. An entry the default assignment does not compute is left out.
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
  /-- the default assignment's suite -/
  base : Suite

/-- the binary format of a capture -/
def floatFormat : Precision → FloatFormat
  | .binary32 => .binary32
  | _ => .binary64

/-- two enclosures meet: both have bounds, and the bounds intersect -/
def touch (a b : Encl) : Bool := (Encl.bin (intersect? Encl.R) a b).isSome

/-- two tensors of enclosures meet: one shape, and every entry's enclosures meet -/
def meets (a b : Dense Encl) : Bool :=
  a.shape == b.shape && a.data.size == b.data.size && (a.data.zip b.data).all fun (x, y) => touch x y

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

/-- the graph's output meets the suite's enclosure on every judged case -/
def enclosed (s : Suite) (vals : List Values) (out : Nat) : Bool :=
  (s.cases.zip vals).all fun (r, v) => r.out.all fun d => meets (v.encl.getD out none') (bounds d)

/-- the graph's output at the IEEE carrier meets the spec's at the same carrier, at an assignment,
on every case its suite judges -/
def rounded (i : Inputs) (f : FloatFormat) (a : List (String × String)) (s : Suite)
    (vals : List Values) (out : Nat) : Bool :=
  (s.cases.zip vals).all fun (r, v) => r.out.isNone ||
    match i.eval (List.lookup · a) (ieeeCase f r.inputs) with
    | .ok d => meets (v.ieee.getD out none') (ieeeEncl d)
    | .error _ => false

/-- the ancestors of every node -/
def ancestors (g : Graph) : Array (List Nat) :=
  g.nodes.foldl (fun up n => up.push (n.parents.flatMap fun p => p :: up.getD p []).eraseDups) #[]

/-- a shape with its unit axes dropped -/
def flatShape (s : List Nat) : List Nat := s.filter (· != 1)

/-- the clause and the node where a graph separates from the spec at an assignment -/
def localize (j : Judge) (f : FloatFormat) (g : Graph) (vals : List Values)
    (a : List (String × String)) : Except String (Nat × Nat) := do
  let rows : List (Case × Values) :=
    ((j.base.cases.zip vals).filter (·.1.out.isSome)).map fun (r, v) => (r.inputs, v)
  let ps : List (MapEntry × List (Dense Encl)) := j.map.entries.filterMap fun e =>
    match rows.mapM fun (c, _) => (e.probe (List.lookup · a) (ieeeCase f c)).toOption with
    | some ds => some (e, ds.map ieeeEncl)
    | none => none
  let shaped (n : Nat) (ds : List (Dense Encl)) : Bool := (rows.zip ds).all fun ((_, v), p) =>
    flatShape (v.ieee.getD n none').shape == flatShape p.shape
  let realizes (n : Nat) (ds : List (Dense Encl)) : Bool := shaped n ds && (rows.zip ds).all
    fun ((_, v), p) => meets ⟨[], (v.ieee.getD n none').data⟩ ⟨[], p.data⟩
  let idx := List.range g.nodes.size
  let rz := ps.map fun (e, ds) => (e, ds, idx.filter (realizes · ds))
  let some (last, _, _) := rz.getLast? | throw "the clause map localizes nothing"
  let some (e, ds, _) := rz.find? (·.2.2.isEmpty) | return (last.clause, g.output)
  let up := ancestors g
  let inputs := idx.filter fun m => g.nodes[m]?.any (·.kind == .input)
  let ok (n : Nat) : Bool :=
    shaped n ds && !rz.any (·.2.2.contains n) && (up.getD n []).any inputs.contains &&
      (n == g.output || (up.getD g.output []).contains n) &&
      e.uses.all fun u => (rz.find? (·.1.clause == u)).all fun (_, _, rs) =>
        rs.any (up.getD n []).contains
  return (e.clause, (idx.find? ok).getD g.output)

/-- a verdict of a capture of digest `h`: an outcome with its fields -/
def verdict (j : Judge) (c : Capture) (h outcome : String) (fields : List (String × Json)) : Json :=
  (Json.mkObj [("schemaVersion", toJson schemaVersion), ("specHash", toJson j.specHash),
    ("vectorsHash", toJson j.vectorsHash), ("target", c.target), ("mode", toJson "white"),
    ("outcome", toJson outcome), ("assignment", .null), ("localization", .null),
    ("tolerance", .null), ("inputsHash", toJson h), ("captureHash", toJson h)]).mergeObj
    (Json.mkObj fields)

/-- a tolerance: its source and its id -/
def tol (source id : String) : List (String × Json) :=
  [("tolerance", Json.mkObj [("source", toJson source), ("id", toJson id)])]

/-- the tolerance of a comparison at the IEEE carrier -/
def proved : List (String × Json) := tol "proved_bound" (toString ``Ieee.ops_encloses)

/-- the verdicts of a capture, or why it cannot be judged -/
def judge (j : Judge) (c : Capture) (h : String) : Except String (List Json) := do
  if let some r := c.rejection then throw s!"the capture rejects {r.operator} at {r.source}: {r.reason}"
  for (p, _) in c.ports do
    unless j.ports.contains p do throw s!"the spec's signature has no input {p}"
  for p in j.ports do
    unless c.ports.any (·.1 == p) do throw s!"the capture gives the spec's input {p} no argument"
  for g in c.graphs do
    unless g.inputs.length == j.ports.length && g.inputs.all (j.ports.contains ·.1) do
      throw s!"a graph's input nodes {g.inputs.map (·.1)} are not the spec's inputs {j.ports}"
    for n in g.nodes do
      unless supported.contains n.kind do
        throw s!"node {n.id} ({Interop.PyTorch.Wire.tag n.kind}): the kind is not evaluated"
  let some g := c.graphs[0]? | throw "the capture holds no graph"
  unless c.graphs.all g.same do throw "the capture's graphs differ across the suite's shapes"
  unless g.output < g.nodes.size do throw s!"the output {g.output} is no node of the graph"
  let count := (j.vars.map (·.options.length)).foldl (· * ·) 1
  if count > 1024 then throw s!"the spec's variants give {count} assignments, more than 1024"
  let f := floatFormat c.format
  let vals ← j.base.cases.mapM fun r => do
    let some g := graphOf c r.inputs
      | throw s!"the capture has no graph of the shapes {r.inputs.map fun (n, d) => (n, d.shape)}"
    values f g r.inputs
  let d ← defaults j.vars
  if enclosed j.base vals g.output then
    return [verdict j c h "consistent" (tol "enclosure" j.vectorsHash)]
  if rounded j.inputs f (names d) j.base vals g.output then
    return [verdict j c h "numerical" proved]
  let key (a : Choice) := a.map fun (v, o) => (v.id, o)
  let found := ((product j.vars).filter (key · != key d)).filterMap fun a =>
    match suite j.inputs a with
    | .error _ => none
    | .ok s =>
      let as := [("assignment", Json.mkObj (key a |>.map fun (v, o) => (v, toJson o)))]
      if enclosed s vals g.output then
        some (verdict j c h "variant"
          (as ++ tol "enclosure" (Sha256.digest (vectorsDoc j.specHash s).compress)))
      else if rounded j.inputs f (names a) s vals g.output then
        some (verdict j c h "variant" (as ++ proved))
      else none
  unless found.isEmpty do return found
  let (k, n) ← localize j f g vals (names d)
  let some node := g.nodes[n]? | throw s!"node {n} is no node of the graph"
  return [verdict j c h "structural" (proved ++ [("localization", Json.mkObj [
    ("node", toJson n), ("clause", toJson s!"{j.id}:c{k}"),
    ("code", toJson s!"{node.aten} at {node.source}")])])]

/-- the verdicts of a capture of digest `h`: one per line, an unsupported one naming its reason -/
def classify (j : Judge) (c : Capture) (h : String) : List Json :=
  match judge j c h with
  | .ok vs => vs
  | .error r => [verdict j c h "unsupported" [("reason", toJson r)]]

end RunThePaper.Conform
