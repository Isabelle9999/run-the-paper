import Lean.Data.Json
import NN.Spec.Core.Context

/-!
# Grids and singular inputs

What a spec declares next to its definition for its vectors: the grid of inputs to try, the
singular inputs the paper leaves open, and the definition applied to one case at an assignment of
its variants. A grid names the sizes of each symbolic dimension, every port's symbolic shape and
the rationals its entries are drawn from, and the seed; the draw is a linear congruential sequence
indexing those rationals, so a seed gives the same cases on every machine. A `Suite` is what
`rtp_vectors` prints: the assignment, the format, the engine, the cases and the generator, the
fields of the contract's `Vectors` beside the ones the command adds.
-/

open Lean

namespace RunThePaper.Vectors

/-- a tensor as a suite writes it -/
structure Dense (α : Type) where
  /-- the shape -/
  shape : List Nat
  /-- the entries, in row-major order -/
  data : Array α

/-- one case: one tensor per input port of the signature, by the port's name -/
abbrev Case := List (String × Dense ℚ)

/-- a tensor of rationals as a suite writes it, every number a string -/
def Dense.json (d : Dense ℚ) : Json :=
  Json.mkObj [("shape", toJson d.shape), ("data", toJson (d.data.map toString))]

/-- an enclosure of a value as a suite writes it, its bounds in row-major order -/
def Dense.bounds (d : Dense (ℚ × ℚ)) : Json :=
  Json.mkObj [("shape", toJson d.shape), ("lo", toJson (d.data.map (toString ·.1))),
    ("hi", toJson (d.data.map (toString ·.2)))]

/-- the inputs of a case as a suite writes them, one entry per port -/
def Case.json (c : Case) : Json :=
  Json.mkObj (c.map fun (n, d) => (n, d.json))

/-- an input port of a grid -/
structure Port where
  /-- the port's name in the signature -/
  name : String
  /-- the symbolic shape, one dimension name per axis -/
  shape : List String
  /-- the rationals the entries are drawn from -/
  values : List ℚ

/-- the grid of inputs a definition's vectors try -/
structure Grid where
  /-- the grid's name -/
  name : String
  /-- the sizes to try, per symbolic dimension -/
  sizes : List (String × List Nat)
  /-- the input ports -/
  ports : List Port
  /-- the seed of the draw -/
  seed : Nat

/-- one step of the draw: a linear congruential sequence of 32 bits -/
def step (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

/-- `n` entries drawn from `vs`, each the high half of the draw's state indexed into it, with the
state after; the low bits of a sequence of this modulus repeat too soon to index with. A port with
no rationals to draw from gets no entries -/
def draw (vs : List ℚ) (n s : Nat) : Array ℚ × Nat :=
  match vs with
  | [] => (#[], s)
  | v :: _ =>
    (List.range n).foldl (fun (out, s) _ =>
      let s := step s
      (out.push (vs.getD (s / 65536 % vs.length) v), s)) (#[], s)

/-- every assignment of a size to each symbolic dimension, the first dimension's sizes outermost -/
def sizings (sizes : List (String × List Nat)) : List (List (String × Nat)) :=
  sizes.foldr (fun (d, ns) rest => ns.flatMap fun n => rest.map ((d, n) :: ·)) [[]]

/-- a port's shape at an assignment of sizes; a dimension the grid does not size is dropped, so
the shape no longer matches the signature's and the suite is refused -/
def Port.sized (p : Port) (sizes : List (String × Nat)) : List Nat :=
  p.shape.filterMap (List.lookup · sizes)

/-- one case per assignment of sizes, in the order `sizings` gives, every port's entries drawn in
the order the grid lists the ports, from the state the port before it left -/
def cases (g : Grid) : List Case :=
  ((sizings g.sizes).foldl (fun (out, s) sizes =>
    let (c, s) := g.ports.foldl (fun (c, s) p =>
      let shape := p.sized sizes
      let (data, s) := draw p.values (shape.foldl (· * ·) 1) s
      (c ++ [(p.name, ⟨shape, data⟩)], s)) ([], s)
    (out ++ [c], s)) ([], g.seed)).1

/-- the inputs a definition's vectors use -/
structure Inputs where
  /-- the grid of inputs to try -/
  grid : Grid
  /-- the singular inputs, each with its name -/
  singular : List (String × Case)
  /-- the definition at an assignment of its variants, applied to one case: an option a variant
  does not offer, a missing port and a shape that does not match are errors -/
  eval : {α : Type} → [Context α] → (String → Option String) → List (String × Dense α) →
    Except String (Dense α)

/-- the arithmetic a suite's numbers are in -/
inductive Precision where
  | exact | binary32 | binary64
  deriving Repr, DecidableEq, ToJson, FromJson, Inhabited

/-- the engine that evaluated a suite -/
inductive Engine where
  | lean_exact | lean_interval
  deriving Repr, DecidableEq, ToJson, FromJson, Inhabited

/-- one case of a suite -/
structure Row where
  /-- the inputs -/
  inputs : Case
  /-- the enclosure of the value, left out when the value is undetermined -/
  out : Option (Dense (ℚ × ℚ))

/-- a suite as `rtp_vectors` prints it: every field of the contract's `Vectors` but the schema
version and the spec hash, which the command adds -/
structure Suite where
  /-- one option per variant, by variant id -/
  assignment : List (String × String)
  /-- the arithmetic the numbers are in -/
  format : Precision
  /-- the engine that evaluated the cases -/
  engine : Engine
  /-- the cases, the drawn ones and then the singular ones -/
  cases : List Row
  /-- the grid's name -/
  grid : String
  /-- the names of the singular cases -/
  singular : List String
  /-- the seed of the draw -/
  seed : Nat

instance : ToJson Suite where
  toJson s := Json.mkObj
    [("assignment", Json.mkObj (s.assignment.map fun (v, o) => (v, toJson o))),
     ("format", toJson s.format),
     ("cases", Json.arr (s.cases.map fun r => Json.mkObj
       [("inputs", Case.json r.inputs),
        ("outputs", Json.mkObj (r.out.toList.map fun d => ("out", d.bounds)))]).toArray),
     ("generator", Json.mkObj [("grid", toJson s.grid), ("singular", toJson s.singular),
       ("seed", toJson s.seed)]),
     ("engine", toJson s.engine)]

end RunThePaper.Vectors
