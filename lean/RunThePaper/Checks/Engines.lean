import RunThePaper.Vectors.Enclosed
import RunThePaper.Spec.GRPO

/-!
# Checks of the engines

A definition with no transcendental, its inputs, and the cases the exact engine writes for it,
pinned as JSON: the suite the differential test reads out of this file. Then the margin the
enclosed engine widens a bound by, in grid steps: exactly one for a bound on the grid, more than one
and less than two off it. Then the two answers the
engines give a definition with transcendentals: the exact engine refuses the GRPO vectors, naming
the first case it cannot evaluate, and the enclosed engine writes bounds, pinned here with the
suite's widest enclosure, so a change to the Taylor degree, to the dyadic precision, to a bound or
to either engine fails the build.
-/

open Lean TorchLean Spec RunThePaper RunThePaper.Vectors

/-- the mean of a tensor's masked entries: one definition over typed tensors, with no
transcendental in it -/
def maskedMean {α : Type} [Context α] {g t : Nat} (x mask : Tensor α [g, t]) : Tensor α [] :=
  Tensor.scalar <|
    Tensor.sumSpec (Tensor.ofFn fun i : Fin g =>
      Tensor.sumSpec (Tensor.ofFn fun j : Fin t => mask[(i, j)] * x[(i, j)])) /
    Tensor.sumSpec (Tensor.ofFn fun i : Fin g =>
      Tensor.sumSpec (Tensor.ofFn fun j : Fin t => mask[(i, j)]))

/-- the masked mean on one case: the shapes are `x`'s, every port read in row-major order, and the
value the one entry of a tensor of rank zero -/
def maskedMeanCase {α : Type} [Context α] (ins : List (String × Dense α)) :
    Except String (Dense α) := do
  let some [g, t] := (List.lookup "x" ins).map (·.shape)
    | .error "the case has no input x of two dimensions"
  let x ← GRPO.entries ins "x" [g, t]
  let mask ← GRPO.entries ins "mask" [g, t]
  let mat (a : Array α) : Tensor α [g, t] :=
    Tensor.matrix fun i j => a.getD (i.val * t + j.val) default
  return ⟨[], #[Tensor.item (maskedMean (mat x) (mat mask))]⟩

/-- the inputs the masked mean's vectors use: a grid of short sequences and one case whose mask
leaves out half of the tokens -/
def maskedMeanInputs : Inputs where
  grid := {
    name := "small masks"
    sizes := [("g", [2]), ("t", [1, 2])]
    ports := [
      { name := "x", shape := ["g", "t"], values := [-1, 0, 1 / 2, 2] },
      { name := "mask", shape := ["g", "t"], values := [1] }]
    seed := 3 }
  singular := [
    ("half masked", [("x", ⟨[2, 2], #[1, 2, 3, 4]⟩), ("mask", ⟨[2, 2], #[1, 0, 0, 1]⟩)])]
  eval := fun {_} [_] _ => maskedMeanCase

/--
info: [{"inputs":{"mask":{"data":["1","1"],"shape":[2,1]},"x":{"data":["2","0"],"shape":[2,1]}},"outputs":{"out":{"hi":["1"],"lo":["1"],"shape":[]}}},{"inputs":{"mask":{"data":["1","1","1","1"],"shape":[2,2]},"x":{"data":["2","-1","2","-1"],"shape":[2,2]}},"outputs":{"out":{"hi":["1/2"],"lo":["1/2"],"shape":[]}}},{"inputs":{"mask":{"data":["1","0","0","1"],"shape":[2,2]},"x":{"data":["1","2","3","4"],"shape":[2,2]}},"outputs":{"out":{"hi":["5/2"],"lo":["5/2"],"shape":[]}}}]
-/
#guard_msgs in
#eval IO.println (match exactSuite maskedMeanInputs [] with
  | .ok s => ((toJson s).getObjValD "cases").compress
  | .error e => e)

/-- how far `coarse` moves each bound of a point, in steps of `2 ^ -prec` -/
def margin (q : ℚ) : ℚ × ℚ :=
  let I := Encl.coarse ⟨q, q⟩
  ((q - I.lo) * 2 ^ Encl.prec, (I.hi - q) * 2 ^ Encl.prec)

/-- info: (1, 1) -/
#guard_msgs in
#eval IO.println (margin 1)

/-- info: (4/3, 5/3) -/
#guard_msgs in
#eval IO.println (margin (1 / 3))

/-- the paper's reading of every GRPO variant, as the spec's options spell it -/
def paperReading : List (String × String) :=
  [("lengthNorm", "true"), ("stdNorm", "true"), ("stdSample", "false"), ("clip", "1/5"),
    ("kl", "1/25")]

/-- info: grid case 1: the definition determines no exact value -/
#guard_msgs in
#eval IO.println (match exactSuite GRPO.vectors paperReading with
  | .ok _ => "a suite"
  | .error e => e)

/-- the suite the enclosed engine writes for the GRPO vectors at the paper's reading -/
def grpoEnclosed : Except String Suite := enclosedSuite GRPO.vectors paperReading

/-- info: {"out":{"hi":["-689951785/2147483648"],"lo":["-1379903573/4294967296"],"shape":[]}} -/
#guard_msgs in
#eval IO.println (match grpoEnclosed >>= fun s => ((toJson s).getObjValD "cases").getArrVal? 1 with
  | .ok j => (j.getObjValD "outputs").compress
  | .error e => e)

/-- info: 3/4294967296 -/
#guard_msgs in
#eval IO.println (match grpoEnclosed.map maxWidth with
  | .ok w => toString w
  | .error e => e)
