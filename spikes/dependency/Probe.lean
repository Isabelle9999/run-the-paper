import NN.Tensor
import FloatLib.Numerics.Enclosure.Elementary.Runtime

/-!
Spike: one function over typed tensors of shape `[g, t]`, evaluated exactly over the rationals and
under rational enclosures of `exp`. Run from `lean/`: `lake env lean ../spikes/dependency/Probe.lean`
prints nothing when every guard below holds.
-/

open TorchLean FloatLib.Numerics

/-- the mean of each sequence, centred on the mean over the group -/
def centred {α : Type} [Storage α] [Add α] [Sub α] [Zero α] [Div α] [NatCast α] {g t : Nat}
    (x : Tensor α [g, t]) : Tensor α [g] :=
  let means : Tensor α [g] := Tensor.dim fun i => Tensor.scalar (Tensor.mean (Tensor.unstack x i))
  Tensor.map (fun m => m - Tensor.mean means) means

/-- `exp` of each entry, enclosed by rationals at Taylor degree twelve -/
def expEnclosed {s : Spec.Shape} (x : Tensor ℚ s) : Tensor RationalInterval s :=
  Tensor.map (fun q => Enclosure.exp q 12) x

/-- an interval rounded outward to six decimals, as integers over `10^6` -/
def micro (i : RationalInterval) : Int × Int :=
  ((i.lo * 1000000).floor, (i.hi * 1000000).ceil)

def x : Tensor ℚ [2, 3] := [[1, 2, 3], [4, 5, 7]]

/-- info: [(-5 : Rat)/3, (5 : Rat)/3] -/
#guard_msgs in #eval centred x

/-- info: [(188875, 188876), (5294490, 5294491)] -/
#guard_msgs in #eval Tensor.map micro (expEnclosed (centred x))

/-- info: 'centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms centred

/-- info: 'expEnclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms expEnclosed
