import NN.Tensor
import NN.Spec.Core.Context.Real
import NN.Spec.Core.TensorReductionShape.Reductions
import RunThePaper.Vectors.Grid

/-!
# Shared helpers of the loss families

What the loss families read a case with and build their values from: the reading of a variant an
assignment names, the entries of one port of a case, an array read as a vector or a row-major
matrix, the mean and the standard deviation of a vector, and a value per entry or per entry of
each row as a suite writes it. No clause names one of these: a clause's realization is a
definition of its own spec's module, so a family that realizes a mean wraps `mean` in a
definition of its own.
-/

open TorchLean Spec

namespace RunThePaper.Common

variable {α : Type} [Context α]

/-- the reading of a variant an assignment names, as the spec's options spell it, refusing an
option the variant does not offer -/
def choice {β : Type} (opt : String → Option String) (name : String)
    (options : List (String × β)) : Except String β :=
  match opt name with
  | none => .error s!"the assignment names no option of {name}"
  | some o =>
    match List.lookup o options with
    | some b => .ok b
    | none => .error s!"{o} is no option of {name}"

/-- the entries of one port of a case, refused unless the case has the port and its shape and its
number of entries are the ones asked for -/
def entries (ins : List (String × Vectors.Dense α)) (name : String) (shape : List Nat) :
    Except String (Array α) :=
  match List.lookup name ins with
  | none => .error s!"the case has no input {name}"
  | some d =>
    if d.shape ≠ shape then .error s!"the input {name} has shape {d.shape}, not {shape}"
    else if d.data.size ≠ shape.foldl (· * ·) 1 then
      .error s!"the input {name} has {d.data.size} entries, not {shape.foldl (· * ·) 1}"
    else .ok d.data

/-- entries read as a vector -/
def vec {n : Nat} (a : Array α) : Tensor α [n] :=
  Tensor.ofFn fun i : Fin n => a.getD i.val default

/-- entries read as a matrix, in row-major order -/
def mat {m n : Nat} (a : Array α) : Tensor α [m, n] :=
  Tensor.matrix fun i j => a.getD (i.val * n + j.val) default

/-- the mean of a vector: its sum over its length -/
def mean {n : Nat} (x : Tensor α [n]) : α := Tensor.sumSpec x / (n : α)

/-- the standard deviation of a vector, dividing by `n`, or by `n - 1` when `sample` -/
def std (sample : Bool) {n : Nat} (x : Tensor α [n]) : α :=
  let m := mean x
  MathFunctions.sqrt (Tensor.sumSpec (Tensor.ofFn fun i : Fin n => (x[i] - m) * (x[i] - m)) /
    ((if sample then n - 1 else n : Nat) : α))

/-- a value per entry -/
def perEntry {n : Nat} (x : Fin n → α) : Vectors.Dense α := ⟨[n], Array.ofFn x⟩

/-- a value per entry of each row, in row-major order -/
def perRow {m n : Nat} (x : Fin m → Fin n → α) : Vectors.Dense α :=
  ⟨[m, n], (Array.ofFn fun i => Array.ofFn (x i)).flatten⟩

end RunThePaper.Common
