import RunThePaper.Vectors.Grid

/-!
# The exact engine

Evaluation in the rational context. A value is a rational the arithmetic determines, or nothing
where it determines none: a transcendental and a division by zero leave nothing, so a definition
that uses one has no exact suite rather than a widened one. `Encloses` is the relational
specification the carrier answers to, with one theorem per operation beside it: a determined value
claims that the real value is that rational, an undetermined one claims nothing, and every
operation the suites use respects the claim.

The carrier has the shape of the rational backend the tensor library scopes
(`NN/Spec/Core/Context/Rational.lean`), with the one difference that matters: where that backend
reads a transcendental as `0`, this one has no value at all, so a definition it cannot evaluate is
refused instead of answered with a number nothing supports.
-/

namespace RunThePaper.Vectors

/-- a value the rational arithmetic determines, or nothing where it determines none -/
abbrev Exact := Option ℚ

namespace Exact

/-- an operation of two values, undetermined as soon as an operand is -/
def bin (f : ℚ → ℚ → ℚ) : Exact → Exact → Exact
  | some x, some y => some (f x y)
  | _, _ => none

/-- a comparison, answering only on two determined values -/
def cmp (f : ℚ → ℚ → Bool) : Exact → Exact → Bool
  | some x, some y => f x y
  | _, _ => false

/-- division, undetermined by a zero divisor: the carrier's `x / 0` is no value of the method -/
def div : Exact → Exact → Exact
  | some x, some y => if y = 0 then none else some (x / y)
  | _, _ => none

instance : Zero Exact := ⟨some 0⟩
instance : One Exact := ⟨some 1⟩
instance : Add Exact := ⟨bin (· + ·)⟩
instance : Sub Exact := ⟨bin (· - ·)⟩
instance : Mul Exact := ⟨bin (· * ·)⟩
instance : Div Exact := ⟨div⟩
instance : Neg Exact := ⟨Option.map (- ·)⟩
instance : Min Exact := ⟨bin min⟩
instance : Max Exact := ⟨bin max⟩
instance : NatCast Exact := ⟨fun n => some n⟩
instance : RatCast Exact := ⟨some⟩

/-- no power of this carrier is determined: a rational exponent of a rational is a root as often
as it is a product -/
instance : Pow Exact Exact := ⟨fun _ _ => none⟩

instance : BEq Exact := ⟨cmp (· == ·)⟩
instance : LT Exact := ⟨fun a b => cmp (fun x y => x < y) a b = true⟩
instance : LE Exact := ⟨fun a b => cmp (fun x y => x ≤ y) a b = true⟩

instance (a b : Exact) : Decidable (a < b) :=
  inferInstanceAs (Decidable (cmp (fun x y => x < y) a b = true))

instance (a b : Exact) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (cmp (fun x y => x ≤ y) a b = true))

/-- only the absolute value is exact on the rationals; every other function of the interface is
undetermined, as is `π` -/
instance : MathFunctions Exact where
  exp _ := none
  tanh _ := none
  cosh _ := none
  sqrt _ := none
  abs := Option.map (|·|)
  log _ := none
  pi := none
  cos _ := none
  sin _ := none
  sinh _ := none

/-- the exact carrier as a scalar of the tensor library: the arithmetic exact, the comparisons
answering only on determined values. A definition that branches on a comparison takes the false
branch where either side is undetermined, so its value there is the carrier's and not the
method's; only the operations with a theorem below are claimed to respect `Encloses`. -/
instance : Context Exact where
  defaultEpsilon := some (1 / 1000000)
  decidableGT a b := inferInstanceAs (Decidable (b < a))

/-- what a value of the carrier claims about a real value: an undetermined value claims nothing, a
determined one that the real value is that rational -/
def Encloses : Exact → ℝ → Prop
  | none, _ => True
  | some q, x => x = (q : ℝ)

/-- an operation of two values respects the claim when it agrees on the rationals with the real
operation it stands for -/
theorem bin_encloses {f : ℚ → ℚ → ℚ} {g : ℝ → ℝ → ℝ}
    (h : ∀ p q : ℚ, g (p : ℝ) (q : ℝ) = ((f p q : ℚ) : ℝ))
    {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (bin f a b) (g x y) := by
  rcases a with _ | p
  · trivial
  rcases b with _ | q
  · trivial
  have hx : x = (p : ℝ) := ha
  have hy : y = (q : ℝ) := hb
  show g x y = ((f p q : ℚ) : ℝ)
  rw [hx, hy]
  exact h p q

/-- info: 'RunThePaper.Vectors.Exact.bin_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bin_encloses

/-- an operation of one value respects the claim when it agrees on the rationals with the real
operation it stands for -/
theorem map_encloses {f : ℚ → ℚ} {g : ℝ → ℝ} (h : ∀ p : ℚ, g (p : ℝ) = ((f p : ℚ) : ℝ))
    {a : Exact} {x : ℝ} (ha : Encloses a x) : Encloses (a.map f) (g x) := by
  rcases a with _ | p
  · trivial
  have hx : x = (p : ℝ) := ha
  show g x = ((f p : ℚ) : ℝ)
  rw [hx]
  exact h p

/-- info: 'RunThePaper.Vectors.Exact.map_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms map_encloses

theorem zero_encloses : Encloses (0 : Exact) 0 := Rat.cast_zero.symm

/-- info: 'RunThePaper.Vectors.Exact.zero_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_encloses

theorem one_encloses : Encloses (1 : Exact) 1 := Rat.cast_one.symm

/-- info: 'RunThePaper.Vectors.Exact.one_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_encloses

theorem add_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a + b) (x + y) :=
  bin_encloses (fun _ _ => by push_cast; ring) ha hb

/-- info: 'RunThePaper.Vectors.Exact.add_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_encloses

theorem sub_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a - b) (x - y) :=
  bin_encloses (fun _ _ => by push_cast; ring) ha hb

/-- info: 'RunThePaper.Vectors.Exact.sub_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_encloses

theorem mul_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a * b) (x * y) :=
  bin_encloses (fun _ _ => by push_cast; ring) ha hb

/-- info: 'RunThePaper.Vectors.Exact.mul_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_encloses

theorem min_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (min a b) (min x y) :=
  bin_encloses (fun p q => (Rat.cast_min p q).symm) ha hb

/-- info: 'RunThePaper.Vectors.Exact.min_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms min_encloses

theorem max_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (max a b) (max x y) :=
  bin_encloses (fun p q => (Rat.cast_max p q).symm) ha hb

/-- info: 'RunThePaper.Vectors.Exact.max_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms max_encloses

theorem abs_encloses {a : Exact} {x : ℝ} (ha : Encloses a x) :
    Encloses (MathFunctions.abs a) |x| :=
  map_encloses (fun p => (Rat.cast_abs p).symm) ha

/-- info: 'RunThePaper.Vectors.Exact.abs_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_encloses

/-- a zero divisor leaves nothing: the carrier's own `x / 0` is a value of no method -/
theorem div_encloses {a b : Exact} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a / b) (x / y) := by
  rcases a with _ | p
  · trivial
  rcases b with _ | q
  · trivial
  have hx : x = (p : ℝ) := ha
  have hy : y = (q : ℝ) := hb
  show Encloses (if q = 0 then none else some (p / q)) (x / y)
  split
  · trivial
  · show x / y = ((p / q : ℚ) : ℝ)
    rw [hx, hy]
    push_cast
    ring

/-- info: 'RunThePaper.Vectors.Exact.div_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_encloses

theorem natCast_encloses (n : ℕ) : Encloses (n : Exact) (n : ℝ) := (Rat.cast_natCast n).symm

/-- info: 'RunThePaper.Vectors.Exact.natCast_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms natCast_encloses

theorem ratCast_encloses (q : ℚ) : Encloses ((q : ℚ) : Exact) (q : ℝ) := rfl

/-- info: 'RunThePaper.Vectors.Exact.ratCast_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ratCast_encloses

end Exact

/-- the cases of an input declaration, each with the name a report gives it: the drawn ones in the
order the grid gives them and then the singular ones -/
def labels (i : Inputs) : List (String × Case) :=
  (cases i.grid).zipIdx.map (fun (c, k) => (s!"grid case {k + 1}", c)) ++ i.singular

/-- a case's inputs at the exact carrier -/
def exactCase (c : Case) : List (String × Dense Exact) :=
  c.map fun (n, d) => (n, ⟨d.shape, d.data.map some⟩)

/-- the suite the exact engine writes: every value a point enclosure, the whole suite refused,
naming the case, as soon as one case has no exact value -/
def exactSuite (i : Inputs) (assignment : List (String × String)) : Except String Suite := do
  let rows ← (labels i).mapM fun (name, c) => do
    let d ← (i.eval (List.lookup · assignment) (exactCase c)).mapError (s!"{name}: " ++ ·)
    let some data := d.data.mapM id
      | throw s!"{name}: the definition determines no exact value"
    return ({ inputs := c, out := some ⟨d.shape, data.map fun q => (q, q)⟩ } : Row)
  return {
    assignment := assignment
    format := .exact
    engine := .lean_exact
    cases := rows
    grid := i.grid.name
    singular := i.singular.map (·.1)
    seed := i.grid.seed }

end RunThePaper.Vectors
