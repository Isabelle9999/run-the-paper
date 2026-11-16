import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.PowerProof
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Numerics.Reduction.Error
import RunThePaper.Conform.Graph
import RunThePaper.Vectors.Enclosed

/-!
# The IEEE carrier

Evaluation that encloses what an execution in a binary format can produce. A value is a pair of
rational bounds, each a finite number of the format, or nothing. Every operation is the enclosed
engine's operation on the bounds, then its lower bound rounded down and its upper bound rounded up
into the format; a bound that rounds to an infinity or to no number leaves nothing. `exp`, `log`
and `sqrt` are the enclosed engine's, at its degree and its precision.

`Contains f a x` is the relational specification: `a` is an enclosure and `x` lies between its
bounds. One theorem per operation: when the operands contain `x` and `y`, the result contains the
real result and `Model.roundAt f` of it, the format's nearest-even rounding. So a correctly rounded
execution of the operation on any values the operands contain lands inside the result. A sum of an
array is enclosed for every order of its additions: its bounds are the bounds of the real sum,
widened by the error any binary tree of nearest-even additions over the same leaves can make,
then rounded outward.

Then the graph. `Sim` names what a relation between two carriers respects, operation by
operation, and `eval_sim` carries it through `eval`: where the one carrier evaluates a graph, the
other evaluates it too, node for node related. Three instances give `eval_contains`, the bound a
verdict names: the carrier encloses the graph over the reals, and every execution in the format
(`Near`: every operation rounded to the nearest number, `exp` and `log` correctly rounded, which
is an assumption about the target's math library, and every sum in any order); and the enclosed
engine, the classifier's other carrier, encloses the graph over the reals (`eval_encloses`).
-/

open FloatLib.Numerics FloatLib.Numerics.Interval FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq TorchLean RunThePaper.Vectors

namespace RunThePaper.Conform

/-- an enclosure whose bounds are finite numbers of the format `f`, or nothing -/
def Ieee (_ : FloatFormat) := Option Itv

namespace Ieee

variable {f : FloatFormat}

/-- a rational rounded down into the format, if the result is a finite number -/
def down (f : FloatFormat) (q : ℚ) : Option ℚ := Model.toRat? (Model.roundRatQDown f q)

/-- a rational rounded up into the format, if the result is a finite number -/
def up (f : FloatFormat) (q : ℚ) : Option ℚ := Model.toRat? (Model.roundRatQUp f q)

/-- an enclosure rounded outward into the format -/
def out (f : FloatFormat) (I : Itv) : Option Itv :=
  match down f I.lo, up f I.hi with
  | some lo, some hi => some ⟨lo, hi⟩
  | _, _ => none

/-- an enclosure of the enclosed engine rounded outward into the format -/
def lift (f : FloatFormat) (e : Encl) : Ieee f := e.bind (out f)

/-- the enclosure a value of the carrier is -/
def enc (a : Ieee f) : Encl := a

instance : Inhabited (Ieee f) := ⟨none⟩
instance : Zero (Ieee f) := ⟨lift f 0⟩
instance : One (Ieee f) := ⟨lift f 1⟩
instance : Add (Ieee f) := ⟨fun a b => lift f (enc a + enc b)⟩
instance : Sub (Ieee f) := ⟨fun a b => lift f (enc a - enc b)⟩
instance : Mul (Ieee f) := ⟨fun a b => lift f (enc a * enc b)⟩
instance : Div (Ieee f) := ⟨fun a b => lift f (enc a / enc b)⟩
instance : Min (Ieee f) := ⟨fun a b => lift f (min (enc a) (enc b))⟩
instance : Max (Ieee f) := ⟨fun a b => lift f (max (enc a) (enc b))⟩
instance : Neg (Ieee f) := ⟨fun a => lift f (-enc a)⟩
instance : NatCast (Ieee f) := ⟨fun n => lift f (n : Encl)⟩
instance : RatCast (Ieee f) := ⟨fun q => lift f (q : Encl)⟩

/-- no power is enclosed, as in the enclosed engine -/
instance : Pow (Ieee f) (Ieee f) := ⟨fun _ _ => none⟩

instance : BEq (Ieee f) := ⟨fun a b => Encl.beq? (enc a) (enc b)⟩
instance : LT (Ieee f) := ⟨fun a b => Encl.lt? (enc a) (enc b) = true⟩
instance : LE (Ieee f) := ⟨fun a b => Encl.le? (enc a) (enc b) = true⟩

instance (a b : Ieee f) : Decidable (a < b) :=
  inferInstanceAs (Decidable (Encl.lt? (enc a) (enc b) = true))
instance (a b : Ieee f) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (Encl.le? (enc a) (enc b) = true))

/-- the enclosed engine's `exp`, `log`, `sqrt` and absolute value, rounded outward; no other
function of the interface is enclosed -/
instance : MathFunctions (Ieee f) where
  exp a := lift f (MathFunctions.exp (enc a))
  tanh _ := none
  cosh _ := none
  sqrt a := lift f (MathFunctions.sqrt (enc a))
  abs a := lift f (MathFunctions.abs (enc a))
  log a := lift f (MathFunctions.log (enc a))
  pi := none
  cos _ := none
  sin _ := none
  sinh _ := none

/-- the IEEE carrier as a scalar of the tensor library; a comparison answers only on separated
enclosures, as the enclosed engine's -/
instance : Context (Ieee f) where
  defaultEpsilon := lift f (some (point (1 / 1000000)))
  decidableGT a b := inferInstanceAs (Decidable (b < a))

/-- the unit roundoff `2 ^ -(fracWidth + 1)` of nearest rounding into the format -/
def unit (f : FloatFormat) : ℚ := 1 / 2 ^ (f.fracWidth + 1)

/-- one entry added to the running bounds of a sum: lower, upper, and the bound on magnitudes -/
def acc : Option (ℚ × ℚ × ℚ) → Ieee f → Option (ℚ × ℚ × ℚ)
  | some (l, h, m), some I => some (l + I.lo, h + I.hi, m + max |I.lo| |I.hi|)
  | _, _ => none

/-- the sum of an array for every order of its additions: the bounds of the real sum widened by
`((1 + u) ^ (n - 1) - 1)` times the bound on the magnitudes, then rounded outward -/
def sum (f : FloatFormat) (xs : Array (Ieee f)) : Ieee f :=
  match xs.foldl acc (some (0, 0, 0)) with
  | some (l, h, m) =>
    let w := ((1 + unit f) ^ (xs.size - 1) - 1) * m
    out f ⟨l - w, h + w⟩
  | none => none

/-- what a value of the carrier claims: it is an enclosure, and `x` lies between its bounds -/
def Contains (f : FloatFormat) (a : Ieee f) (x : ℝ) : Prop :=
  ∃ I : Itv, a = some I ∧ (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

/-- a result's claim: it contains the real result and the format's nearest-even rounding of it -/
def Rounds (f : FloatFormat) (a : Ieee f) (x : ℝ) : Prop :=
  Contains f a x ∧ Contains f a (Model.roundAt f x)

/-- a rational rounded down is a number of the format's grid at most the rational -/
theorem down_le (hf : f.isIEEE = true) {q l : ℚ} (h : down f q = some l) :
    (l : ℝ) ≤ q ∧ genericFormat binaryRadix (Model.fexpOf f) l := by
  have hr := Model.Algebraic.toReal_of_toRat?_eq_some h
  have hfin := Model.Algebraic.isFinite_of_toRat?_eq_some h
  have hle := Model.toEReal_roundRatQDown_le f q hf
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hfin, EReal.coe_le_coe_iff, hr] at hle
  exact ⟨hle, hr ▸ Model.toReal_genericFormat_of_isFinite _ hfin⟩

/-- info: 'RunThePaper.Conform.Ieee.down_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms down_le

/-- a rational rounded up is a number of the format's grid at least the rational -/
theorem le_up (hf : f.isIEEE = true) {q h : ℚ} (hq : up f q = some h) :
    (q : ℝ) ≤ h ∧ genericFormat binaryRadix (Model.fexpOf f) h := by
  have hr := Model.Algebraic.toReal_of_toRat?_eq_some hq
  have hfin := Model.Algebraic.isFinite_of_toRat?_eq_some hq
  have hle := Model.le_toEReal_roundRatQUp f q hf
  rw [Model.toEReal_eq_coe_toReal_of_isFinite _ hfin, EReal.coe_le_coe_iff, hr] at hle
  exact ⟨hle, hr ▸ Model.toReal_genericFormat_of_isFinite _ hfin⟩

/-- info: 'RunThePaper.Conform.Ieee.le_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_up

/-- rounding outward keeps a real value between the bounds, and its nearest-even rounding too:
the bounds are numbers of the format, which the rounding keeps and does not cross -/
theorem out_rounds (hf : f.isIEEE = true) {I J : Itv} {x : ℝ} (hlo : (I.lo : ℝ) ≤ x)
    (hhi : x ≤ I.hi) (h : out f I = some J) : Rounds f (some J) x := by
  unfold out at h
  split at h
  · rename_i lo hi hl hh
    cases h
    obtain ⟨hl, gl⟩ := down_le hf hl
    obtain ⟨hh, gh⟩ := le_up hf hh
    have h1 : (lo : ℝ) ≤ x := hl.trans hlo
    have h2 : x ≤ hi := hhi.trans hh
    refine ⟨⟨_, rfl, h1, h2⟩, ⟨_, rfl, ?_, ?_⟩⟩
    · simpa [Model.roundAt, round_preserves_generic _ _ gl] using Model.roundAt_mono f h1
    · simpa [Model.roundAt, round_preserves_generic _ _ gh] using Model.roundAt_mono f h2
  · cases h

/-- info: 'RunThePaper.Conform.Ieee.out_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms out_rounds

/-- what the carrier claims is what the enclosed engine claims of the same bounds -/
theorem encloses {a : Ieee f} {x : ℝ} (h : Contains f a x) : Encl.Encloses (enc a) x := by
  obtain ⟨I, rfl, h1, h2⟩ := h
  exact (containsReal_some_iff I x).2 ⟨h1, h2⟩

/-- info: 'RunThePaper.Conform.Ieee.encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encloses

/-- an enclosure of the enclosed engine, rounded outward, rounds what it encloses -/
theorem lift_rounds (hf : f.isIEEE = true) {e : Encl} {x : ℝ} (he : Encl.Encloses e x)
    (h : (lift f e).isSome) : Rounds f (lift f e) x := by
  rcases e with _ | I
  · cases h
  cases hJ : out f I with
  | none => simp [lift, hJ] at h
  | some J =>
    have hx := (containsReal_some_iff I x).1 he
    simpa [lift, hJ] using out_rounds hf hx.1 hx.2 hJ

/-- info: 'RunThePaper.Conform.Ieee.lift_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lift_rounds

theorem zero_rounds (hf : f.isIEEE = true) (h : (0 : Ieee f).isSome) : Rounds f 0 0 :=
  lift_rounds hf Encl.zero_encloses h

/-- info: 'RunThePaper.Conform.Ieee.zero_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_rounds

theorem one_rounds (hf : f.isIEEE = true) (h : (1 : Ieee f).isSome) : Rounds f 1 1 :=
  lift_rounds hf Encl.one_encloses h

/-- info: 'RunThePaper.Conform.Ieee.one_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_rounds

theorem natCast_rounds (hf : f.isIEEE = true) (n : ℕ) (h : (n : Ieee f).isSome) :
    Rounds f n n :=
  lift_rounds hf (Encl.natCast_encloses n) h

/-- info: 'RunThePaper.Conform.Ieee.natCast_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms natCast_rounds

theorem ratCast_rounds (hf : f.isIEEE = true) (q : ℚ) (h : ((q : ℚ) : Ieee f).isSome) :
    Rounds f q q :=
  lift_rounds hf (Encl.ratCast_encloses q) h

/-- info: 'RunThePaper.Conform.Ieee.ratCast_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ratCast_rounds

theorem add_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (a + b).isSome) : Rounds f (a + b) (x + y) :=
  lift_rounds hf (Encl.add_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.add_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_rounds

theorem sub_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (a - b).isSome) : Rounds f (a - b) (x - y) :=
  lift_rounds hf (Encl.sub_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.sub_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_rounds

theorem mul_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (a * b).isSome) : Rounds f (a * b) (x * y) :=
  lift_rounds hf (Encl.mul_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.mul_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_rounds

theorem div_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (a / b).isSome) : Rounds f (a / b) (x / y) :=
  lift_rounds hf (Encl.div_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.div_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_rounds

theorem min_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (min a b).isSome) : Rounds f (min a b) (min x y) :=
  lift_rounds hf (Encl.min_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.min_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms min_rounds

theorem max_rounds (hf : f.isIEEE = true) {a b : Ieee f} {x y : ℝ} (ha : Contains f a x)
    (hb : Contains f b y) (h : (max a b).isSome) : Rounds f (max a b) (max x y) :=
  lift_rounds hf (Encl.max_encloses (encloses ha) (encloses hb)) h

/-- info: 'RunThePaper.Conform.Ieee.max_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms max_rounds

theorem neg_rounds (hf : f.isIEEE = true) {a : Ieee f} {x : ℝ} (ha : Contains f a x)
    (h : (-a).isSome) : Rounds f (-a) (-x) :=
  lift_rounds hf (Encl.neg_encloses (encloses ha)) h

/-- info: 'RunThePaper.Conform.Ieee.neg_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_rounds

theorem abs_rounds (hf : f.isIEEE = true) {a : Ieee f} {x : ℝ} (ha : Contains f a x)
    (h : (MathFunctions.abs a).isSome) : Rounds f (MathFunctions.abs a) |x| :=
  lift_rounds hf (Encl.abs_encloses (encloses ha)) h

/-- info: 'RunThePaper.Conform.Ieee.abs_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_rounds

theorem exp_rounds (hf : f.isIEEE = true) {a : Ieee f} {x : ℝ} (ha : Contains f a x)
    (h : (MathFunctions.exp a).isSome) : Rounds f (MathFunctions.exp a) (Real.exp x) :=
  lift_rounds hf (Encl.exp_encloses (encloses ha)) h

/-- info: 'RunThePaper.Conform.Ieee.exp_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exp_rounds

theorem log_rounds (hf : f.isIEEE = true) {a : Ieee f} {x : ℝ} (ha : Contains f a x)
    (h : (MathFunctions.log a).isSome) : Rounds f (MathFunctions.log a) (Real.log x) :=
  lift_rounds hf (Encl.log_encloses (encloses ha)) h

/-- info: 'RunThePaper.Conform.Ieee.log_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log_rounds

theorem sqrt_rounds (hf : f.isIEEE = true) {a : Ieee f} {x : ℝ} (ha : Contains f a x)
    (h : (MathFunctions.sqrt a).isSome) : Rounds f (MathFunctions.sqrt a) (Real.sqrt x) :=
  lift_rounds hf (Encl.sqrt_encloses (encloses ha)) h

/-- info: 'RunThePaper.Conform.Ieee.sqrt_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt_rounds

/-- the unit roundoff as the standard model states it -/
theorem unit_eq (f : FloatFormat) : ((unit f : ℚ) : ℝ) = Model.unitRoundoffAt f := by
  rw [Model.unitRoundoffAt_eq, unit]
  push_cast
  rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, one_div]

/-- info: 'RunThePaper.Conform.Ieee.unit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unit_eq

/-- a sum that is nothing once stays nothing -/
theorem foldl_acc_none (l : List (Ieee f)) : l.foldl acc none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- info: 'RunThePaper.Conform.Ieee.foldl_acc_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldl_acc_none

/-- the running bounds of a sum bound the sum of contained values and of their magnitudes -/
theorem foldl_acc {l : List (Ieee f)} {ys : List ℝ} (h : List.Forall₂ (Contains f) l ys)
    {l₀ h₀ m₀ L H M : ℚ} (hs : l.foldl acc (some (l₀, h₀, m₀)) = some (L, H, M)) :
    (L : ℝ) ≤ l₀ + ys.sum ∧ (h₀ : ℝ) + ys.sum ≤ H ∧ (m₀ : ℝ) + (ys.map (|·|)).sum ≤ M := by
  induction h generalizing l₀ h₀ m₀ with
  | nil =>
    cases hs
    simp
  | @cons _ y _ _ hc _ ih =>
    obtain ⟨I, rfl, h1, h2⟩ := hc
    obtain ⟨a, b, c⟩ := ih hs
    have hm : |y| ≤ ((max |I.lo| |I.hi| : ℚ) : ℝ) := by
      push_cast
      exact abs_le_max_abs_abs h1 h2
    simp only [List.sum_cons, List.map_cons, Rat.cast_add] at a b c ⊢
    refine ⟨by linarith, by linarith, by linarith⟩

/-- info: 'RunThePaper.Conform.Ieee.foldl_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldl_acc

/-- the nearest-even addition of two reals -/
noncomputable def addN (f : FloatFormat) (a b : ℝ) : ℝ := Model.roundAt f (a + b)

/-- a tree of nearest-even additions over numbers of the grid is a number of the grid -/
theorem eval_generic (t : ReductionTree ℝ)
    (h : ∀ y ∈ t.leaves, genericFormat binaryRadix (Model.fexpOf f) y) :
    genericFormat binaryRadix (Model.fexpOf f) (t.eval (addN f) id) := by
  cases t with
  | leaf y => exact h y (by simp [ReductionTree.leaves])
  | node a b => exact generic_format_round nearestEven _

/-- info: 'RunThePaper.Conform.Ieee.eval_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_generic

/-- every addition of a tree over numbers of the grid errs by at most the unit roundoff times its
operands' magnitudes -/
theorem allNodes (t : ReductionTree ℝ)
    (h : ∀ y ∈ t.leaves, genericFormat binaryRadix (Model.fexpOf f) y) :
    t.AllNodes (addN f) id (fun x y =>
      |id (addN f x y) - (id x + id y)| ≤ Model.unitRoundoffAt f * (|id x| + |id y|)) := by
  induction t with
  | leaf _ => trivial
  | node a b ha hb =>
    have hl : ∀ y ∈ a.leaves, _ := fun y hy => h y (List.mem_append_left _ hy)
    have hr : ∀ y ∈ b.leaves, _ := fun y hy => h y (List.mem_append_right _ hy)
    refine ⟨ha hl, hb hr, ?_⟩
    obtain ⟨δ, hδ, hb⟩ := Model.roundAt_add_eq_mul_one_add f (eval_generic a hl) (eval_generic b hr)
    simp only [id, addN, hδ]
    rw [show ∀ s : ℝ, s * (1 + δ) - s = δ * s from fun s => by ring, abs_mul]
    exact mul_le_mul hb (abs_add_le _ _) (abs_nonneg _)
      (by rw [Model.unitRoundoffAt_eq]; positivity)

/-- info: 'RunThePaper.Conform.Ieee.allNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allNodes

/-- the sum of an array contains the real sum of values its entries contain, and every value a
binary tree of nearest-even additions produces over those values, in any order -/
theorem sum_contains (hf : f.isIEEE = true) {xs : Array (Ieee f)} {ys : List ℝ}
    (h : List.Forall₂ (Contains f) xs.toList ys) (hs : (sum f xs).isSome) :
    Contains f (sum f xs) ys.sum ∧
      ∀ t : ReductionTree ℝ, t.leaves.Perm ys →
        (∀ y ∈ ys, genericFormat binaryRadix (Model.fexpOf f) y) →
          Contains f (sum f xs) (t.eval (addN f) id) := by
  cases hacc : xs.toList.foldl acc (some (0, 0, 0)) with
  | none => simp [sum, ← Array.foldl_toList, hacc] at hs
  | some r =>
    obtain ⟨L, H, M⟩ := r
    have he : sum f xs = out f ⟨L - ((1 + unit f) ^ (xs.size - 1) - 1) * M,
        H + ((1 + unit f) ^ (xs.size - 1) - 1) * M⟩ := by
      simp only [sum, ← Array.foldl_toList, hacc]
      rfl
    rw [he] at hs ⊢
    obtain ⟨hL, hH, hM⟩ := foldl_acc h hacc
    simp only [Rat.cast_zero, zero_add] at hL hH hM
    cases hJ : out f ⟨L - ((1 + unit f) ^ (xs.size - 1) - 1) * M,
        H + ((1 + unit f) ^ (xs.size - 1) - 1) * M⟩ with
    | none => rw [hJ] at hs; cases hs
    | some J =>
      have hu : (0 : ℝ) ≤ unit f := by unfold unit; positivity
      have hg : (0 : ℝ) ≤ (1 + unit f) ^ (xs.size - 1) - 1 :=
        sub_nonneg.2 (one_le_pow₀ (by linarith))
      have hA : (0 : ℝ) ≤ (ys.map (|·|)).sum :=
        List.sum_nonneg fun _ hy => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
          exact abs_nonneg _
      have hw : (0 : ℝ) ≤ ((1 + unit f) ^ (xs.size - 1) - 1) * M :=
        mul_nonneg hg (hA.trans hM)
      have within (z : ℝ) (hz : |z - ys.sum| ≤ ((1 + unit f) ^ (xs.size - 1) - 1) * M) :
          Contains f (some J) z := by
        refine (out_rounds hf ?_ ?_ hJ).1 <;> push_cast <;>
          linarith [(abs_le.1 hz).1, (abs_le.1 hz).2]
      refine ⟨within _ (by simpa using hw), fun t ht hgen => within _ ?_⟩
      have hl : ∀ y ∈ t.leaves, genericFormat binaryRadix (Model.fexpOf f) y :=
        fun y hy => hgen y (ht.subset hy)
      have hb := t.abs_eval_sub_exact_le_geometric (addN f) id id _
        (by rw [Model.unitRoundoffAt_eq]; positivity) (allNodes t hl)
      have hsum : t.eval (· + ·) (id ∘ id) = ys.sum := by
        rw [ReductionTree.eval_add_eq_sum]
        simpa using ht.sum_eq
      have habs : t.sumAbs (id ∘ id) = (ys.map (|·|)).sum := by
        rw [ReductionTree.sumAbs, ReductionTree.eval_add_eq_sum]
        exact (ht.map _).sum_eq
      have hn : t.nodeCount = xs.size - 1 := by
        have := t.length_leaves
        rw [ht.length_eq, ← h.length_eq, Array.length_toList] at this
        omega
      rw [hsum, habs, hn, ← unit_eq] at hb
      calc |t.eval (addN f) id - ys.sum|
          ≤ ((1 + (unit f : ℝ)) ^ (xs.size - 1) - 1) * (ys.map (|·|)).sum := hb
        _ ≤ ((1 + unit f) ^ (xs.size - 1) - 1) * M := mul_le_mul_of_nonneg_left hM hg
        _ = _ := by ring

/-- info: 'RunThePaper.Conform.Ieee.sum_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_contains

end Ieee

section


variable {α β : Type}

/-- two arrays of two carriers: one size, and every entry related to the entry in its place -/
def AR (R : α → β → Prop) (xs : Array α) (ys : Array β) : Prop :=
  xs.size = ys.size ∧ ∀ i (h1 : i < xs.size) (h2 : i < ys.size), R xs[i] ys[i]

/-- two tensors of two carriers: one shape, and every entry related -/
def DR (R : α → β → Prop) (a : Dense α) (b : Dense β) : Prop :=
  a.shape = b.shape ∧ AR R a.data b.data

variable [Context α] [Context β] in
/-- what a relation between two carriers must respect for `eval` to respect it -/
structure Sim (R : α → β → Prop) (sa : Array α → α) (sb : Array β → β) : Prop where
  add : ∀ {a b x y}, R a x → R b y → R (a + b) (x + y)
  sub : ∀ {a b x y}, R a x → R b y → R (a - b) (x - y)
  mul : ∀ {a b x y}, R a x → R b y → R (a * b) (x * y)
  div : ∀ {a b x y}, R a x → R b y → R (a / b) (x / y)
  max : ∀ {a b x y}, R a x → R b y → R (max a b) (max x y)
  min : ∀ {a b x y}, R a x → R b y → R (min a b) (min x y)
  abs : ∀ {a x}, R a x → R (MathFunctions.abs a) (MathFunctions.abs x)
  sqrt : ∀ {a x}, R a x → R (MathFunctions.sqrt a) (MathFunctions.sqrt x)
  exp : ∀ {a x}, R a x → R (MathFunctions.exp a) (MathFunctions.exp x)
  log : ∀ {a x}, R a x → R (MathFunctions.log a) (MathFunctions.log x)
  one : R 1 1
  nat : ∀ n : ℕ, R n n
  rat : ∀ q : ℚ, R q q
  dflt : R default default
  sum : ∀ {xs ys}, AR R xs ys → R (sa xs) (sb ys)

variable {R : α → β → Prop}

theorem AR.map {γ δ : Type} {S : γ → δ → Prop} {f : γ → α} {g : δ → β}
    (hf : ∀ {a x}, S a x → R (f a) (g x)) {xs : Array γ} {ys : Array δ} (h : AR S xs ys) :
    AR R (xs.map f) (ys.map g) :=
  ⟨by simp [h.1], fun i h1 h2 => by simpa using hf (h.2 i (by simpa using h1) (by simpa using h2))⟩



/-- info: 'RunThePaper.Conform.AR.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.map

theorem AR.zipWith {f : α → α → α} {g : β → β → β}
    (hf : ∀ {a b x y}, R a x → R b y → R (f a b) (g x y)) {xs xs' : Array α} {ys ys' : Array β}
    (h : AR R xs ys) (h' : AR R xs' ys') : AR R (xs.zipWith f xs') (ys.zipWith g ys') :=
  ⟨by simp [h.1, h'.1], fun i h1 h2 => by
    simp only [Array.size_zipWith] at h1 h2
    simpa using hf (h.2 i (by omega) (by omega)) (h'.2 i (by omega) (by omega))⟩



/-- info: 'RunThePaper.Conform.AR.zipWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.zipWith

theorem AR.getD [Inhabited α] [Inhabited β] (hd : R default default) {xs : Array α}
    {ys : Array β} (h : AR R xs ys) (k : Nat) :
    R (xs.getD k default) (ys.getD k default) := by
  unfold Array.getD
  by_cases hk : k < xs.size
  · simpa [hk, h.1 ▸ hk] using h.2 k hk (h.1 ▸ hk)
  · simpa [hk, h.1 ▸ hk] using hd



/-- info: 'RunThePaper.Conform.AR.getD' depends on axioms: [propext] -/
#guard_msgs in #print axioms AR.getD

theorem AR.ofFn {n : Nat} {f : Nat → α} {g : Nat → β} (h : ∀ k, R (f k) (g k)) :
    AR R ((Array.range n).map f) ((Array.range n).map g) :=
  ⟨by simp, fun i _ _ => by simpa using h i⟩



/-- info: 'RunThePaper.Conform.AR.ofFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AR.ofFn

theorem AR.zipIdx {f : α × Nat → α} {g : β × Nat → β}
    (hf : ∀ {a x} k, R a x → R (f (a, k)) (g (x, k)))
    {xs : Array α} {ys : Array β} (h : AR R xs ys) : AR R (xs.zipIdx.map f) (ys.zipIdx.map g) :=
  ⟨by simp [h.1], fun i h1 h2 => by
    simp only [Array.size_map, Array.size_zipIdx] at h1 h2
    simpa using hf i (h.2 i h1 h2)⟩



/-- info: 'RunThePaper.Conform.AR.zipIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.zipIdx

theorem AR.same {f : ℚ → α} {g : ℚ → β} (hf : ∀ q, R (f q) (g q)) (v : Array ℚ) :
    AR R (v.map f) (v.map g) :=
  ⟨by simp, fun i h1 _ => by simpa using hf (v[i]'(by simpa using h1))⟩



/-- info: 'RunThePaper.Conform.AR.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.same

theorem AR.push {xs : Array α} {ys : Array β} (h : AR R xs ys) {x : α} {y : β} (hxy : R x y) :
    AR R (xs.push x) (ys.push y) :=
  ⟨by simp [h.1], fun i h1 h2 => by
    simp only [Array.size_push] at h1 h2
    simp only [Array.getElem_push]
    have := h.1
    split <;> split
    · exact h.2 i ‹_› ‹_›
    · omega
    · omega
    · exact hxy⟩



/-- info: 'RunThePaper.Conform.AR.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AR.push

theorem AR.modify {S : Array α → Array β → Prop} {A : Array (Array α)} {B : Array (Array β)}
    (h : AR S A B) (k : Nat) {f : Array α → Array α} {g : Array β → Array β}
    (hf : ∀ a b, S a b → S (f a) (g b)) : AR S (A.modify k f) (B.modify k g) :=
  ⟨by simp [h.1], fun i h1 h2 => by
    simp only [Array.size_modify] at h1 h2
    simp only [Array.getElem_modify]
    split
    · exact hf _ _ (h.2 i h1 h2)
    · exact h.2 i h1 h2⟩



/-- info: 'RunThePaper.Conform.AR.modify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.modify

theorem forall₂_zipIdx {l : List α} {m : List β} (h : List.Forall₂ R l m) (s : Nat) :
    List.Forall₂ (fun p q => R p.1 q.1 ∧ p.2 = q.2) (l.zipIdx s) (m.zipIdx s) := by
  induction h generalizing s with
  | nil => exact .nil
  | cons hab _ ih => exact .cons ⟨hab, rfl⟩ (ih (s + 1))



/-- info: 'RunThePaper.Conform.forall₂_zipIdx' does not depend on any axioms -/
#guard_msgs in #print axioms forall₂_zipIdx

theorem AR.forall₂ {xs : Array α} {ys : Array β} (h : AR R xs ys) :
    List.Forall₂ R xs.toList ys.toList :=
  List.forall₂_iff_get.2 ⟨by simpa using h.1, fun i h1 h2 => by
    simpa using h.2 i (by simpa using h1) (by simpa using h2)⟩



/-- info: 'RunThePaper.Conform.AR.forall₂' does not depend on any axioms -/
#guard_msgs in #print axioms AR.forall₂

theorem size_groups (n : Nat) (key : Nat → Nat) (xs : Array α) : (groups n key xs).size = n := by
  unfold groups
  rw [← Array.foldl_toList]
  have : (Array.replicate n (#[] : Array α)).size = n := by simp
  generalize Array.replicate n (#[] : Array α) = A at this
  induction xs.zipIdx.toList generalizing A with
  | nil => exact this
  | cons _ _ ih => exact ih _ (by simpa using this)



/-- info: 'RunThePaper.Conform.size_groups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms size_groups

theorem AR.groups {xs : Array α} {ys : Array β} (h : AR R xs ys) (n : Nat) (key : Nat → Nat) :
    AR (AR R) (groups n key xs) (groups n key ys) := by
  unfold RunThePaper.Conform.groups
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_zipIdx, Array.toList_zipIdx]
  have start : AR (AR R) (Array.replicate n (#[] : Array α)) (Array.replicate n (#[] : Array β)) :=
    ⟨by simp, fun i _ _ => ⟨by simp, fun j h1 _ => by simp at h1⟩⟩
  generalize Array.replicate n (#[] : Array α) = A, Array.replicate n (#[] : Array β) = B at start
  have hl := forall₂_zipIdx h.forall₂ 0
  generalize xs.toList.zipIdx = l, ys.toList.zipIdx = m at hl
  induction hl generalizing A B with
  | nil => exact start
  | cons hab _ ih =>
    rename_i p q _ _
    obtain ⟨hr, hk⟩ := hab
    simp only [List.foldl_cons]
    rw [hk]
    exact ih _ _ (start.modify _ fun _ _ hs => hs.push hr)



/-- info: 'RunThePaper.Conform.AR.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AR.groups

theorem AR.foldMax [Context α] [Context β] {sa : Array α → α} {sb : Array β → β}
    (h : Sim R sa sb) {xs : Array α} {ys : Array β} (hxy : AR R xs ys) :
    R (xs.foldl max (xs.getD 0 default)) (ys.foldl max (ys.getD 0 default)) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have start := hxy.getD h.dflt 0
  generalize xs.getD 0 default = a, ys.getD 0 default = b at start
  have hl := hxy.forall₂
  generalize xs.toList = l, ys.toList = m at hl
  induction hl generalizing a b with
  | nil => exact start
  | cons hab _ ih => exact ih _ _ (h.max start hab)



/-- info: 'RunThePaper.Conform.AR.foldMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AR.foldMax

theorem AR.empty : AR R (#[] : Array α) (#[] : Array β) := ⟨rfl, fun _ h _ => by simp at h⟩

/-- info: 'RunThePaper.Conform.AR.empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms AR.empty

variable [Context α] [Context β] {sa : Array α → α} {sb : Array β → β}

theorem compute_sim (h : Sim R sa sb) (n : Node) {ps : List (Dense α)} {qs : List (Dense β)}
    (hp : List.Forall₂ (DR R) ps qs) {i : Option (Dense α)} {j : Option (Dense β)}
    (hi : Option.Rel (DR R) i j) : DR R (compute sa n ps i) (compute sb n qs j) := by
  have e : DR R (empty : Dense α) (empty : Dense β) := ⟨rfl, AR.empty⟩
  have ha : DR R (ps.headD empty) (qs.headD empty) := by
    cases hp with
    | nil => exact e
    | cons hab _ => exact hab
  have hb : DR R (ps.getD 1 empty) (qs.getD 1 empty) := by
    rcases hp with _ | ⟨_, _ | ⟨hab, _⟩⟩
    · exact e
    · exact e
    · exact hab
  obtain ⟨h1s, h1d⟩ := ha
  obtain ⟨h2s, h2d⟩ := hb
  rcases n with ⟨id, kind, parents, shape, axes, keepdim, axis, port, value, aten, source⟩
  cases kind <;> dsimp only [compute]
  case input => cases hi <;> first | exact e | assumption
  case const => exact And.intro rfl (AR.same h.rat _)
  case detach => exact And.intro rfl (AR.map (fun hx => hx) h1d)
  case add => exact And.intro rfl (AR.zipWith (fun hx hy => h.add hx hy) h1d h2d)
  case sub => exact And.intro rfl (AR.zipWith (fun hx hy => h.sub hx hy) h1d h2d)
  case mulElem => exact And.intro rfl (AR.zipWith (fun hx hy => h.mul hx hy) h1d h2d)
  case maxElem => exact And.intro rfl (AR.zipWith (fun hx hy => h.max hx hy) h1d h2d)
  case minElem => exact And.intro rfl (AR.zipWith (fun hx hy => h.min hx hy) h1d h2d)
  case inv => exact And.intro rfl (AR.map (fun hx => h.div h.one hx) h1d)
  case abs => exact And.intro rfl (AR.map (fun hx => h.abs hx) h1d)
  case sqrt => exact And.intro rfl (AR.map (fun hx => h.sqrt hx) h1d)
  case exp => exact And.intro rfl (AR.map (fun hx => h.exp hx) h1d)
  case log => exact And.intro rfl (AR.map (fun hx => h.log hx) h1d)
  case reshape => exact And.intro rfl h1d
  case broadcastTo =>
    rw [h1s]
    exact And.intro rfl (AR.ofFn fun _ => h1d.getD h.dflt _)
  case reduceSum =>
    rw [h1s]
    exact And.intro rfl (AR.map (fun hx => h.sum hx) (h1d.groups _ _))
  case sum =>
    rw [h1s]
    exact And.intro rfl (AR.map (fun hx => h.sum hx) (h1d.groups _ _))
  case reduceMean =>
    rw [h1s]
    exact And.intro rfl (AR.map (fun hx => h.div (h.sum hx) (h.nat _)) (h1d.groups _ _))
  case softmax =>
    simp only [Array.size_map, size_groups]
    have hm := AR.map (f := fun g : Array α => g.foldl max (g.getD 0 default))
      (g := fun g : Array β => g.foldl max (g.getD 0 default)) (fun hx => AR.foldMax h hx)
      (h1d.groups (size (kept shape [axis])) (group shape [axis]))
    have he := AR.zipIdx
      (f := fun x : α × Nat => MathFunctions.exp (x.1 - ((groups (size (kept shape [axis]))
        (group shape [axis]) (ps.headD empty).data).map fun g =>
          g.foldl max (g.getD 0 default)).getD (group shape [axis] x.2) default))
      (g := fun x : β × Nat => MathFunctions.exp (x.1 - ((groups (size (kept shape [axis]))
        (group shape [axis]) (qs.headD empty).data).map fun g =>
          g.foldl max (g.getD 0 default)).getD (group shape [axis] x.2) default))
      (fun _ hx => h.exp (h.sub hx (hm.getD h.dflt _))) h1d
    have hs := AR.map (fun hx => h.sum hx)
      (he.groups (size (kept shape [axis])) (group shape [axis]))
    exact And.intro rfl (AR.zipIdx (fun _ hx => h.div hx (hs.getD h.dflt _)) he)
  all_goals exact e



/-- info: 'RunThePaper.Conform.compute_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compute_sim

omit [Context α] [Context β] in
theorem lookup_sim {insA : List (String × Dense α)} {insB : List (String × Dense β)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DR R p.2 q.2) insA insB) (k : String) :
    Option.Rel (DR R) (insA.lookup k) (insB.lookup k) := by
  induction h with
  | nil => exact .none
  | cons hpq _ ih =>
    obtain ⟨hk, hd⟩ := hpq
    simp only [List.lookup, hk]
    split
    · exact .some hd
    · exact ih



/-- info: 'RunThePaper.Conform.lookup_sim' does not depend on any axioms -/
#guard_msgs in #print axioms lookup_sim

omit [Context α] [Context β] in
theorem mapM_sim {va : Array (Dense α)} {vb : Array (Dense β)} (hv : AR (DR R) va vb)
    (m : Nat → String) {l : List Nat} {ps : List (Dense α)}
    (h : l.mapM (fun p => (va[p]?).elim (throw (m p) : Except String (Dense α)) pure) = .ok ps) :
    ∃ qs, List.Forall₂ (DR R) ps qs ∧
      ∀ m' : Nat → String,
        l.mapM (fun p => (vb[p]?).elim (throw (m' p) : Except String (Dense β)) pure) = .ok qs := by
  induction l generalizing ps with
  | nil =>
    cases h
    exact ⟨[], .nil, fun _ => rfl⟩
  | cons p l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, has, h⟩ := bind_ok h
    cases h
    obtain ⟨qs, hq, hqs⟩ := ih has
    cases hp : va[p]? with
    | none =>
      rw [hp] at ha
      cases ha
    | some a' =>
      rw [hp] at ha
      cases ha
      have hl : p < va.size := (Array.getElem?_eq_some_iff.1 hp).1
      have he : va[p] = a := (Array.getElem?_eq_some_iff.1 hp).2
      have hl' : p < vb.size := hv.1 ▸ hl
      refine ⟨vb[p] :: qs, .cons (he ▸ hv.2 p hl hl') hq, fun m' => ?_⟩
      rw [List.mapM_cons, Array.getElem?_eq_getElem hl', hqs m']
      rfl



/-- info: 'RunThePaper.Conform.mapM_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mapM_sim

omit [Context α] [Context β] in
theorem dims_eq {ps : List (Dense α)} {qs : List (Dense β)} (h : List.Forall₂ (DR R) ps qs) :
    ps.map dims = qs.map dims := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [dims, hab.1, hab.2.1, ih]



/-- info: 'RunThePaper.Conform.dims_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms dims_eq

theorem step_sim (h : Sim R sa sb) {insA : List (String × Dense α)} {insB : List (String × Dense β)}
    (hins : List.Forall₂ (fun p q => p.1 = q.1 ∧ DR R p.2 q.2) insA insB)
    {va : Array (Dense α)} {vb : Array (Dense β)} (hv : AR (DR R) va vb) (n : Node) {d : Dense α}
    (hd : step sa insA va n = .ok d) : ∃ e, step sb insB vb n = .ok e ∧ DR R d e := by
  unfold step at hd ⊢
  rw [← hv.1]
  by_cases c1 : (n.id == va.size) = true <;> simp only [c1, ↓reduceIte] at hd ⊢
  · by_cases c2 : supported.contains n.kind = true <;> simp only [c2, ↓reduceIte] at hd ⊢
    · obtain ⟨ps, hps, hd⟩ := bind_ok hd
      obtain ⟨qs, hpq, hqs⟩ := mapM_sim hv _ hps
      rw [hqs _]
      obtain ⟨u, hc, hd⟩ := bind_ok hd
      have hin := lookup_sim hins n.port
      have hi : (insA.lookup n.port).map dims = (insB.lookup n.port).map dims := by
        generalize insA.lookup n.port = x, insB.lookup n.port = y at hin
        cases hin with
        | none => rfl
        | some hab => simp [dims, hab.1, hab.2.1]
      simp only [bind, Except.bind]
      rw [← dims_eq hpq, ← hi, hc]
      cases hd
      exact ⟨_, rfl, compute_sim h n hpq hin⟩
    · cases hd
  · cases hd



/-- info: 'RunThePaper.Conform.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_sim

theorem eval_sim (h : Sim R sa sb) {insA : List (String × Dense α)} {insB : List (String × Dense β)}
    (hins : List.Forall₂ (fun p q => p.1 = q.1 ∧ DR R p.2 q.2) insA insB) (g : Graph)
    {va : Array (Dense α)} (hd : eval sa g insA = .ok va) :
    ∃ vb, eval sb g insB = .ok vb ∧ AR (DR R) va vb := by
  unfold eval at hd ⊢
  rw [← Array.foldlM_toList] at hd ⊢
  have start : AR (DR R) (#[] : Array (Dense α)) (#[] : Array (Dense β)) := AR.empty
  generalize (#[] : Array (Dense α)) = A, (#[] : Array (Dense β)) = B at start hd ⊢
  generalize g.nodes.toList = ns at hd ⊢
  induction ns generalizing A B with
  | nil =>
    cases hd
    exact ⟨B, rfl, start⟩
  | cons n l ih =>
    rw [List.foldlM_cons] at hd ⊢
    obtain ⟨A', hA, hd⟩ := bind_ok hd
    obtain ⟨d, hs, hA⟩ := bind_ok hA
    cases hA
    obtain ⟨e, he, hde⟩ := step_sim h hins start n hs
    obtain ⟨vb, hvb, hr⟩ := ih _ _ (start.push hde) hd
    refine ⟨vb, ?_, hr⟩
    simp only [bind, Except.bind, he, pure, Except.pure]
    exact hvb



/-- info: 'RunThePaper.Conform.eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_sim

end

namespace Ieee

variable {f : FloatFormat}


/-- a value of the carrier claims what its enclosure claims -/
def Within (a : Ieee f) (x : ℝ) : Prop := Encl.Encloses (enc a) x

theorem lift_within (hf : f.isIEEE = true) {e : Encl} {x : ℝ} (he : Encl.Encloses e x) :
    Within (lift f e) x := by
  have hr := lift_rounds hf he (f := f)
  cases h : lift f e with
  | none => exact True.intro
  | some I =>
    rw [h] at hr
    exact encloses (hr rfl).1



/-- info: 'RunThePaper.Conform.Ieee.lift_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lift_within

theorem contains_of_within {a : Ieee f} {x : ℝ} (h : Within a x) (hs : a.isSome) :
    Contains f a x := by
  rcases a with _ | I
  · cases hs
  · exact ⟨I, rfl, (containsReal_some_iff I x).1 h⟩



/-- info: 'RunThePaper.Conform.Ieee.contains_of_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contains_of_within

theorem some_of_acc {l : List (Ieee f)} {r : ℚ × ℚ × ℚ} (h : (l.foldl acc (some r)).isSome) :
    ∀ a ∈ l, a.isSome := by
  induction l generalizing r with
  | nil => intro _ h; cases h
  | cons a l ih =>
    rcases a with _ | I
    · simp [List.foldl, acc, foldl_acc_none] at h
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact ih h b hb



/-- info: 'RunThePaper.Conform.Ieee.some_of_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms some_of_acc

theorem contains_of_sum {xs : Array (Ieee f)} {ys : Array ℝ} (h : AR Within xs ys)
    (hs : (sum f xs).isSome) : List.Forall₂ (Contains f) xs.toList ys.toList := by
  have hsome : ∀ a ∈ xs.toList, a.isSome := by
    cases hacc : xs.toList.foldl acc (some (0, 0, 0)) with
    | none => simp [sum, ← Array.foldl_toList, hacc] at hs
    | some r => exact some_of_acc (r := (0, 0, 0)) (by rw [hacc]; rfl)
  have hl := h.forall₂
  generalize xs.toList = l, ys.toList = m at hl hsome
  induction hl with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (contains_of_within hab (hsome _ List.mem_cons_self))
      (ih fun a ha => hsome a (List.mem_cons_of_mem _ ha))

/-- info: 'RunThePaper.Conform.Ieee.contains_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contains_of_sum

/-- the real sum of an array -/
noncomputable def realSum (xs : Array ℝ) : ℝ := xs.toList.sum

theorem sum_within (hf : f.isIEEE = true) {xs : Array (Ieee f)} {ys : Array ℝ}
    (h : AR Within xs ys) : Within (sum f xs) (realSum ys) := by
  cases hs : sum f xs with
  | none => exact True.intro
  | some I =>
    have hi : (sum f xs).isSome := by rw [hs]; rfl
    have hc := (sum_contains hf (contains_of_sum h hi) hi).1
    rw [hs] at hc
    exact encloses hc



/-- info: 'RunThePaper.Conform.Ieee.sum_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_within

theorem sim_real (hf : f.isIEEE = true) : Sim (Within (f := f)) (sum f) realSum where
  add ha hb := lift_within hf (Encl.add_encloses ha hb)
  sub ha hb := lift_within hf (Encl.sub_encloses ha hb)
  mul ha hb := lift_within hf (Encl.mul_encloses ha hb)
  div ha hb := lift_within hf (Encl.div_encloses ha hb)
  max ha hb := lift_within hf (Encl.max_encloses ha hb)
  min ha hb := lift_within hf (Encl.min_encloses ha hb)
  abs ha := lift_within hf (Encl.abs_encloses ha)
  sqrt ha := lift_within hf (Encl.sqrt_encloses ha)
  exp ha := lift_within hf (Encl.exp_encloses ha)
  log ha := lift_within hf (Encl.log_encloses ha)
  one := lift_within hf Encl.one_encloses
  nat n := lift_within hf (Encl.natCast_encloses n)
  rat q := lift_within hf (Encl.ratCast_encloses q)
  dflt := trivial
  sum h := sum_within hf h

/-- info: 'RunThePaper.Conform.Ieee.sim_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sim_real

/-- the enclosed engine's sum, a fold of the entries in order from zero, encloses the real sum -/
theorem sum_encl {xs : Array Encl} {ys : Array ℝ} (h : AR Encl.Encloses xs ys) :
    Encl.Encloses (xs.foldl (· + ·) 0) (realSum ys) := by
  rw [← Array.foldl_toList, realSum, List.sum_eq_foldl]
  exact Encl.foldl_encloses h.forall₂ Encl.zero_encloses

/-- info: 'RunThePaper.Conform.Ieee.sum_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_encl

theorem sim_encl : Sim Encl.Encloses (fun xs : Array Encl => xs.foldl (· + ·) 0) realSum where
  add := Encl.add_encloses
  sub := Encl.sub_encloses
  mul := Encl.mul_encloses
  div := Encl.div_encloses
  max := Encl.max_encloses
  min := Encl.min_encloses
  abs := Encl.abs_encloses
  sqrt := Encl.sqrt_encloses
  exp := Encl.exp_encloses
  log := Encl.log_encloses
  one := Encl.one_encloses
  nat := Encl.natCast_encloses
  rat := Encl.ratCast_encloses
  dflt := trivial
  sum := sum_encl

/-- info: 'RunThePaper.Conform.Ieee.sim_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sim_encl

/-- where a graph evaluates at the enclosed engine, every node's enclosure holds the node's value
over the reals, on any real inputs its inputs enclose -/
theorem eval_encloses (g : Graph) {ins : List (String × Dense Encl)} {vals : Array (Dense Encl)}
    (h : eval (fun xs : Array Encl => xs.foldl (· + ·) 0) g ins = .ok vals)
    {xs : List (String × Dense ℝ)}
    (hx : List.Forall₂ (fun p q => p.1 = q.1 ∧ DR Encl.Encloses p.2 q.2) ins xs) :
    ∃ ys, eval realSum g xs = .ok ys ∧ AR (DR Encl.Encloses) vals ys :=
  eval_sim sim_encl hx g h

/-- info: 'RunThePaper.Conform.Ieee.eval_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_encloses

/-- an execution in the format: a real carrier whose every operation is the real one rounded to
the nearest number of the format, ties to even; `exp`, `log` and `sqrt` are rounded so too, which
the standard asks of a square root and a math library need not give an exponential or a logarithm -/
def Near (_ : FloatFormat) := ℝ

/-- a real rounded to the nearest number of the format, ties to even -/
noncomputable def near (f : FloatFormat) (x : ℝ) : Near f := Model.roundAt f x

noncomputable instance : Inhabited (Near f) := ⟨(0 : ℝ)⟩
noncomputable instance : Zero (Near f) := ⟨(0 : ℝ)⟩
noncomputable instance : One (Near f) := ⟨near f 1⟩
noncomputable instance : Add (Near f) := ⟨fun a b : ℝ => near f (a + b)⟩
noncomputable instance : Sub (Near f) := ⟨fun a b : ℝ => near f (a - b)⟩
noncomputable instance : Mul (Near f) := ⟨fun a b : ℝ => near f (a * b)⟩
noncomputable instance : Div (Near f) := ⟨fun a b : ℝ => near f (a / b)⟩
noncomputable instance : Min (Near f) := ⟨fun a b : ℝ => near f (min a b)⟩
noncomputable instance : Max (Near f) := ⟨fun a b : ℝ => near f (max a b)⟩
noncomputable instance : Neg (Near f) := ⟨fun a : ℝ => near f (-a)⟩
noncomputable instance : NatCast (Near f) := ⟨fun n => near f (n : ℝ)⟩
noncomputable instance : RatCast (Near f) := ⟨fun q => near f (q : ℝ)⟩
noncomputable instance : Pow (Near f) (Near f) := ⟨fun _ _ => (0 : ℝ)⟩
noncomputable instance : BEq (Near f) := ⟨fun a b : ℝ => @decide (a = b) (Classical.dec _)⟩
noncomputable instance : LT (Near f) := ⟨fun a b : ℝ => a < b⟩
noncomputable instance : LE (Near f) := ⟨fun a b : ℝ => a ≤ b⟩

noncomputable instance : MathFunctions (Near f) where
  exp (a : ℝ) := near f (Real.exp a)
  tanh (a : ℝ) := near f (Real.tanh a)
  cosh (a : ℝ) := near f (Real.cosh a)
  sqrt (a : ℝ) := near f (Real.sqrt a)
  abs (a : ℝ) := near f |a|
  log (a : ℝ) := near f (Real.log a)
  pi := near f Real.pi
  cos (a : ℝ) := near f (Real.cos a)
  sin (a : ℝ) := near f (Real.sin a)
  sinh (a : ℝ) := near f (Real.sinh a)

noncomputable instance : Context (Near f) where
  defaultEpsilon := (0 : ℝ)
  decidableGT _ _ := Classical.dec _

/-- what a value of the carrier claims of an execution's value: its enclosure holds it, and it is
a number of the format -/
def OnGrid (a : Ieee f) (x : Near f) : Prop :=
  Within a x ∧ genericFormat binaryRadix (Model.fexpOf f) (x : ℝ)

theorem near_grid (x : ℝ) : genericFormat binaryRadix (Model.fexpOf f) (near f x : ℝ) :=
  generic_format_round nearestEven _



/-- info: 'RunThePaper.Conform.Ieee.near_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms near_grid

theorem lift_near (hf : f.isIEEE = true) {e : Encl} {x : ℝ} (he : Encl.Encloses e x) :
    OnGrid (lift f e) (near f x) := by
  refine ⟨?_, near_grid x⟩
  have hr := lift_rounds hf he (f := f)
  cases h : lift f e with
  | none => exact True.intro
  | some I =>
    rw [h] at hr
    exact encloses (hr rfl).2

/-- info: 'RunThePaper.Conform.Ieee.lift_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lift_near

/-- the sums of an execution: an empty one is zero, any other the value of a binary tree of
nearest-even additions over its entries in some order -/
def Orders (f : FloatFormat) (s : Array (Near f) → Near f) : Prop :=
  ∀ ys : Array (Near f), (ys.size = 0 ∧ s ys = (0 : ℝ)) ∨
    ∃ t : ReductionTree ℝ, t.leaves.Perm ys.toList ∧ s ys = t.eval (addN f) id

theorem sum_near (hf : f.isIEEE = true) {s : Array (Near f) → Near f} (hs : Orders f s)
    {xs : Array (Ieee f)} {ys : Array (Near f)} (h : AR OnGrid xs ys) :
    OnGrid (sum f xs) (s ys) := by
  have hw : AR Within xs ys := ⟨h.1, fun i h1 h2 => (h.2 i h1 h2).1⟩
  have hg : ∀ y ∈ ys.toList, genericFormat binaryRadix (Model.fexpOf f) y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simpa using (h.2 i (by simpa [h.1] using hi) (by simpa using hi)).2
  have hl : xs.toList.length = ys.toList.length := by simpa using h.1
  rcases hs ys with ⟨h0, he⟩ | ⟨t, ht, he⟩
  · rw [he]
    refine ⟨?_, generic_format_zero⟩
    cases hsum : sum f xs with
    | none => exact True.intro
    | some I =>
      have hi : (sum f xs).isSome := by rw [hsum]; rfl
      have hc := (sum_contains hf (contains_of_sum hw hi) hi).1
      have : ys.toList = [] := by simpa using h0
      rw [hsum, this] at hc
      exact encloses hc
  · rw [he]
    refine ⟨?_, eval_generic t fun y hy => hg y (ht.subset hy)⟩
    cases hsum : sum f xs with
    | none => exact True.intro
    | some I =>
      have hi : (sum f xs).isSome := by rw [hsum]; rfl
      have hc := (sum_contains hf (contains_of_sum hw hi) hi).2 t ht hg
      rw [hsum] at hc
      exact encloses hc



/-- info: 'RunThePaper.Conform.Ieee.sum_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_near

theorem sim_near (hf : f.isIEEE = true) {s : Array (Near f) → Near f} (hs : Orders f s) :
    Sim (OnGrid (f := f)) (sum f) s where
  add ha hb := lift_near hf (Encl.add_encloses ha.1 hb.1)
  sub ha hb := lift_near hf (Encl.sub_encloses ha.1 hb.1)
  mul ha hb := lift_near hf (Encl.mul_encloses ha.1 hb.1)
  div ha hb := lift_near hf (Encl.div_encloses ha.1 hb.1)
  max ha hb := lift_near hf (Encl.max_encloses ha.1 hb.1)
  min ha hb := lift_near hf (Encl.min_encloses ha.1 hb.1)
  abs ha := lift_near hf (Encl.abs_encloses ha.1)
  sqrt ha := lift_near hf (Encl.sqrt_encloses ha.1)
  exp ha := lift_near hf (Encl.exp_encloses ha.1)
  log ha := lift_near hf (Encl.log_encloses ha.1)
  one := lift_near hf Encl.one_encloses
  nat n := lift_near hf (Encl.natCast_encloses n)
  rat q := lift_near hf (Encl.ratCast_encloses q)
  dflt := ⟨True.intro, generic_format_zero⟩
  sum h := sum_near hf hs h

/-- info: 'RunThePaper.Conform.Ieee.sim_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sim_near

/-- the bound a `numerical` or a `structural` verdict names. Where a graph evaluates at the IEEE
carrier, every node's value encloses the node's value over the reals, on any real inputs its
inputs enclose; and it encloses the node's value in any execution in the format, on any numbers
of the format its inputs enclose, with every operation rounded to the nearest number, ties to
even, and every sum added in any order. The second claim assumes `exp` and `log` correctly
rounded, as `Near` states, which a math library need not give. The third is the other leg the
classifier reads: where the graph evaluates at the enclosed engine, on any inputs, every node's
enclosure holds the node's value over the reals, on any real inputs its inputs enclose -/

theorem eval_contains (hf : f.isIEEE = true) (g : Graph) {ins : List (String × Dense (Ieee f))}
    {vals : Array (Dense (Ieee f))} (h : eval (sum f) g ins = .ok vals) :
    (∀ xs : List (String × Dense ℝ),
      List.Forall₂ (fun p q => p.1 = q.1 ∧ DR Within p.2 q.2) ins xs →
      ∃ ys, eval realSum g xs = .ok ys ∧ AR (DR Within) vals ys) ∧
    (∀ s : Array (Near f) → Near f, Orders f s → ∀ xs : List (String × Dense (Near f)),
      List.Forall₂ (fun p q => p.1 = q.1 ∧ DR OnGrid p.2 q.2) ins xs →
        ∃ ys, eval s g xs = .ok ys ∧ AR (DR OnGrid) vals ys) ∧
    (∀ (es : List (String × Dense Encl)) (ev : Array (Dense Encl)),
      eval (fun xs : Array Encl => xs.foldl (· + ·) 0) g es = .ok ev →
      ∀ xs : List (String × Dense ℝ),
        List.Forall₂ (fun p q => p.1 = q.1 ∧ DR Encl.Encloses p.2 q.2) es xs →
          ∃ ys, eval realSum g xs = .ok ys ∧ AR (DR Encl.Encloses) ev ys) :=
  ⟨fun _ hx => eval_sim (sim_real hf) hx g h, fun _ hs _ hx => eval_sim (sim_near hf hs) hx g h,
    fun _ _ he _ hx => eval_encloses g he hx⟩



/-- info: 'RunThePaper.Conform.Ieee.eval_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_contains

end Ieee

end RunThePaper.Conform
