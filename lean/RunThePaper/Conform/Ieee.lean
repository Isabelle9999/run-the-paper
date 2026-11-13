import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.PowerProof
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Numerics.Reduction.Error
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
then rounded outward. `ops_encloses` is the conjunction of these theorems.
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

/-- the bound a `numerical` verdict names: every operation the carrier evaluates contains the real
result and its nearest-even rounding, and every sum every tree of nearest-even additions -/
theorem ops_encloses (hf : f.isIEEE = true) :
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (a + b).isSome →
      Rounds f (a + b) (x + y)) ∧
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (a - b).isSome →
      Rounds f (a - b) (x - y)) ∧
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (a * b).isSome →
      Rounds f (a * b) (x * y)) ∧
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (a / b).isSome →
      Rounds f (a / b) (x / y)) ∧
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (min a b).isSome →
      Rounds f (min a b) (min x y)) ∧
    (∀ {a b : Ieee f} {x y : ℝ}, Contains f a x → Contains f b y → (max a b).isSome →
      Rounds f (max a b) (max x y)) ∧
    (∀ {a : Ieee f} {x : ℝ}, Contains f a x → (-a).isSome → Rounds f (-a) (-x)) ∧
    (∀ {a : Ieee f} {x : ℝ}, Contains f a x → (MathFunctions.abs a).isSome →
      Rounds f (MathFunctions.abs a) |x|) ∧
    (∀ {a : Ieee f} {x : ℝ}, Contains f a x → (MathFunctions.exp a).isSome →
      Rounds f (MathFunctions.exp a) (Real.exp x)) ∧
    (∀ {a : Ieee f} {x : ℝ}, Contains f a x → (MathFunctions.log a).isSome →
      Rounds f (MathFunctions.log a) (Real.log x)) ∧
    (∀ {a : Ieee f} {x : ℝ}, Contains f a x → (MathFunctions.sqrt a).isSome →
      Rounds f (MathFunctions.sqrt a) (Real.sqrt x)) ∧
    (∀ n : ℕ, (n : Ieee f).isSome → Rounds f n n) ∧
    (∀ q : ℚ, ((q : ℚ) : Ieee f).isSome → Rounds f q q) ∧
    (∀ {xs : Array (Ieee f)} {ys : List ℝ}, List.Forall₂ (Contains f) xs.toList ys →
      (sum f xs).isSome → Contains f (sum f xs) ys.sum ∧
        ∀ t : ReductionTree ℝ, t.leaves.Perm ys →
          (∀ y ∈ ys, genericFormat binaryRadix (Model.fexpOf f) y) →
            Contains f (sum f xs) (t.eval (addN f) id)) :=
  ⟨add_rounds hf, sub_rounds hf, mul_rounds hf, div_rounds hf, min_rounds hf, max_rounds hf,
    neg_rounds hf, abs_rounds hf, exp_rounds hf, log_rounds hf, sqrt_rounds hf,
    natCast_rounds hf, ratCast_rounds hf, sum_contains hf⟩

/-- info: 'RunThePaper.Conform.Ieee.ops_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ops_encloses

end Ieee

end RunThePaper.Conform
