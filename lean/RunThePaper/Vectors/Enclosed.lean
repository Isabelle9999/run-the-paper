import FloatLib.Numerics.Enclosure.Interval.ElementaryProof
import FloatLib.Numerics.Enclosure.Interval.OperationsProof
import FloatLib.Numerics.Enclosure.Interval.Hyperbolic
import RunThePaper.Vectors.Exact
import RunThePaper.Spec.GRPO
import RunThePaper.Spec.DPO
import RunThePaper.Spec.PPO
import RunThePaper.Spec.KL
import RunThePaper.Spec.CrossEntropy
import RunThePaper.Spec.Common

/-!
# The enclosed engine

Evaluation under enclosures. A value is a pair of rational bounds the real value lies between, or
nothing where the engine has no bounds to give: a logarithm of a range that reaches zero, a
division by a range that crosses zero, a function the engine does not evaluate. `exp`, `log` and
`sqrt` are enclosed at the degree and the precision stated here, so the bounds of a
transcendental are rationals and nothing is rounded to a float.

Every bound a suite writes is widened onto a dyadic grid at least one full step beyond the bound
computed, so a width is never zero and a number is never long. `Encloses` is the relational
specification, one theorem per operation beside it, and one through the sum and `ofFn` the
objectives are built from; the enclosure arithmetic and its soundness are the enclosure library's,
this file only carries them through the carrier. `grpoSuite_encloses` is the theorem for the whole
GRPO objective: every output the suite writes encloses the objective over the reals on its case;
`dpoSuite_encloses` is the same theorem for the DPO loss, `ppoSuite_encloses` for the PPO-clip
objective, `klSuite_encloses` for the KL estimates, `ceSuite_encloses` for the cross-entropy.
-/

open FloatLib.Numerics.Interval TorchLean

namespace RunThePaper.Vectors

/-- a pair of rational bounds -/
abbrev Itv := FloatLib.Numerics.Interval ℚ

/-- an enclosure of a value, or nothing where the engine determines none -/
abbrev Encl := Option Itv

namespace Encl

/-- the rounding the enclosure library supplies for exact rational endpoints: no adjustment, so a
bound this engine computes is the operation's own -/
def R := Internal.rationalOutwardRounding

/-- the number of terms the engine evaluates the exponential and the logarithm series to -/
def degree : Nat := 24

/-- the exponent of the dyadic grid the engine widens a suite's bounds onto: a step of `2 ^ -32` -/
def prec : Nat := 32

/-- the exponent of the dyadic grid the engine takes a square root on: a step of `2 ^ -64`, finer
than a binary64 step near one, so the IEEE carrier's square root fits a suite's bound -/
def sqrtPrec : Nat := 64

/-- an operation of two enclosures, undetermined as soon as an operand is or the operation has no
bounds to give -/
def bin (f : Itv → Itv → Option Itv) : Encl → Encl → Encl
  | some a, some b => f a b
  | _, _ => none

/-- a comparison answers only on separated enclosures: below when every value of the one is below
every value of the other -/
def lt? : Encl → Encl → Bool
  | some a, some b => decide (a.hi < b.lo)
  | _, _ => false

/-- as `lt?`, with the bounds allowed to touch -/
def le? : Encl → Encl → Bool
  | some a, some b => decide (a.hi ≤ b.lo)
  | _, _ => false

/-- two enclosures are equal only when both are one point and the points agree -/
def beq? : Encl → Encl → Bool
  | some a, some b => a.lo == a.hi && a.lo == b.lo && b.lo == b.hi
  | _, _ => false

instance : Zero Encl := ⟨some (point 0)⟩
instance : One Encl := ⟨some (point 1)⟩
instance : Add Encl := ⟨bin (add? R)⟩
instance : Sub Encl := ⟨bin (sub? R)⟩
instance : Mul Encl := ⟨bin (mul? R)⟩
instance : Div Encl := ⟨bin (div? R)⟩
instance : Min Encl := ⟨bin (min? R)⟩
instance : Max Encl := ⟨bin (max? R)⟩
instance : Neg Encl := ⟨fun a => a.bind (neg? R)⟩
instance : NatCast Encl := ⟨fun n => some (point (n : ℚ))⟩
instance : RatCast Encl := ⟨fun q => some (point q)⟩

/-- no power of this carrier is enclosed: the engine states no bound for a rational exponent -/
instance : Pow Encl Encl := ⟨fun _ _ => none⟩

instance : BEq Encl := ⟨beq?⟩
instance : LT Encl := ⟨fun a b => lt? a b = true⟩
instance : LE Encl := ⟨fun a b => le? a b = true⟩

instance (a b : Encl) : Decidable (a < b) := inferInstanceAs (Decidable (lt? a b = true))
instance (a b : Encl) : Decidable (a ≤ b) := inferInstanceAs (Decidable (le? a b = true))

/-- the three functions the engine encloses, each at the degree or the precision above, and the
absolute value; every other function of the interface has no enclosure here, as has `π` -/
instance : MathFunctions Encl where
  exp a := a.map (fun I => expBounds I degree)
  tanh _ := none
  cosh _ := none
  sqrt a := a.bind (fun I => sqrtBounds? I sqrtPrec)
  abs a := a.bind (abs? R)
  log a := a.bind (fun I => logBounds? I degree)
  pi := none
  cos _ := none
  sin _ := none
  sinh _ := none

/-- the enclosure carrier as a scalar of the tensor library. A definition that branches on a
comparison of two scalars is not judged soundly here: a comparison of two enclosures that overlap
answers false whichever way the real values compare, so the branch taken is the carrier's and not
the method's. Only the operations with a theorem below are claimed to respect `Encloses`. -/
instance : Context Encl where
  defaultEpsilon := some (point (1 / 1000000))
  decidableGT a b := inferInstanceAs (Decidable (b < a))

/-- what a value of the carrier claims about a real value: an undetermined one claims nothing, an
enclosure that the real value lies between its bounds -/
def Encloses : Encl → ℝ → Prop
  | none, _ => True
  | some I, x => I.ContainsReal some x

/-- an operation of two enclosures respects the claim when its bounds enclose the real operation
of any two enclosed values -/
theorem bin_encloses {f : Itv → Itv → Option Itv} {g : ℝ → ℝ → ℝ}
    (h : ∀ (A B K : Itv) (u v : ℝ), f A B = some K → A.ContainsReal some u →
      B.ContainsReal some v → K.ContainsReal some (g u v))
    {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (bin f a b) (g x y) := by
  rcases a with _ | A
  · rcases b with _ | B <;> trivial
  rcases b with _ | B
  · trivial
  show Encloses (f A B) (g x y)
  cases hf : f A B with
  | none => trivial
  | some K => exact h A B K x y hf ha hb

/-- info: 'RunThePaper.Vectors.Encl.bin_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bin_encloses

/-- an operation of one enclosure that may have no bounds to give -/
theorem bind_encloses {f : Itv → Option Itv} {g : ℝ → ℝ}
    (h : ∀ (A K : Itv) (u : ℝ), f A = some K → A.ContainsReal some u →
      K.ContainsReal some (g u))
    {a : Encl} {x : ℝ} (ha : Encloses a x) : Encloses (a.bind f) (g x) := by
  rcases a with _ | A
  · trivial
  show Encloses (f A) (g x)
  cases hf : f A with
  | none => trivial
  | some K => exact h A K x hf ha

/-- info: 'RunThePaper.Vectors.Encl.bind_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bind_encloses

/-- an operation of one enclosure that always has bounds to give -/
theorem map_encloses {f : Itv → Itv} {g : ℝ → ℝ}
    (h : ∀ (A : Itv) (u : ℝ), A.ContainsReal some u → (f A).ContainsReal some (g u))
    {a : Encl} {x : ℝ} (ha : Encloses a x) : Encloses (a.map f) (g x) := by
  rcases a with _ | A
  · trivial
  exact h A x ha

/-- info: 'RunThePaper.Vectors.Encl.map_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms map_encloses

theorem zero_encloses : Encloses (0 : Encl) 0 := by
  simp [Encloses, point]

/-- info: 'RunThePaper.Vectors.Encl.zero_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_encloses

theorem one_encloses : Encloses (1 : Encl) 1 := by
  simp [Encloses, point]

/-- info: 'RunThePaper.Vectors.Encl.one_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_encloses

theorem add_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a + b) (x + y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_add? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.add_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_encloses

theorem sub_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a - b) (x - y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_sub? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.sub_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_encloses

theorem mul_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a * b) (x * y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_mul? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.mul_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_encloses

/-- a divisor whose enclosure reaches zero leaves nothing: the engine has no bounds for the
quotient -/
theorem div_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (a / b) (x / y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_div? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.div_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_encloses

theorem min_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (min a b) (min x y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_min? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.min_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms min_encloses

theorem max_encloses {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (max a b) (max x y) :=
  bin_encloses (fun _ _ _ _ _ hf hu hv => containsReal_max? R hf hu hv) ha hb

/-- info: 'RunThePaper.Vectors.Encl.max_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms max_encloses

theorem neg_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) : Encloses (-a) (-x) :=
  bind_encloses (fun _ _ _ hf hu => containsReal_neg? R hf hu) ha

/-- info: 'RunThePaper.Vectors.Encl.neg_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_encloses

theorem abs_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) :
    Encloses (MathFunctions.abs a) |x| :=
  bind_encloses (fun _ _ _ hf hu => containsReal_abs? R hf hu) ha

/-- info: 'RunThePaper.Vectors.Encl.abs_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_encloses

theorem exp_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) :
    Encloses (MathFunctions.exp a) (Real.exp x) :=
  map_encloses (fun A _ hu => containsReal_expBounds A degree hu) ha

/-- info: 'RunThePaper.Vectors.Encl.exp_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exp_encloses

/-- a logarithm of a range that reaches zero leaves nothing -/
theorem log_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) :
    Encloses (MathFunctions.log a) (Real.log x) :=
  bind_encloses (fun _ _ _ hf hu => containsReal_logBounds? hf hu) ha

/-- info: 'RunThePaper.Vectors.Encl.log_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log_encloses

/-- a square root of a range that reaches below zero leaves nothing -/
theorem sqrt_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) :
    Encloses (MathFunctions.sqrt a) (Real.sqrt x) :=
  bind_encloses (fun _ _ _ hf hu => containsReal_sqrtBounds? hf hu) ha

/-- info: 'RunThePaper.Vectors.Encl.sqrt_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt_encloses

theorem natCast_encloses (n : ℕ) : Encloses (n : Encl) (n : ℝ) := by
  simp [Encloses, point]

/-- info: 'RunThePaper.Vectors.Encl.natCast_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms natCast_encloses

theorem ratCast_encloses (q : ℚ) : Encloses ((q : ℚ) : Encl) (q : ℝ) :=
  (containsReal_some_iff (point q) (q : ℝ)).2 (by simp [point])

/-- info: 'RunThePaper.Vectors.Encl.ratCast_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ratCast_encloses

/-- a choice the definition makes on a variant, not on a scalar, takes the same branch on both
sides -/
theorem ite_encloses (c : Bool) {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (if c then a else b) (if c then x else y) := by
  cases c <;> assumption

/-- info: 'RunThePaper.Vectors.Encl.ite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ite_encloses

theorem foldl_encloses {l : List Encl} {m : List ℝ} (h : List.Forall₂ Encloses l m) {a : Encl}
    {x : ℝ} (ha : Encloses a x) : Encloses (l.foldl (· + ·) a) (m.foldl (· + ·) x) := by
  induction h generalizing a x with
  | nil => exact ha
  | cons hb _ ih => exact ih (add_encloses ha hb)

/-- info: 'RunThePaper.Vectors.Encl.foldl_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldl_encloses

/-- the tensor library's sum of a vector, a fold of its entries in order -/
theorem sum_encloses {n : Nat} {a : Tensor Encl [n]} {x : Tensor ℝ [n]}
    (h : ∀ i : Fin n, Encloses a[i] x[i]) : Encloses (Tensor.sumSpec a) (Tensor.sumSpec x) := by
  rw [← Tensor.ofFn_getScalar a, ← Tensor.ofFn_getScalar x]
  simp only [Tensor.sumSpec, Tensor.foldlSpec, TorchLean.Tensor.Internal.Rep.foldl_eq_data_foldl,
    Tensor.ofFn, TorchLean.Tensor.Internal.Rep.data, TorchLean.Tensor.Internal.Rep.ofFn,
    TorchLean.Tensor.Internal.Rep.ofFlatFn, TorchLean.Storage.toArray_ofFn, ← Array.foldl_toList,
    Array.toList_ofFn]
  refine foldl_encloses ?_ zero_encloses
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i _ _ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn, Tensor.getScalar_eq_apply]
  exact h _

/-- info: 'RunThePaper.Vectors.Encl.sum_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_encloses

theorem ofFn_encloses {n : Nat} {f : Fin n → Encl} {g : Fin n → ℝ} (h : ∀ i, Encloses (f i) (g i))
    (i : Fin n) : Encloses (Tensor.ofFn f)[i] (Tensor.ofFn g)[i] := by
  simpa [GetElem.getElem] using h i

/-- info: 'RunThePaper.Vectors.Encl.ofFn_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofFn_encloses

theorem matrix_encloses {m n : Nat} {f : Fin m → Fin n → Encl} {g : Fin m → Fin n → ℝ}
    (h : ∀ i j, Encloses (f i j) (g i j)) (i : Fin m) (j : Fin n) :
    Encloses (Tensor.matrix f)[(i, j)] (Tensor.matrix g)[(i, j)] := by
  simpa [GetElem.getElem, Tensor.matrix, Spec.get2, Spec.get_dim] using h i j

/-- info: 'RunThePaper.Vectors.Encl.matrix_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms matrix_encloses

/-- the bounds of an enclosure widened onto the dyadic grid of step `2 ^ -prec`, each at least one
full step beyond the bound computed, so a suite's numbers are short and no width is zero -/
def coarse (I : Itv) : Itv :=
  ⟨((⌊I.lo * 2 ^ prec⌋ - 1 : ℤ) : ℚ) / 2 ^ prec,
    ((⌈I.hi * 2 ^ prec⌉ + 1 : ℤ) : ℚ) / 2 ^ prec⟩

/-- each written bound lies at least one step `2 ^ -prec` outside the computed one -/
theorem coarse_margin (I : Itv) :
    (coarse I).lo + 1 / 2 ^ prec ≤ I.lo ∧ I.hi + 1 / 2 ^ prec ≤ (coarse I).hi := by
  have hs : (0 : ℚ) < 2 ^ prec := by positivity
  have hlo : I.lo - ((coarse I).lo + 1 / 2 ^ prec) =
      (I.lo * 2 ^ prec - ⌊I.lo * 2 ^ prec⌋) / 2 ^ prec := by
    rw [coarse]; field_simp; push_cast; ring
  have hhi : (coarse I).hi - (I.hi + 1 / 2 ^ prec) =
      (⌈I.hi * 2 ^ prec⌉ - I.hi * 2 ^ prec) / 2 ^ prec := by
    rw [coarse]; field_simp; push_cast; ring
  exact ⟨sub_nonneg.1 (hlo ▸ div_nonneg (by linarith [Int.floor_le (I.lo * 2 ^ prec)]) hs.le),
    sub_nonneg.1 (hhi ▸ div_nonneg (by linarith [Int.le_ceil (I.hi * 2 ^ prec)]) hs.le)⟩

/-- info: 'RunThePaper.Vectors.Encl.coarse_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coarse_margin

theorem coarse_contains {I : Itv} {x : ℝ} (h : I.ContainsReal some x) :
    (coarse I).ContainsReal some x := by
  have hs : (0 : ℚ) < 1 / 2 ^ prec := by positivity
  obtain ⟨hlo, hhi⟩ := coarse_margin I
  rw [containsReal_some_iff] at h ⊢
  exact ⟨le_trans (by exact_mod_cast (by linarith : (coarse I).lo ≤ I.lo)) h.1,
    le_trans h.2 (by exact_mod_cast (by linarith : I.hi ≤ (coarse I).hi))⟩

/-- info: 'RunThePaper.Vectors.Encl.coarse_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coarse_contains

theorem coarse_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) : Encloses (a.map coarse) x :=
  map_encloses (g := id) (fun _ _ => coarse_contains) ha

/-- info: 'RunThePaper.Vectors.Encl.coarse_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coarse_encloses

open GRPO

theorem groupMean_encloses {g : Nat} {r : Tensor Encl [g]} {rR : Tensor ℝ [g]}
    (h : ∀ i : Fin g, Encloses r[i] rR[i]) : Encloses (groupMean r) (groupMean rR) :=
  div_encloses (sum_encloses h) (natCast_encloses g)

/-- info: 'RunThePaper.Vectors.Encl.groupMean_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groupMean_encloses

theorem groupStd_encloses (sample : Bool) {g : Nat} {r : Tensor Encl [g]} {rR : Tensor ℝ [g]}
    (h : ∀ i : Fin g, Encloses r[i] rR[i]) : Encloses (groupStd sample r) (groupStd sample rR) :=
  have hd (i : Fin g) := sub_encloses (h i) (groupMean_encloses h)
  sqrt_encloses (div_encloses (sum_encloses (ofFn_encloses fun i => mul_encloses (hd i) (hd i)))
    (natCast_encloses _))

/-- info: 'RunThePaper.Vectors.Encl.groupStd_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groupStd_encloses

theorem advantage_encloses (v : Variants) {g : Nat} {r : Tensor Encl [g]} {rR : Tensor ℝ [g]}
    (h : ∀ i : Fin g, Encloses r[i] rR[i]) (i : Fin g) :
    Encloses (advantage v r i) (advantage v rR i) :=
  have hd := sub_encloses (h i) (groupMean_encloses h)
  ite_encloses _ (div_encloses hd (groupStd_encloses _ h)) hd

/-- info: 'RunThePaper.Vectors.Encl.advantage_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms advantage_encloses

/-- the ratio, the clipped surrogate and the KL estimate of one token, at every variant -/
theorem tokenTerm_encloses (v : Variants) {a b c d : Encl} {x y z w : ℝ} (ha : Encloses a x)
    (hb : Encloses b y) (hc : Encloses c z) (hd : Encloses d w) :
    Encloses (tokenTerm v a b c d) (tokenTerm v x y z w) := by
  have hr : Encloses (ratio a b) (ratio x y) := exp_encloses (sub_encloses ha hb)
  have hs : Encloses (surrogate v.clip (ratio a b) d) (surrogate v.clip (ratio x y) w) := by
    unfold surrogate
    rcases v.clip with _ | ε
    · exact mul_encloses hr hd
    · exact min_encloses (mul_encloses hr hd) (mul_encloses (min_encloses
        (add_encloses one_encloses (ratCast_encloses ε))
        (max_encloses (sub_encloses one_encloses (ratCast_encloses ε)) hr)) hd)
  unfold tokenTerm
  rcases v.kl with _ | β
  · exact hs
  · exact sub_encloses hs (mul_encloses (ratCast_encloses β)
      (sub_encloses (sub_encloses (exp_encloses (sub_encloses hc ha)) (sub_encloses hc ha))
        one_encloses))

/-- info: 'RunThePaper.Vectors.Encl.tokenTerm_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokenTerm_encloses

/-- the GRPO objective at every assignment: inputs whose entries enclose real inputs give a value
that encloses the objective over the reals -/
theorem grpoObjective_encloses (v : Variants) {g t : Nat}
    {logp logpOld logpRef mask : Tensor Encl [g, t]} {reward : Tensor Encl [g]}
    {logpR logpOldR logpRefR maskR : Tensor ℝ [g, t]} {rewardR : Tensor ℝ [g]}
    (hp : ∀ (i : Fin g) (j : Fin t), Encloses logp[(i, j)] logpR[(i, j)])
    (ho : ∀ (i : Fin g) (j : Fin t), Encloses logpOld[(i, j)] logpOldR[(i, j)])
    (hf : ∀ (i : Fin g) (j : Fin t), Encloses logpRef[(i, j)] logpRefR[(i, j)])
    (hr : ∀ i : Fin g, Encloses reward[i] rewardR[i])
    (hm : ∀ (i : Fin g) (j : Fin t), Encloses mask[(i, j)] maskR[(i, j)]) :
    Encloses (grpoObjective v logp logpOld logpRef reward mask).item
      (grpoObjective v logpR logpOldR logpRefR rewardR maskR).item := by
  unfold grpoObjective
  rw [Tensor.item_scalar, Tensor.item_scalar]
  refine div_encloses (sum_encloses (ofFn_encloses fun i => ?_)) (natCast_encloses g)
  have hs := sum_encloses (ofFn_encloses fun j => mul_encloses (hm i j)
    (tokenTerm_encloses v (hp i j) (ho i j) (hf i j) (advantage_encloses v hr i)))
  exact ite_encloses _ (div_encloses hs (sum_encloses (ofFn_encloses (hm i)))) hs

/-- info: 'RunThePaper.Vectors.Encl.grpoObjective_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grpoObjective_encloses

/-- what a tensor of the carrier claims about a tensor of reals: one shape, and every entry
enclosing the entry in its place -/
def DenseEncloses (a : Dense Encl) (x : Dense ℝ) : Prop :=
  a.shape = x.shape ∧ List.Forall₂ Encloses a.data.toList x.data.toList

theorem lookup_encloses {a : List (String × Dense Encl)} {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) (n : String) :
    Option.Rel DenseEncloses (a.lookup n) (x.lookup n) := by
  induction h with
  | nil => exact .none
  | cons hpq _ ih =>
    obtain ⟨hk, hd⟩ := hpq
    simp only [List.lookup, hk]
    split
    · exact .some hd
    · exact ih

/-- info: 'RunThePaper.Vectors.Encl.lookup_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup_encloses

theorem shape_eq {a : List (String × Dense Encl)} {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) (n : String) :
    (a.lookup n).map (·.shape) = (x.lookup n).map (·.shape) := by
  have hl := lookup_encloses h n
  revert hl
  cases a.lookup n <;> cases x.lookup n <;> intro hl <;> cases hl
  · rfl
  · rename_i hd
    simp [hd.1]

/-- info: 'RunThePaper.Vectors.Encl.shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shape_eq

/-- an entry read past the end is the carrier's default, which claims nothing -/
theorem getD_encloses {e : Array Encl} {y : Array ℝ} (h : List.Forall₂ Encloses e.toList y.toList)
    (k : Nat) : Encloses (e.getD k default) (y.getD k default) := by
  have hl : e.size = y.size := by simpa using h.length_eq
  unfold Array.getD
  by_cases hk : k < e.size
  · simp only [hk, hl ▸ hk, dite_true]
    simpa using (List.forall₂_iff_get.1 h).2 k (by simpa using hk) (by simpa [← hl] using hk)
  · simp only [hk, dite_false]
    trivial

/-- info: 'RunThePaper.Vectors.Encl.getD_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms getD_encloses

theorem entries_encloses {a : List (String × Dense Encl)} {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) (name : String)
    (shape : List Nat) {e : Array Encl} (he : entries a name shape = .ok e) :
    ∃ y, entries x name shape = .ok y ∧ List.Forall₂ Encloses e.toList y.toList := by
  have hl := lookup_encloses h name
  unfold entries at he ⊢
  revert hl he
  cases a.lookup name <;> cases x.lookup name <;> intro he hl <;> cases hl
  · cases he
  rename_i d y hd
  obtain ⟨hs, hf⟩ := hd
  have hn : d.data.size = y.data.size := by simpa using hf.length_eq
  dsimp only at he ⊢
  rw [← hs, ← hn]
  split_ifs at he ⊢
  cases he
  exact ⟨_, rfl, hf⟩

/-- info: 'RunThePaper.Vectors.Encl.entries_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entries_encloses

/-- the GRPO objective on one case, as the vectors evaluate it: where the enclosed evaluation
returns, the evaluation over the reals returns too, and the one encloses the other -/
theorem evalCase_encloses (opt : String → Option String) {a : List (String × Dense Encl)}
    {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) {d : Dense Encl}
    (hd : evalCase opt a = .ok d) : ∃ y, evalCase opt x = .ok y ∧ DenseEncloses d y := by
  unfold evalCase at hd ⊢
  rw [shape_eq h, shape_eq h] at hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  rw [hv]
  split at hd
  · rename_i g hg
    rw [hg]
    split at hd
    · rename_i t hl
      rw [hl]
      obtain ⟨p, hp, hd⟩ := bind_ok hd
      obtain ⟨po, hpo, hd⟩ := bind_ok hd
      obtain ⟨pr, hpr, hd⟩ := bind_ok hd
      obtain ⟨r, hr, hd⟩ := bind_ok hd
      obtain ⟨m, hm, hd⟩ := bind_ok hd
      obtain ⟨p', hp', fp⟩ := entries_encloses h _ _ hp
      obtain ⟨po', hpo', fpo⟩ := entries_encloses h _ _ hpo
      obtain ⟨pr', hpr', ff⟩ := entries_encloses h _ _ hpr
      obtain ⟨r', hr', fr⟩ := entries_encloses h _ _ hr
      obtain ⟨m', hm', fm⟩ := entries_encloses h _ _ hm
      simp only [bind, Except.bind, hp', hpo', hpr', hr', hm', pure, Except.pure] at hd ⊢
      cases hd
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
      exact grpoObjective_encloses v (matrix_encloses fun _ _ => getD_encloses fp _)
        (matrix_encloses fun _ _ => getD_encloses fpo _)
        (matrix_encloses fun _ _ => getD_encloses ff _)
        (ofFn_encloses fun _ => getD_encloses fr _) (matrix_encloses fun _ _ => getD_encloses fm _)
    · cases hd
  · cases hd

/-- info: 'RunThePaper.Vectors.Encl.evalCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalCase_encloses

/-! the shared helpers of the loss families -/

namespace Common

theorem entries_encloses {a : List (String × Dense Encl)} {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) (name : String)
    (shape : List Nat) {e : Array Encl} (he : Common.entries a name shape = .ok e) :
    ∃ y, Common.entries x name shape = .ok y ∧ List.Forall₂ Encloses e.toList y.toList := by
  have hl := lookup_encloses h name
  unfold Common.entries at he ⊢
  revert hl he
  cases a.lookup name <;> cases x.lookup name <;> intro he hl <;> cases hl
  · cases he
  rename_i d y hd
  obtain ⟨hs, hf⟩ := hd
  have hn : d.data.size = y.data.size := by simpa using hf.length_eq
  dsimp only at he ⊢
  rw [← hs, ← hn]
  split_ifs at he ⊢
  cases he
  exact ⟨_, rfl, hf⟩

/-- info: 'RunThePaper.Vectors.Encl.Common.entries_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entries_encloses

theorem vec_encloses {n : Nat} {e : Array Encl} {y : Array ℝ}
    (h : List.Forall₂ Encloses e.toList y.toList) (i : Fin n) :
    Encloses (Common.vec (n := n) e)[i] (Common.vec (n := n) y)[i] :=
  ofFn_encloses (fun i => getD_encloses h i.val) i

/-- info: 'RunThePaper.Vectors.Encl.Common.vec_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vec_encloses

theorem mat_encloses {m n : Nat} {e : Array Encl} {y : Array ℝ}
    (h : List.Forall₂ Encloses e.toList y.toList) (i : Fin m) (j : Fin n) :
    Encloses (Common.mat (m := m) (n := n) e)[(i, j)] (Common.mat (m := m) (n := n) y)[(i, j)] :=
  matrix_encloses (fun _ _ => getD_encloses h _) i j

/-- info: 'RunThePaper.Vectors.Encl.Common.mat_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mat_encloses

theorem mean_encloses {n : Nat} {a : Tensor Encl [n]} {x : Tensor ℝ [n]}
    (h : ∀ i : Fin n, Encloses a[i] x[i]) : Encloses (Common.mean a) (Common.mean x) :=
  div_encloses (sum_encloses h) (natCast_encloses n)

/-- info: 'RunThePaper.Vectors.Encl.Common.mean_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mean_encloses

theorem std_encloses (sample : Bool) {n : Nat} {a : Tensor Encl [n]} {x : Tensor ℝ [n]}
    (h : ∀ i : Fin n, Encloses a[i] x[i]) : Encloses (Common.std sample a) (Common.std sample x) :=
  have hd (i : Fin n) := sub_encloses (h i) (mean_encloses h)
  sqrt_encloses (div_encloses (sum_encloses (ofFn_encloses fun i => mul_encloses (hd i) (hd i)))
    (natCast_encloses _))

/-- info: 'RunThePaper.Vectors.Encl.Common.std_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms std_encloses

theorem perEntry_encloses {n : Nat} {f : Fin n → Encl} {g : Fin n → ℝ}
    (h : ∀ i, Encloses (f i) (g i)) : DenseEncloses (Common.perEntry f) (Common.perEntry g) := by
  refine ⟨rfl, ?_⟩
  simp only [Common.perEntry, Array.toList_ofFn]
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i _ _ => ?_⟩
  simpa using h _

/-- info: 'RunThePaper.Vectors.Encl.Common.perEntry_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perEntry_encloses

theorem perRow_encloses {m n : Nat} {f : Fin m → Fin n → Encl} {g : Fin m → Fin n → ℝ}
    (h : ∀ i j, Encloses (f i j) (g i j)) : DenseEncloses (Common.perRow f) (Common.perRow g) := by
  refine ⟨rfl, ?_⟩
  simp only [Common.perRow, Array.toList_flatten, Array.toList_ofFn, List.map_ofFn,
    Function.comp_def]
  exact List.rel_flatten (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
    simpa using List.forall₂_iff_get.2 ⟨by simp, fun j _ _ => by simpa using h _ _⟩⟩)

/-- info: 'RunThePaper.Vectors.Encl.Common.perRow_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perRow_encloses

end Common

/-! the DPO loss -/

theorem sigmoid_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) :
    Encloses (DPO.sigmoid a) (DPO.sigmoid x) :=
  div_encloses one_encloses (add_encloses one_encloses (exp_encloses (neg_encloses ha)))

/-- info: 'RunThePaper.Vectors.Encl.sigmoid_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sigmoid_encloses

/-- the margin and the loss of every pair, at every assignment: inputs whose entries enclose real
inputs give a loss that encloses the loss over the reals -/
theorem dpoLoss_encloses (v : DPO.Variants) {b : Nat} {pc pr rc rr : Tensor Encl [b]}
    {pcR prR rcR rrR : Tensor ℝ [b]} (h1 : ∀ i : Fin b, Encloses pc[i] pcR[i])
    (h2 : ∀ i : Fin b, Encloses pr[i] prR[i]) (h3 : ∀ i : Fin b, Encloses rc[i] rcR[i])
    (h4 : ∀ i : Fin b, Encloses rr[i] rrR[i]) (i : Fin b) :
    Encloses (DPO.dpoLoss v pc pr rc rr)[i] (DPO.dpoLoss v pcR prR rcR rrR)[i] := by
  refine ofFn_encloses (fun i => ?_) i
  have hd := sub_encloses (h1 i) (h2 i)
  have hh : Encloses (DPO.margin v.referenceFree pc[i] pr[i] rc[i] rr[i])
      (DPO.margin v.referenceFree pcR[i] prR[i] rcR[i] rrR[i]) :=
    ite_encloses _ hd (sub_encloses hd (sub_encloses (h3 i) (h4 i)))
  have hb := mul_encloses (ratCast_encloses v.beta) hh
  exact sub_encloses
    (mul_encloses (neg_encloses (sub_encloses one_encloses (ratCast_encloses v.smoothing)))
      (log_encloses (sigmoid_encloses hb)))
    (mul_encloses (ratCast_encloses v.smoothing) (log_encloses (sigmoid_encloses (neg_encloses hb))))

/-- info: 'RunThePaper.Vectors.Encl.dpoLoss_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dpoLoss_encloses

/-- the DPO loss on one case, as the vectors evaluate it: where the enclosed evaluation returns,
the evaluation over the reals returns too, and the one encloses the other -/
theorem dpoCase_encloses (opt : String → Option String) {a : List (String × Dense Encl)}
    {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) {d : Dense Encl}
    (hd : DPO.evalCase opt a = .ok d) : ∃ y, DPO.evalCase opt x = .ok y ∧ DenseEncloses d y := by
  unfold DPO.evalCase DPO.onCase at hd ⊢
  rw [shape_eq h] at hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  rw [hv]
  split at hd
  · rename_i b hb
    rw [hb]
    obtain ⟨pc, hpc, hd⟩ := bind_ok hd
    obtain ⟨pr, hpr, hd⟩ := bind_ok hd
    obtain ⟨rc, hrc, hd⟩ := bind_ok hd
    obtain ⟨rr, hrr, hd⟩ := bind_ok hd
    obtain ⟨pc', hpc', f1⟩ := Common.entries_encloses h _ _ hpc
    obtain ⟨pr', hpr', f2⟩ := Common.entries_encloses h _ _ hpr
    obtain ⟨rc', hrc', f3⟩ := Common.entries_encloses h _ _ hrc
    obtain ⟨rr', hrr', f4⟩ := Common.entries_encloses h _ _ hrr
    simp only [bind, Except.bind, hpc', hpr', hrc', hrr'] at hd ⊢
    cases hd
    exact ⟨_, rfl, Common.perEntry_encloses (dpoLoss_encloses v (Common.vec_encloses f1)
      (Common.vec_encloses f2) (Common.vec_encloses f3) (Common.vec_encloses f4))⟩
  · cases hd

/-- info: 'RunThePaper.Vectors.Encl.dpoCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dpoCase_encloses

/-! the PPO-clip objective -/

/-- the advantage as read, the surrogate and the value loss of every sample, at every assignment:
inputs whose entries enclose real inputs give a value that encloses the objective over the reals -/
theorem ppoObjective_encloses (v : PPO.Variants) {n : Nat} {a r vl vo rt : Tensor Encl [n]}
    {aR rR vlR voR rtR : Tensor ℝ [n]} (h1 : ∀ i : Fin n, Encloses a[i] aR[i])
    (h2 : ∀ i : Fin n, Encloses r[i] rR[i]) (h3 : ∀ i : Fin n, Encloses vl[i] vlR[i])
    (h4 : ∀ i : Fin n, Encloses vo[i] voR[i]) (h5 : ∀ i : Fin n, Encloses rt[i] rtR[i]) :
    Encloses (PPO.ppoObjective v a r vl vo rt).item (PPO.ppoObjective v aR rR vlR voR rtR).item := by
  unfold PPO.ppoObjective PPO.batchMean
  rw [Tensor.item_scalar, Tensor.item_scalar]
  refine Common.mean_encloses (ofFn_encloses fun i => ?_)
  have ha : Encloses (PPO.adv v.normAdv a i) (PPO.adv v.normAdv aR i) :=
    ite_encloses _ (div_encloses (sub_encloses (h1 i) (Common.mean_encloses h1))
      (add_encloses (Common.std_encloses true h1) (ratCast_encloses _))) (h1 i)
  have hc := min_encloses (add_encloses one_encloses (ratCast_encloses v.clip))
    (max_encloses (sub_encloses one_encloses (ratCast_encloses v.clip)) (h2 i))
  have he := sub_encloses (h3 i) (h5 i)
  have hd := sub_encloses (add_encloses (h4 i) (min_encloses (ratCast_encloses v.clip)
    (max_encloses (neg_encloses (ratCast_encloses v.clip)) (sub_encloses (h3 i) (h4 i))))) (h5 i)
  exact sub_encloses (min_encloses (mul_encloses (h2 i) ha) (mul_encloses hc ha))
    (mul_encloses (ratCast_encloses v.vfCoef)
      (ite_encloses _ (max_encloses (mul_encloses he he) (mul_encloses hd hd)) (mul_encloses he he)))

/-- info: 'RunThePaper.Vectors.Encl.ppoObjective_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ppoObjective_encloses

/-- the PPO-clip objective on one case, as the vectors evaluate it: where the enclosed evaluation
returns, the evaluation over the reals returns too, and the one encloses the other -/
theorem ppoCase_encloses (opt : String → Option String) {a : List (String × Dense Encl)}
    {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) {d : Dense Encl}
    (hd : PPO.evalCase opt a = .ok d) : ∃ y, PPO.evalCase opt x = .ok y ∧ DenseEncloses d y := by
  unfold PPO.evalCase PPO.onCase at hd ⊢
  rw [shape_eq h] at hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  rw [hv]
  split at hd
  · rename_i n hn
    rw [hn]
    obtain ⟨e1, he1, hd⟩ := bind_ok hd
    obtain ⟨e2, he2, hd⟩ := bind_ok hd
    obtain ⟨e3, he3, hd⟩ := bind_ok hd
    obtain ⟨e4, he4, hd⟩ := bind_ok hd
    obtain ⟨e5, he5, hd⟩ := bind_ok hd
    obtain ⟨e1', he1', f1⟩ := Common.entries_encloses h _ _ he1
    obtain ⟨e2', he2', f2⟩ := Common.entries_encloses h _ _ he2
    obtain ⟨e3', he3', f3⟩ := Common.entries_encloses h _ _ he3
    obtain ⟨e4', he4', f4⟩ := Common.entries_encloses h _ _ he4
    obtain ⟨e5', he5', f5⟩ := Common.entries_encloses h _ _ he5
    simp only [bind, Except.bind, he1', he2', he3', he4', he5'] at hd ⊢
    cases hd
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ppoObjective_encloses v (Common.vec_encloses f1) (Common.vec_encloses f2)
      (Common.vec_encloses f3) (Common.vec_encloses f4) (Common.vec_encloses f5)
  · cases hd

/-- info: 'RunThePaper.Vectors.Encl.ppoCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ppoCase_encloses

/-! the KL estimates -/

/-- a `k3` estimate, clamped or not: enclosed log probabilities give an enclosure of the estimate
over the reals -/
theorem k3_encloses (c : Bool) {a b : Encl} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (KL.k3 c a b) (KL.k3 c x y) := by
  have hd := sub_encloses hb ha
  have hc := min_encloses (ratCast_encloses 20) (max_encloses (ratCast_encloses (-20)) hd)
  exact ite_encloses c
    (min_encloses (ratCast_encloses 10) (max_encloses (ratCast_encloses (-10))
      (sub_encloses (sub_encloses (exp_encloses hc) hc) one_encloses)))
    (sub_encloses (sub_encloses (exp_encloses hd) hd) one_encloses)

/-- info: 'RunThePaper.Vectors.Encl.k3_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k3_encloses

/-- the estimate of every token, at every assignment: inputs whose entries enclose real inputs
give estimates that enclose the estimates over the reals -/
theorem klEstimate_encloses (v : KL.Variants) {g t : Nat} {lp lr : Tensor Encl [g, t]}
    {lpR lrR : Tensor ℝ [g, t]} (h1 : ∀ (i : Fin g) (j : Fin t), Encloses lp[(i, j)] lpR[(i, j)])
    (h2 : ∀ (i : Fin g) (j : Fin t), Encloses lr[(i, j)] lrR[(i, j)]) (i : Fin g) (j : Fin t) :
    Encloses (KL.klEstimate v lp lr)[(i, j)] (KL.klEstimate v lpR lrR)[(i, j)] := by
  refine matrix_encloses (fun i j => ?_) i j
  have hd := sub_encloses (h2 i j) (h1 i j)
  unfold KL.estimate
  split_ifs
  · exact sub_encloses (h1 i j) (h2 i j)
  · exact mul_encloses (ratCast_encloses _) (mul_encloses hd hd)
  · exact k3_encloses _ (h1 i j) (h2 i j)

/-- info: 'RunThePaper.Vectors.Encl.klEstimate_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms klEstimate_encloses

/-- the KL estimates on one case, as the vectors evaluate them: where the enclosed evaluation
returns, the evaluation over the reals returns too, and the one encloses the other -/
theorem klCase_encloses (opt : String → Option String) {a : List (String × Dense Encl)}
    {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) {d : Dense Encl}
    (hd : KL.evalCase opt a = .ok d) : ∃ y, KL.evalCase opt x = .ok y ∧ DenseEncloses d y := by
  unfold KL.evalCase KL.onCase at hd ⊢
  rw [shape_eq h] at hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  rw [hv]
  split at hd
  · rename_i g t hs
    rw [hs]
    obtain ⟨e1, he1, hd⟩ := bind_ok hd
    obtain ⟨e2, he2, hd⟩ := bind_ok hd
    obtain ⟨e1', he1', f1⟩ := Common.entries_encloses h _ _ he1
    obtain ⟨e2', he2', f2⟩ := Common.entries_encloses h _ _ he2
    simp only [bind, Except.bind, he1', he2'] at hd ⊢
    cases hd
    exact ⟨_, rfl, Common.perRow_encloses (klEstimate_encloses v (Common.mat_encloses f1)
      (Common.mat_encloses f2))⟩
  · cases hd

/-- info: 'RunThePaper.Vectors.Encl.klCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms klCase_encloses

/-! the cross-entropy with label smoothing -/

theorem softmax_encloses {n c : Nat} {z : Tensor Encl [n, c]} {zR : Tensor ℝ [n, c]}
    (h : ∀ (i : Fin n) (k : Fin c), Encloses z[(i, k)] zR[(i, k)]) (i : Fin n) (k : Fin c) :
    Encloses (CrossEntropy.softmax z i k) (CrossEntropy.softmax zR i k) :=
  div_encloses (exp_encloses (h i k)) (sum_encloses (ofFn_encloses fun j => exp_encloses (h i j)))

/-- info: 'RunThePaper.Vectors.Encl.softmax_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms softmax_encloses

/-- the smoothed label distribution, either spreading, at any `ε` -/
theorem smoothed_encloses (ε : ℚ) (others : Bool) {n c : Nat} {q : Tensor Encl [n, c]}
    {qR : Tensor ℝ [n, c]} (h : ∀ (i : Fin n) (k : Fin c), Encloses q[(i, k)] qR[(i, k)])
    (i : Fin n) (k : Fin c) :
    Encloses (CrossEntropy.smoothed ε others q i k) (CrossEntropy.smoothed ε others qR i k) :=
  add_encloses (mul_encloses (sub_encloses one_encloses (ratCast_encloses ε)) (h i k))
    (mul_encloses (ratCast_encloses ε) (ite_encloses others
      (div_encloses (sub_encloses one_encloses (h i k)) (natCast_encloses _))
      (div_encloses one_encloses (natCast_encloses _))))

/-- info: 'RunThePaper.Vectors.Encl.smoothed_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smoothed_encloses

/-- the loss of every row and its reduction, at every assignment: inputs whose entries enclose
real inputs give a loss that encloses the loss over the reals -/
theorem crossEntropy_encloses (v : CrossEntropy.Variants) {n c : Nat} {z q : Tensor Encl [n, c]}
    {zR qR : Tensor ℝ [n, c]} (h1 : ∀ (i : Fin n) (k : Fin c), Encloses z[(i, k)] zR[(i, k)])
    (h2 : ∀ (i : Fin n) (k : Fin c), Encloses q[(i, k)] qR[(i, k)]) :
    Encloses (CrossEntropy.crossEntropy v z q).item (CrossEntropy.crossEntropy v zR qR).item := by
  unfold CrossEntropy.crossEntropy CrossEntropy.reduce
  rw [Tensor.item_scalar, Tensor.item_scalar]
  have hr : ∀ i : Fin n, Encloses
      (Tensor.ofFn fun i => CrossEntropy.rowLoss v.smoothing v.others z q i)[i]
      (Tensor.ofFn fun i => CrossEntropy.rowLoss v.smoothing v.others zR qR i)[i] :=
    ofFn_encloses fun i => neg_encloses (sum_encloses (ofFn_encloses fun k =>
      mul_encloses (smoothed_encloses _ _ h2 i k) (log_encloses (softmax_encloses h1 i k))))
  exact ite_encloses _ (Common.mean_encloses hr) (sum_encloses hr)

/-- info: 'RunThePaper.Vectors.Encl.crossEntropy_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossEntropy_encloses

/-- the cross-entropy on one case, as the vectors evaluate it: where the enclosed evaluation
returns, the evaluation over the reals returns too, and the one encloses the other -/
theorem ceCase_encloses (opt : String → Option String) {a : List (String × Dense Encl)}
    {x : List (String × Dense ℝ)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ DenseEncloses p.2 q.2) a x) {d : Dense Encl}
    (hd : CrossEntropy.evalCase opt a = .ok d) :
    ∃ y, CrossEntropy.evalCase opt x = .ok y ∧ DenseEncloses d y := by
  unfold CrossEntropy.evalCase CrossEntropy.onCase at hd ⊢
  rw [shape_eq h] at hd
  obtain ⟨v, hv, hd⟩ := bind_ok hd
  rw [hv]
  split at hd
  · rename_i n c hs
    rw [hs]
    obtain ⟨e1, he1, hd⟩ := bind_ok hd
    obtain ⟨e2, he2, hd⟩ := bind_ok hd
    obtain ⟨e1', he1', f1⟩ := Common.entries_encloses h _ _ he1
    obtain ⟨e2', he2', f2⟩ := Common.entries_encloses h _ _ he2
    simp only [bind, Except.bind, he1', he2'] at hd ⊢
    cases hd
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact crossEntropy_encloses v (Common.mat_encloses f1) (Common.mat_encloses f2)
  · cases hd

/-- info: 'RunThePaper.Vectors.Encl.ceCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ceCase_encloses

end Encl

/-- a case's inputs at the enclosure carrier, every entry one point -/
def enclCase (c : Case) : List (String × Dense Encl) :=
  c.map fun (n, d) => (n, ⟨d.shape, d.data.map (fun q => some (point q))⟩)

/-- every entry of a case at the carrier encloses the same entry over the reals -/
theorem enclCase_encloses (c : Case) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ Encl.DenseEncloses p.2 q.2) (enclCase c) (realCase c) := by
  induction c with
  | nil => exact .nil
  | cons p c ih =>
    refine .cons ⟨rfl, rfl, ?_⟩ ih
    simp only [Array.toList_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact fun q _ => Encl.ratCast_encloses q

/-- info: 'RunThePaper.Vectors.enclCase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enclCase_encloses

/-- what a linked definition proves of its inputs: at every assignment, where the enclosed
evaluation of a case returns, the evaluation over the reals returns too, and the one encloses the
other; the hypothesis of `enclosedSuite_encloses` at every assignment -/
def Sound (i : Inputs) : Prop :=
  ∀ (a : List (String × String)) (c : Case) (d : Dense Encl),
    i.eval (List.lookup · a) (enclCase c) = .ok d →
      ∃ x, i.eval (List.lookup · a) (realCase c) = .ok x ∧ Encl.DenseEncloses d x

/-- the suite the enclosed engine writes: every value an enclosure widened onto the grid. A failed
evaluation refuses the suite, naming its case; a singular case whose value the definition does not
determine is the one case written with no output, and a drawn case without one refuses the suite -/
def enclosedSuite (i : Inputs) (assignment : List (String × String)) : Except String Suite := do
  let row (singular : Bool) : String × Case → Except String Row := fun (name, c) => do
    let d ← (i.eval (List.lookup · assignment) (enclCase c)).mapError (s!"{name}: " ++ ·)
    match d.data.mapM id with
    | some data =>
      return { inputs := c
               out := some ⟨d.shape, data.map fun I => ((Encl.coarse I).lo, (Encl.coarse I).hi)⟩ }
    | none =>
      if singular then return { inputs := c, out := none }
      throw s!"{name}: the definition determines no enclosure"
  let drawn ← ((labels i).take (cases i.grid).length).mapM (row false)
  return {
    assignment := assignment
    format := .exact
    engine := .lean_interval
    cases := drawn ++ (← i.singular.mapM (row true))
    grid := i.grid.name
    singular := i.singular.map (·.1)
    seed := i.grid.seed }

/-- what a suite writes, for a definition whose enclosed evaluation encloses its evaluation over
the reals: every output of every case lies between its bounds, on the real inputs of its case -/
theorem enclosedSuite_encloses {i : Inputs} {a : List (String × String)}
    (he : ∀ c d, i.eval (List.lookup · a) (enclCase c) = .ok d →
      ∃ x, i.eval (List.lookup · a) (realCase c) = .ok x ∧ Encl.DenseEncloses d x)
    {s : Suite} (hs : enclosedSuite i a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, i.eval (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList := by
  unfold enclosedSuite at hs
  obtain ⟨drawn, hdr, hs⟩ := bind_ok hs
  obtain ⟨sing, hsg, hs⟩ := bind_ok hs
  cases hs
  rcases List.mem_append.1 hr with hr | hr
  all_goals
    first
    | obtain ⟨⟨name, c⟩, -, hp⟩ := mem_mapM hdr hr
    | obtain ⟨⟨name, c⟩, -, hp⟩ := mem_mapM hsg hr
    obtain ⟨dE, hdE, hp⟩ := bind_ok hp
    cases hev : i.eval (List.lookup · a) (enclCase c) with
    | error => rw [hev] at hdE; cases hdE
    | ok dE' =>
      rw [hev] at hdE
      cases hdE
      obtain ⟨x, hx, hs, hf⟩ := he c dE hev
      split at hp
      · rename_i data hm
        cases hp
        cases hd
        refine ⟨x, hx, hs, ?_⟩
        rw [Array.mapM_eq_mapM_toList] at hm
        cases hl : dE.data.toList.mapM id with
        | none => simp [hl] at hm
        | some l =>
          simp only [hl, Option.map_eq_map, Option.map_some, Option.some.injEq] at hm
          subst hm
          rw [mapM_id hl, List.forall₂_map_left_iff] at hf
          simp only [Array.toList_map, List.forall₂_map_left_iff]
          refine hf.imp fun I y h => ?_
          exact (containsReal_some_iff _ _).1 (Encl.coarse_contains h)
      · split at hp
        · cases hp; cases hd
        · cases hp

/-- info: 'RunThePaper.Vectors.enclosedSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enclosedSuite_encloses

/-- the GRPO vectors are sound: the enclosed evaluation of every case encloses its evaluation over
the reals -/
theorem grpo_sound : Sound GRPO.vectors :=
  fun _ c _ h => Encl.evalCase_encloses _ (enclCase_encloses c) h

/-- info: 'RunThePaper.Vectors.grpo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grpo_sound

/-- the enclosure theorem for the GRPO objective: at every assignment, every output a suite of the
GRPO vectors writes lies between its bounds around `grpoObjective` over the reals, evaluated on the
case's inputs by the same `evalCase` the suite ran -/
theorem grpoSuite_encloses {a : List (String × String)} {s : Suite}
    (hs : enclosedSuite GRPO.vectors a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, GRPO.evalCase (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList :=
  enclosedSuite_encloses (grpo_sound a) hs hr hd

/-- info: 'RunThePaper.Vectors.grpoSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grpoSuite_encloses

/-- the DPO vectors are sound: the enclosed evaluation of every case encloses its evaluation over
the reals -/
theorem dpo_sound : Sound DPO.vectors :=
  fun _ c _ h => Encl.dpoCase_encloses _ (enclCase_encloses c) h

/-- info: 'RunThePaper.Vectors.dpo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dpo_sound

/-- the enclosure theorem for the DPO loss: at every assignment, every output a suite of the DPO
vectors writes lies between its bounds around `dpoLoss` over the reals, evaluated on the case's
inputs by the same `evalCase` the suite ran -/
theorem dpoSuite_encloses {a : List (String × String)} {s : Suite}
    (hs : enclosedSuite DPO.vectors a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, DPO.evalCase (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList :=
  enclosedSuite_encloses (dpo_sound a) hs hr hd

/-- info: 'RunThePaper.Vectors.dpoSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dpoSuite_encloses

/-- the PPO-clip vectors are sound: the enclosed evaluation of every case encloses its evaluation
over the reals -/
theorem ppo_sound : Sound PPO.vectors :=
  fun _ c _ h => Encl.ppoCase_encloses _ (enclCase_encloses c) h

/-- info: 'RunThePaper.Vectors.ppo_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ppo_sound

/-- the enclosure theorem for the PPO-clip objective: at every assignment, every output a suite of
the PPO-clip vectors writes lies between its bounds around `ppoObjective` over the reals, evaluated
on the case's inputs by the same `evalCase` the suite ran -/
theorem ppoSuite_encloses {a : List (String × String)} {s : Suite}
    (hs : enclosedSuite PPO.vectors a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, PPO.evalCase (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList :=
  enclosedSuite_encloses (ppo_sound a) hs hr hd

/-- info: 'RunThePaper.Vectors.ppoSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ppoSuite_encloses

/-- the KL estimator vectors are sound: the enclosed evaluation of every case encloses its
evaluation over the reals -/
theorem kl_sound : Sound KL.vectors :=
  fun _ c _ h => Encl.klCase_encloses _ (enclCase_encloses c) h

/-- info: 'RunThePaper.Vectors.kl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kl_sound

/-- the enclosure theorem for the KL estimates: at every assignment, every output a suite of the
KL estimator vectors writes lies between its bounds around `klEstimate` over the reals, evaluated
on the case's inputs by the same `evalCase` the suite ran -/
theorem klSuite_encloses {a : List (String × String)} {s : Suite}
    (hs : enclosedSuite KL.vectors a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, KL.evalCase (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList :=
  enclosedSuite_encloses (kl_sound a) hs hr hd

/-- info: 'RunThePaper.Vectors.klSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms klSuite_encloses

/-- the cross-entropy vectors are sound: the enclosed evaluation of every case encloses its
evaluation over the reals -/
theorem ce_sound : Sound CrossEntropy.vectors :=
  fun _ c _ h => Encl.ceCase_encloses _ (enclCase_encloses c) h

/-- info: 'RunThePaper.Vectors.ce_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ce_sound

/-- the enclosure theorem for the cross-entropy: at every assignment, every output a suite of the
cross-entropy vectors writes lies between its bounds around `crossEntropy` over the reals,
evaluated on the case's inputs by the same `evalCase` the suite ran -/
theorem ceSuite_encloses {a : List (String × String)} {s : Suite}
    (hs : enclosedSuite CrossEntropy.vectors a = .ok s) {r : Row} (hr : r ∈ s.cases)
    {d : Dense (ℚ × ℚ)} (hd : r.out = some d) :
    ∃ x, CrossEntropy.evalCase (List.lookup · a) (realCase r.inputs) = .ok x ∧ d.shape = x.shape ∧
      List.Forall₂ (fun (b : ℚ × ℚ) (y : ℝ) => (b.1 : ℝ) ≤ y ∧ y ≤ b.2) d.data.toList
        x.data.toList :=
  enclosedSuite_encloses (ce_sound a) hs hr hd

/-- info: 'RunThePaper.Vectors.ceSuite_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ceSuite_encloses

/-- the greatest width of the enclosures a suite writes, and zero when it writes none -/
def maxWidth (s : Suite) : ℚ :=
  s.cases.foldl (fun w r => r.out.elim w fun d =>
    d.data.foldl (fun w (lo, hi) => max w (hi - lo)) w) 0

end RunThePaper.Vectors
