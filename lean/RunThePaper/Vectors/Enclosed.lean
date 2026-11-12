import FloatLib.Numerics.Enclosure.Interval.ElementaryProof
import FloatLib.Numerics.Enclosure.Interval.OperationsProof
import FloatLib.Numerics.Enclosure.Interval.Hyperbolic
import RunThePaper.Vectors.Exact

/-!
# The enclosed engine

Evaluation under enclosures. A value is a pair of rational bounds the real value lies between, or
nothing where the engine has no bounds to give: a logarithm of a range that reaches zero, a
division by a range that crosses zero, a function the engine does not evaluate. `exp`, `log` and
`sqrt` are enclosed at the degree and the precision stated here, so the bounds of a
transcendental are rationals and nothing is rounded to a float.

Every bound a suite writes is widened one step outward onto a dyadic grid, so a width is never
zero and a number is never long. `Encloses` is the relational specification, one theorem per
operation beside it; the enclosure arithmetic and its soundness are the enclosure library's, this
file only carries them through the carrier.
-/

open FloatLib.Numerics.Interval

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

/-- the exponent of the dyadic grid the engine takes a square root on and widens a suite's bounds
onto: a step of `2 ^ -32` -/
def prec : Nat := 32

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
  sqrt a := a.bind (fun I => sqrtBounds? I prec)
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

/-- the bounds of an enclosure widened onto the dyadic grid of step `2 ^ -prec`, each one step
strictly outward, so a suite's numbers are short and no width is zero -/
def coarse (I : Itv) : Itv :=
  ⟨((⌈I.lo * 2 ^ prec⌉ - 1 : ℤ) : ℚ) / 2 ^ prec,
    ((⌊I.hi * 2 ^ prec⌋ + 1 : ℤ) : ℚ) / 2 ^ prec⟩

theorem coarse_contains {I : Itv} {x : ℝ} (h : I.ContainsReal some x) :
    (coarse I).ContainsReal some x := by
  have hs : (0 : ℚ) < 2 ^ prec := by positivity
  rw [containsReal_some_iff] at h ⊢
  have hlo : (coarse I).lo ≤ I.lo := by
    rw [coarse, div_le_iff₀ hs]
    push_cast
    linarith [Int.ceil_lt_add_one (I.lo * 2 ^ prec)]
  have hhi : I.hi ≤ (coarse I).hi := by
    rw [coarse, le_div_iff₀ hs]
    push_cast
    linarith [Int.lt_floor_add_one (I.hi * 2 ^ prec)]
  exact ⟨le_trans (by exact_mod_cast hlo) h.1, le_trans h.2 (by exact_mod_cast hhi)⟩

/-- info: 'RunThePaper.Vectors.Encl.coarse_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coarse_contains

theorem coarse_encloses {a : Encl} {x : ℝ} (ha : Encloses a x) : Encloses (a.map coarse) x :=
  map_encloses (g := id) (fun _ _ => coarse_contains) ha

/-- info: 'RunThePaper.Vectors.Encl.coarse_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coarse_encloses

end Encl

/-- a case's inputs at the enclosure carrier, every entry one point -/
def enclCase (c : Case) : List (String × Dense Encl) :=
  c.map fun (n, d) => (n, ⟨d.shape, d.data.map (fun q => some (point q))⟩)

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

/-- the greatest width of the enclosures a suite writes, and zero when it writes none -/
def maxWidth (s : Suite) : ℚ :=
  s.cases.foldl (fun w r => r.out.elim w fun d =>
    d.data.foldl (fun w (lo, hi) => max w (hi - lo)) w) 0

end RunThePaper.Vectors
