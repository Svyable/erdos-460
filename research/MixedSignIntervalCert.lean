module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace Erdos460.MixedSignIntervalCert

/-!
# Erdős 460 mixed covariance — interval certificate soundness (REDUCTION)

**Status: REDUCTION.** This file does NOT prove Erdős 460 and does NOT
prove `R(n) → ∞`. It formalizes the soundness of the fixed-point
interval arithmetic used by `research/mixed-sign-interval-cert.c`,
which rigorously replays the numeric inputs of `MixedSignSmallP.md`
(#39): with scale `S = 2^60`, every computed quantity `x` is an
integer interval `[lo, hi]` with `lo ≤ S * x ≤ hi`, and every
operation rounds outward. The C program asserts, by exact integer
comparison, that the final assembly interval lies below `-0.0046`,
that the three rounded inputs of `mixed_neg_of_small_p`
(`row₂ ≤ 0.09219`, finite rows `≤ -0.08826`, tail `≥ 0.00854`) hold,
that the headline uniform row bounds for `p ∈ {3,5,7,11,13}` hold,
and that the five-prime crude assembly is positive (does not close).

What remains uncertified in Lean: the execution of the 10^6-step
recurrence itself (certified here only at the level of the rounding
rules, replayed in C with outward rounding at every step), and (until the core
certificate below) the #38 core bound `r_p ≤ -1/12` inherited by #39. `M_D < 0` is a
statement about the profinite model, not about Erdős 460 itself.
-/

/-- An integer interval at scale `S` contains `x` when
`lo ≤ S * x ≤ hi` (rationals, so floor/ceil rounding is exact). -/
def Mem (S : ℚ) (x : ℚ) (I : ℤ × ℤ) : Prop :=
  (I.1 : ℚ) ≤ S * x ∧ S * x ≤ (I.2 : ℚ)

/-- Interval addition is exact (no rounding). -/
theorem mem_add {S x y : ℚ} {I J : ℤ × ℤ}
    (hx : Mem S x I) (hy : Mem S y J) :
    Mem S (x + y) (I.1 + J.1, I.2 + J.2) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval subtraction is exact (no rounding). -/
theorem mem_sub {S x y : ℚ} {I J : ℤ × ℤ}
    (hx : Mem S x I) (hy : Mem S y J) :
    Mem S (x - y) (I.1 - J.2, I.2 - J.1) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval negation is exact. -/
theorem mem_neg {S x : ℚ} {I : ℤ × ℤ} (hx : Mem S x I) :
    Mem S (-x) (-I.2, -I.1) := by
  constructor <;> push_cast <;> linarith [hx.1, hx.2]

/-- Multiplication by an exact nonnegative rational `num / den`
with outward rounding: `lo' = ⌊lo * num / den⌋`,
`hi' = ⌈hi * num / den⌉`. This is the C `iv_mulrat` for
`num ≥ 0` (floor/ceil division by a positive integer). -/
theorem mem_mulRat {S x : ℚ} {I : ℤ × ℤ} {num den : ℕ}
    (hden : 0 < den) (hx : Mem S x I) :
    Mem S ((num : ℚ) / den * x)
      (⌊(I.1 * num : ℚ) / den⌋, ⌈(I.2 * num : ℚ) / den⌉) := by
  have hden' : (0 : ℚ) < den := by exact_mod_cast hden
  have hnum : (0 : ℚ) ≤ num := by positivity
  constructor
  · have h1 : ((⌊(I.1 * num : ℚ) / den⌋ : ℤ) : ℚ) ≤ (I.1 * num : ℚ) / den :=
      Int.floor_le _
    have h2 : (I.1 : ℚ) * num ≤ S * x * num :=
      mul_le_mul_of_nonneg_right hx.1 hnum
    have h3 : S * ((num : ℚ) / den * x) = (S * x * num) / den := by ring
    rw [h3]
    refine h1.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden'.le)
    linarith [h2]
  · have h1 : (I.2 * num : ℚ) / den ≤ ((⌈(I.2 * num : ℚ) / den⌉ : ℤ) : ℚ) :=
      Int.le_ceil _
    have h2 : S * x * num ≤ (I.2 : ℚ) * num :=
      mul_le_mul_of_nonneg_right hx.2 hnum
    have h3 : S * ((num : ℚ) / den * x) = (S * x * num) / den := by ring
    rw [h3]
    refine le_trans ?_ h1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden'.le)
    linarith [h2]

/-- Endpoint form: membership at scale `S > 0` is
`lo / S ≤ x ≤ hi / S`. At `S = 2^60` the C certificate's final
interval width is `5.6 * 10^-13`, against a margin of
`2.5 * 10^-5` below `-0.0046`. -/
theorem mem_bounds {S x : ℚ} {I : ℤ × ℤ} (hS : 0 < S) (hx : Mem S x I) :
    (I.1 : ℚ) / S ≤ x ∧ x ≤ (I.2 : ℚ) / S := by
  constructor
  · rw [div_le_iff₀ hS]; linarith [hx.1]
  · rw [le_div_iff₀ hS]; linarith [hx.2]

/-- The assembly the C certificate feeds: rigorous interval upper
ends for the three inputs of `mixed_neg_of_small_p` give
`M_D ≤ -0.0046 < 0` at the written-plus-interval-certificate level.
The three hypotheses are exactly what
`mixed-sign-interval-cert.c` asserts by exact integer comparison
against `S = 2^60`; the #38 core bound inside the tail input and
the recurrence execution remain outside Lean. -/
theorem mixed_neg_of_interval_inputs {row2 finite tail : ℚ}
    (hrow2 : row2 ≤ 9219 / 100000)
    (hfinite : finite ≤ -8826 / 100000)
    (htail : tail ≤ -854 / 100000) :
    row2 + finite + tail ≤ -46 / 10000 ∧ row2 + finite + tail < 0 := by
  constructor <;> linarith

/-! ## Core-bound interval certificate: reflected checker (REDUCTION)

`research/mixed-sign-core-interval-cert.c` replays the #38 core-bound
numeric inputs (`MixedSignCoreBound.md`) in the same fixed-point
interval arithmetic: enumerated expansion sum over the 4564 values
`s ≤ 200000`, `L ≤ 101` (bottom + prime-deficit sup), the
`s > 200000` grouped tail (exact integer sqrt bounds), the
`L > 101` grouped tail (using `a_{L-1} ≤ a_101`, no logarithm),
`parity_C(99)`, and the small-`D` crude check.  Certified upper
ends: `E_C ≤ 0.14437` (asserted `≤ 0.148`), `parity_C(99) ≤ -0.247`,
small-`D` crude core `≤ -0.12` for `6 ≤ D ≤ 100`, and the assembly
`parity_C(99) + E_C ≤ -1/12`.  The checker below is the reflected
Lean form of that assembly: a `Bool` check on the scaled integer
upper endpoints at `S = 2^60`, with a soundness theorem.  The
recurrence/enumeration execution itself remains in C (outward
rounding at every step, rounding rules proved above); it is not
replayed inside Lean.  `M_D` sign and Erdős 460 remain open. -/

/-- Nonnegative interval product with outward rescaling: the C
`iv_mul` restricted to the nonnegative quantities of the core
certificate (`c_s`, bottom/deficit upper bounds, tail factors). -/
theorem mem_mul_nonneg {S x y : ℚ} {I J : ℤ × ℤ} (hS : 0 < S)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : Mem S x I) (hy : Mem S y J) (hI : 0 ≤ I.1) (hJ : 0 ≤ J.1) :
    Mem S (x * y) (⌊(I.1 * J.1 : ℚ) / S⌋, ⌈(I.2 * J.2 : ℚ) / S⌉) := by
  have hI2 : (0 : ℚ) ≤ I.2 := le_trans (by exact_mod_cast hI)
    (le_trans hx.1 hx.2)
  have hJ2 : (0 : ℚ) ≤ J.2 := le_trans (by exact_mod_cast hJ)
    (le_trans hy.1 hy.2)
  constructor
  · refine (Int.floor_le _).trans ?_
    rw [div_le_iff₀ hS]
    calc (I.1 : ℚ) * J.1 ≤ (S * x) * (S * y) :=
          mul_le_mul hx.1 hy.1 (by exact_mod_cast hJ)
            (mul_nonneg hS.le hx0)
      _ = S * (x * y) * S := by ring
  · refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ hS]
    calc S * (x * y) * S = (S * x) * (S * y) := by ring
      _ ≤ (I.2 : ℚ) * J.2 :=
          mul_le_mul hx.2 hy.2 (mul_nonneg hS.le hy0) hI2

/-- Clamping to `[0, max 0 hi]` (the C `iv_up`) preserves the upper
bound: `max 0 x ≤ max 0 (hi / S)` at scale `S > 0`. -/
theorem max_zero_le_of_mem {S x : ℚ} {I : ℤ × ℤ} (hS : 0 < S)
    (hx : Mem S x I) : max 0 x ≤ max 0 ((I.2 : ℚ) / S) :=
  max_le_max le_rfl (mem_bounds hS hx).2

/-- The reflected assembly checker for the core certificate: scaled
integer upper endpoints at `S = 2^60` for `parity_C(99)`, the
`E_C` bound, and the small-`D` crude core maximum (`6 ≤ D ≤ 100`).
`mixed-sign-core-interval-cert.c` asserts exactly these integer
inequalities on its computed endpoints. -/
def coreCheck (parityHi ecHi smallHi : ℤ) : Bool :=
  decide (12 * (parityHi + ecHi) ≤ -(2 ^ 60)
    ∧ 100 * smallHi ≤ -12 * 2 ^ 60
    ∧ 1000 * parityHi ≤ -247 * 2 ^ 60
    ∧ 1000 * ecHi ≤ 148 * 2 ^ 60)

/-- Soundness of the reflected checker: interval membership of the
three quantities at scale `2^60` plus `coreCheck = true` gives the
core assembly `parity + ec ≤ -1/12` (large `D`), the small-`D`
bound, and the two rounded inputs. -/
theorem core_le_of_check {parity ec small : ℚ} {pI eI sI : ℤ × ℤ}
    (hp : Mem (2 ^ 60) parity pI) (he : Mem (2 ^ 60) ec eI)
    (hs : Mem (2 ^ 60) small sI)
    (hcheck : coreCheck pI.2 eI.2 sI.2 = true) :
    parity + ec ≤ -1 / 12 ∧ small ≤ -12 / 100
      ∧ parity ≤ -247 / 1000 ∧ ec ≤ 148 / 1000 := by
  have hS : (0 : ℚ) < 2 ^ 60 := by positivity
  have hb1 := (mem_bounds hS hp).2
  have hb2 := (mem_bounds hS he).2
  have hb3 := (mem_bounds hS hs).2
  simp only [coreCheck, decide_eq_true_eq] at hcheck
  obtain ⟨h1, h2, h3, h4⟩ := hcheck
  have h1' : (12 : ℚ) * (pI.2 + eI.2) ≤ -(2 ^ 60) := by exact_mod_cast h1
  have h2' : (100 : ℚ) * sI.2 ≤ -12 * 2 ^ 60 := by exact_mod_cast h2
  have h3' : (1000 : ℚ) * pI.2 ≤ -247 * 2 ^ 60 := by exact_mod_cast h3
  have h4' : (1000 : ℚ) * eI.2 ≤ 148 * 2 ^ 60 := by exact_mod_cast h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp at hb1 hb2 hb3 ⊢ <;> linarith

/-- Assembly from the rounded inputs alone (no scale): the parity
margin absorbs the certified `E_C` bound with room to spare. -/
theorem core_le_of_interval_inputs {parity ec : ℚ}
    (hparity : parity ≤ -247 / 1000) (hec : ec ≤ 148 / 1000) :
    parity + ec ≤ -1 / 12 := by linarith

/-- The exact small cases `D = 4, 5`: `core = -w_4`, `w_4 = a_4 / 4`,
`a_4 = (1 - 1/2)(1 - 1/3) = 1/3`, so `core = -1/12` exactly.  This
is why the interval small-`D` check only needs `6 ≤ D ≤ 100`. -/
theorem core_small_exact : -(((1 - 1 / 2 : ℚ) * (1 - 1 / 3)) / 4) = -1 / 12 := by
  norm_num


end Erdos460.MixedSignIntervalCert

#print axioms Erdos460.MixedSignIntervalCert.mem_add
#print axioms Erdos460.MixedSignIntervalCert.mem_sub
#print axioms Erdos460.MixedSignIntervalCert.mem_neg
#print axioms Erdos460.MixedSignIntervalCert.mem_mulRat
#print axioms Erdos460.MixedSignIntervalCert.mem_bounds
#print axioms Erdos460.MixedSignIntervalCert.mixed_neg_of_interval_inputs
#print axioms Erdos460.MixedSignIntervalCert.mem_mul_nonneg
#print axioms Erdos460.MixedSignIntervalCert.max_zero_le_of_mem
#print axioms Erdos460.MixedSignIntervalCert.core_le_of_check
#print axioms Erdos460.MixedSignIntervalCert.core_le_of_interval_inputs
#print axioms Erdos460.MixedSignIntervalCert.core_small_exact
