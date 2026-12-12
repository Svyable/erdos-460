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
rules, replayed in C with outward rounding at every step), and the
#38 core bound `r_p ≤ -1/12` inherited by #39. `M_D < 0` is a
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
    push_cast; linarith [h2]
  · have h1 : (I.2 * num : ℚ) / den ≤ ((⌈(I.2 * num : ℚ) / den⌉ : ℤ) : ℚ) :=
      Int.le_ceil _
    have h2 : S * x * num ≤ (I.2 : ℚ) * num :=
      mul_le_mul_of_nonneg_right hx.2 hnum
    have h3 : S * ((num : ℚ) / den * x) = (S * x * num) / den := by ring
    rw [h3]
    refine (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden'.le)
      push_cast; linarith [h2]).trans h1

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

end Erdos460.MixedSignIntervalCert

#print axioms Erdos460.MixedSignIntervalCert.mem_add
#print axioms Erdos460.MixedSignIntervalCert.mem_sub
#print axioms Erdos460.MixedSignIntervalCert.mem_neg
#print axioms Erdos460.MixedSignIntervalCert.mem_mulRat
#print axioms Erdos460.MixedSignIntervalCert.mem_bounds
#print axioms Erdos460.MixedSignIntervalCert.mixed_neg_of_interval_inputs
