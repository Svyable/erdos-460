module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Explicit Poisson-tail bounds

Rosser and beta-sieve weights lead to tails of exponential series.  This
module supplies a generic geometric majorant, independently of any sieve
definitions.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- The `n`th term of the real exponential series. -/
noncomputable def poissonTerm (x : ℝ) (n : ℕ) : ℝ :=
  x ^ n / (Nat.factorial n : ℝ)

/-- The exponential-series tail starting at degree `K`. -/
noncomputable def poissonTail (x : ℝ) (K : ℕ) : ℝ :=
  ∑' j : ℕ, poissonTerm x (K + j)

/-- A finite prefix of the tail, useful before passage to an infinite sum. -/
noncomputable def poissonTailPrefix (x : ℝ) (K L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, poissonTerm x (K + j)

theorem poissonTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ poissonTerm x n := by
  unfold poissonTerm
  positivity

theorem summable_poissonTail (x : ℝ) (K : ℕ) :
    Summable (fun j : ℕ ↦ poissonTerm x (K + j)) := by
  simpa only [poissonTerm, Nat.add_comm] using
    (summable_nat_add_iff K).2 (Real.summable_pow_div_factorial x)

/-- Each shifted factorial term is bounded by a geometric progression with
ratio `x/(K+1)`. -/
theorem poissonTerm_add_le_geometric {x : ℝ} {K j : ℕ} (hx : 0 ≤ x) :
    poissonTerm x (K + j) ≤
      poissonTerm x K * (x / (K + 1 : ℕ)) ^ j := by
  have hfacNat : K.factorial * (K + 1) ^ j ≤ (K + j).factorial :=
    Nat.factorial_mul_pow_le_factorial
  have hfac :
      (K.factorial : ℝ) * ((K + 1 : ℕ) : ℝ) ^ j ≤
        ((K + j).factorial : ℝ) := by
    exact_mod_cast hfacNat
  have hden0 : 0 < (K.factorial : ℝ) * ((K + 1 : ℕ) : ℝ) ^ j := by
    positivity
  have hnum : 0 ≤ x ^ (K + j) := pow_nonneg hx _
  unfold poissonTerm
  calc
    x ^ (K + j) / ((K + j).factorial : ℝ) ≤
        x ^ (K + j) /
          ((K.factorial : ℝ) * ((K + 1 : ℕ) : ℝ) ^ j) := by
      exact div_le_div_of_nonneg_left hnum hden0 hfac
    _ = (x ^ K / (K.factorial : ℝ)) *
        (x / ((K + 1 : ℕ) : ℝ)) ^ j := by
      rw [pow_add, div_pow]
      field_simp

/-- Exact geometric majorant for a Poisson tail. -/
theorem poissonTail_le_geometric {x : ℝ} {K : ℕ}
    (hx : 0 ≤ x) (hsmall : x < K + 1) :
    poissonTail x K ≤
      poissonTerm x K / (1 - x / (K + 1 : ℕ)) := by
  have hK : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hsmall' : x < ((K + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsmall
  have hr0 : 0 ≤ x / ((K + 1 : ℕ) : ℝ) := div_nonneg hx hK.le
  have hr1 : x / ((K + 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hK).2 hsmall'
  have hrnorm : ‖x / ((K + 1 : ℕ) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hsumRight : Summable (fun j : ℕ ↦
      poissonTerm x K * (x / ((K + 1 : ℕ) : ℝ)) ^ j) :=
    (summable_geometric_of_norm_lt_one hrnorm).mul_left _
  unfold poissonTail
  calc
    (∑' j : ℕ, poissonTerm x (K + j)) ≤
        ∑' j : ℕ, poissonTerm x K *
          (x / ((K + 1 : ℕ) : ℝ)) ^ j := by
      exact (summable_poissonTail x K).tsum_le_tsum
        (fun j ↦ poissonTerm_add_le_geometric hx) hsumRight
    _ = poissonTerm x K *
        (1 - x / ((K + 1 : ℕ) : ℝ))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hrnorm]
    _ = poissonTerm x K /
        (1 - x / ((K + 1 : ℕ) : ℝ)) := by
      simp only [div_eq_mul_inv]

/-- The finite prefix is dominated by the full nonnegative tail. -/
theorem poissonTailPrefix_le_tail {x : ℝ} (hx : 0 ≤ x) (K L : ℕ) :
    poissonTailPrefix x K L ≤ poissonTail x K := by
  unfold poissonTailPrefix poissonTail
  exact (summable_poissonTail x K).sum_le_tsum (Finset.range L)
    (fun j _hj ↦ poissonTerm_nonneg hx (K + j))

/-- A particularly convenient form: if the first ratio is at most one half,
the whole tail is at most twice its first term. -/
theorem poissonTail_le_two_mul_term {x : ℝ} {K : ℕ}
    (hx : 0 ≤ x) (hhalf : 2 * x ≤ K + 1) :
    poissonTail x K ≤ 2 * poissonTerm x K := by
  have hK : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hhalf' : 2 * x ≤ ((K + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hhalf
  have hsmall : x < (K : ℝ) + 1 := by
    have : x < ((K + 1 : ℕ) : ℝ) := by linarith
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have htail := poissonTail_le_geometric hx hsmall
  have hrhalf : x / ((K + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hK]
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ 1 - x / ((K + 1 : ℕ) : ℝ) := by
    linarith
  have hdenPos : 0 < 1 - x / ((K + 1 : ℕ) : ℝ) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hden
  have hterm := poissonTerm_nonneg hx K
  calc
    poissonTail x K ≤
        poissonTerm x K / (1 - x / ((K + 1 : ℕ) : ℝ)) := htail
    _ ≤ 2 * poissonTerm x K := by
      rw [div_le_iff₀ hdenPos]
      nlinarith

/-- Finite-prefix version of `poissonTail_le_two_mul_term`. -/
theorem poissonTailPrefix_le_two_mul_term {x : ℝ} {K L : ℕ}
    (hx : 0 ≤ x) (hhalf : 2 * x ≤ K + 1) :
    poissonTailPrefix x K L ≤ 2 * poissonTerm x K :=
  (poissonTailPrefix_le_tail hx K L).trans
    (poissonTail_le_two_mul_term hx hhalf)

/-- Stirling's lower bound turns the first Poisson term into the standard
`(e*x/K)^K` majorant. -/
theorem poissonTerm_le_stirling {x : ℝ} {K : ℕ}
    (hx : 0 ≤ x) (hK : 1 ≤ K) :
    poissonTerm x K ≤ (Real.exp 1 * x / K) ^ K := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have harg : (1 : ℝ) ≤ 2 * Real.pi * K := by
    nlinarith [Real.pi_gt_three]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * K) :=
    Real.one_le_sqrt.mpr harg
  have hbase : 0 ≤ ((K : ℝ) / Real.exp 1) ^ K := by positivity
  have hmul : ((K : ℝ) / Real.exp 1) ^ K ≤
      Real.sqrt (2 * Real.pi * K) * ((K : ℝ) / Real.exp 1) ^ K := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) hbase]
  have hfac : ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) :=
    hmul.trans (Stirling.le_factorial_stirling K)
  have hbasepos : 0 < ((K : ℝ) / Real.exp 1) ^ K := by positivity
  unfold poissonTerm
  calc
    x ^ K / (K.factorial : ℝ) ≤
        x ^ K / (((K : ℝ) / Real.exp 1) ^ K) := by
      exact div_le_div_of_nonneg_left (pow_nonneg hx _) hbasepos hfac
    _ = (Real.exp 1 * x / K) ^ K := by
      rw [← div_pow]
      congr 1
      field_simp

/-- Explicit super-exponential tail bound used in the Rosser-weight error
analysis. -/
theorem poissonTail_le_two_mul_stirling {x : ℝ} {K : ℕ}
    (hx : 0 ≤ x) (hK : 1 ≤ K) (hhalf : 2 * x ≤ K + 1) :
    poissonTail x K ≤ 2 * (Real.exp 1 * x / K) ^ K :=
  (poissonTail_le_two_mul_term hx hhalf).trans
    (mul_le_mul_of_nonneg_left (poissonTerm_le_stirling hx hK) (by norm_num))

/-- Finite-prefix version of the explicit Stirling bound. -/
theorem poissonTailPrefix_le_two_mul_stirling {x : ℝ} {K L : ℕ}
    (hx : 0 ≤ x) (hK : 1 ≤ K) (hhalf : 2 * x ≤ K + 1) :
    poissonTailPrefix x K L ≤ 2 * (Real.exp 1 * x / K) ^ K :=
  (poissonTailPrefix_le_tail hx K L).trans
    (poissonTail_le_two_mul_stirling hx hK hhalf)

end

end ErdosAverageCertificates
