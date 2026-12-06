module
public import ErdosAverageCertificates.Certificates.PartialSummation
public import PrimeNumberTheoremAnd.IEANTN.Mertens

@[expose] public section


/-!
# Mertens bridges

The proved `PrimeNumberTheoremAnd` dependency states Mertens' theorems using
a real cutoff and `Nat.floor`.  This module converts those results to the
project's canonical natural finite sets without changing endpoints.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- Real prime-reciprocal sum over exactly the primes `p ≤ N`. -/
noncomputable def primeReciprocalSum (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, 1 / (p : ℝ)

/-- Mertens' finite prime product over exactly the primes `p ≤ N`. -/
noncomputable def primeMertensProduct (N : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo N, (1 - 1 / (p : ℝ))

theorem primeReciprocalSum_eq_library (N : ℕ) :
    primeReciprocalSum N =
      ∑ p ∈ Finset.Ioc 0 N with p.Prime, (1 : ℝ) / p := by
  classical
  apply Finset.sum_congr
  · ext p
    simp only [mem_primesUpTo, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hpN⟩
      exact ⟨⟨hp.pos, hpN⟩, hp⟩
    · rintro ⟨⟨_hp0, hpN⟩, hp⟩
      exact ⟨hp, hpN⟩
  · intro p _
    rfl

theorem primeMertensProduct_eq_library (N : ℕ) :
    primeMertensProduct N =
      ∏ p ∈ Finset.Ioc 0 N with p.Prime, (1 - (1 : ℝ) / p) := by
  classical
  apply Finset.prod_congr
  · ext p
    simp only [mem_primesUpTo, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hpN⟩
      exact ⟨⟨hp.pos, hpN⟩, hp⟩
    · rintro ⟨⟨_hp0, hpN⟩, hp⟩
      exact ⟨hp, hpN⟩
  · intro p _
    rfl

/-- Weak prime-harmonic Mertens theorem with the paper's natural endpoints. -/
theorem primeReciprocalSum_loglog_bounded :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |primeReciprocalSum N - Real.log (Real.log (N : ℝ))| ≤ C := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun N hN ↦ ?_⟩
  have h := hC (N : ℝ) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h
  rwa [primeReciprocalSum_eq_library]

/-- Exact second-Mertens decomposition, retaining the proved error term. -/
theorem primeReciprocalSum_eq_loglog_add_error (N : ℕ) :
    primeReciprocalSum N =
      Real.log (Real.log (N : ℝ)) +
        Mertens.M +
          Mertens.E₂p (N : ℝ) := by
  rw [primeReciprocalSum_eq_library]
  simpa only [Nat.floor_natCast] using Mertens.sum_prime_div_eq (N : ℝ)

/-- Explicit second-Mertens error bound at natural cutoffs. -/
theorem abs_primeReciprocal_error_le {N : ℕ} (hN : 2 ≤ N) :
    |Mertens.E₂p (N : ℝ)| ≤
      (Real.log 4 + 6 + Mertens.E₁) /
        Real.log (N : ℝ) := by
  exact Mertens.E₂p.abs_le (by exact_mod_cast hN)

/-- Exact third-Mertens decomposition at natural cutoffs. -/
theorem primeMertensProduct_eq_exp_error {N : ℕ} (hN : 2 ≤ N) :
    primeMertensProduct N =
      Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (Mertens.E₃ (N : ℝ)) /
        Real.log (N : ℝ) := by
  rw [primeMertensProduct_eq_library]
  have h := Mertens.prod_one_minus_div_prime_eq
    (x := (N : ℝ)) (by exact_mod_cast (show 1 < N by omega))
  simpa using h

/-- A global constant controlling the explicit third-Mertens error. -/
noncomputable def thirdMertensErrorConstant : ℝ :=
  Classical.choose Mertens.E₃.abs_le

theorem thirdMertensErrorConstant_spec {x : ℝ} (hx : 2 ≤ x) :
    |Mertens.E₃ x| ≤
      thirdMertensErrorConstant / Real.log x :=
  Classical.choose_spec Mertens.E₃.abs_le x hx

theorem thirdMertensErrorConstant_nonneg : 0 ≤ thirdMertensErrorConstant := by
  have h := thirdMertensErrorConstant_spec (x := 2) (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  have hneg' : thirdMertensErrorConstant < 0 := lt_of_not_ge hneg
  have : thirdMertensErrorConstant / Real.log 2 < 0 := div_neg_of_neg_of_pos hneg' hlog
  exact (not_lt_of_ge (abs_nonneg _)) (lt_of_le_of_lt h this)

/-- Explicit uniform upper Mertens-product constant. -/
noncomputable def primeProductUpperConstant : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) *
    Real.exp (thirdMertensErrorConstant / Real.log 2)

/-- Explicit uniform lower Mertens-product constant. -/
noncomputable def primeProductLowerConstant : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) *
    Real.exp (-(thirdMertensErrorConstant / Real.log 2))

theorem primeProductUpperConstant_pos : 0 < primeProductUpperConstant := by
  simp only [primeProductUpperConstant]
  positivity

theorem primeProductLowerConstant_pos : 0 < primeProductLowerConstant := by
  simp only [primeProductLowerConstant]
  positivity

theorem abs_thirdMertensError_le_constant {N : ℕ} (hN : 2 ≤ N) :
    |Mertens.E₃ (N : ℝ)| ≤
      thirdMertensErrorConstant / Real.log 2 := by
  have hbase := thirdMertensErrorConstant_spec (x := (N : ℝ))
    (by exact_mod_cast hN)
  have hC := thirdMertensErrorConstant_nonneg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    |Mertens.E₃ (N : ℝ)| ≤
        thirdMertensErrorConstant / Real.log (N : ℝ) := hbase
    _ ≤ thirdMertensErrorConstant / Real.log 2 := by
      exact div_le_div_of_nonneg_left hC hlog2
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- Uniform upper product bound `V(N) ≤ C/log N`, with an explicit constant. -/
theorem primeMertensProduct_le {N : ℕ} (hN : 2 ≤ N) :
    primeMertensProduct N ≤
      primeProductUpperConstant / Real.log (N : ℝ) := by
  rw [primeMertensProduct_eq_exp_error hN, primeProductUpperConstant]
  have herr := abs_thirdMertensError_le_constant hN
  have he : Mertens.E₃ (N : ℝ) ≤
      thirdMertensErrorConstant / Real.log 2 :=
    (le_abs_self _).trans herr
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)) hlog.le

/-- Uniform lower product bound `c/log N ≤ V(N)`, with an explicit positive constant. -/
theorem primeMertensProduct_lower {N : ℕ} (hN : 2 ≤ N) :
    primeProductLowerConstant / Real.log (N : ℝ) ≤
      primeMertensProduct N := by
  rw [primeMertensProduct_eq_exp_error hN, primeProductLowerConstant]
  have herr := abs_thirdMertensError_le_constant hN
  have he : -(thirdMertensErrorConstant / Real.log 2) ≤
      Mertens.E₃ (N : ℝ) := by
    exact (neg_le_of_abs_le herr)
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)) hlog.le

end ErdosAverageCertificates
