module
public import ErdosAverageCertificates.Analytic.SieveDimension
public import Mathlib.Tactic

@[expose] public section


/-!
# Reciprocal mass in logarithmic prime tails

This module bounds the local sieve mass of primes whose logarithms lie above
a geometric threshold.  It packages the endpoint conversion needed after the
first-stopped-prefix estimate in the beta-sieve argument.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- Primes `p ∈ [2,z)` satisfying the logarithmic tail condition
`a^r log z ≤ log p`. -/
noncomputable def logPrimeTail (z r : ℕ) (a : ℝ) : Finset ℕ :=
  (dimensionPrimeRange 2 z).filter fun p ↦
    a ^ r * Real.log (z : ℝ) ≤ Real.log (p : ℝ)

@[simp]
theorem mem_logPrimeTail {z r p : ℕ} {a : ℝ} :
    p ∈ logPrimeTail z r a ↔
      p.Prime ∧ 2 ≤ p ∧ p < z ∧
        a ^ r * Real.log (z : ℝ) ≤ Real.log (p : ℝ) := by
  simp only [logPrimeTail, Finset.mem_filter, mem_dimensionPrimeRange]
  aesop

/-- The reciprocal local mass of a geometric logarithmic prime tail grows at
most linearly in its depth `r`. -/
theorem sum_nu_div_logPrimeTail_le (ν : ℕ → ℕ) {z r : ℕ} {a : ℝ}
    (hz : 2 ≤ z) (ha : 0 < a) (ha1 : a ≤ 1)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, ν p ≤ 2) :
    (∑ p ∈ logPrimeTail z r a, (ν p : ℝ) / (p : ℝ)) ≤
      2 * (-(r : ℝ) * Real.log a +
        2 * primeReciprocalErrorConstant + 1 / 2) := by
  classical
  let T := logPrimeTail z r a
  have hlogA : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
  have htarget0 : 0 ≤
      2 * (-(r : ℝ) * Real.log a +
        2 * primeReciprocalErrorConstant + 1 / 2) := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hE := primeReciprocalErrorConstant_nonneg
    nlinarith
  by_cases hT : T.Nonempty
  · let w := T.min' hT
    have hwT : w ∈ T := Finset.min'_mem T hT
    have hwData := mem_logPrimeTail.mp hwT
    have hw2 : 2 ≤ w := hwData.2.1
    have hwz : w ≤ z := hwData.2.2.1.le
    have hsubset : T ⊆ dimensionPrimeRange w z := by
      intro p hpT
      have hpData := mem_logPrimeTail.mp hpT
      exact mem_dimensionPrimeRange.mpr
        ⟨hpData.1, Finset.min'_le T p hpT, hpData.2.2.1⟩
    have hνtwo' : ∀ p ∈ dimensionPrimeRange w z, ν p ≤ 2 := by
      intro p hp
      have hpData := mem_dimensionPrimeRange.mp hp
      apply hνtwo p
      exact mem_dimensionPrimeRange.mpr
        ⟨hpData.1, hw2.trans hpData.2.1, hpData.2.2⟩
    have hsumSubset :
        (∑ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ dimensionPrimeRange w z, (ν p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p _ _
      positivity
    have hdim := sum_nu_div_prime_le_loglog ν hw2 hwz hνtwo'
    have hzlog : 0 < Real.log (z : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hwlog : 0 < Real.log (w : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < w by omega))
    have hapow : 0 < a ^ r := pow_pos ha r
    have hlogThreshold :
        Real.log (a ^ r * Real.log (z : ℝ)) ≤
          Real.log (Real.log (w : ℝ)) :=
      Real.log_le_log (mul_pos hapow hzlog) hwData.2.2.2
    have hlogThreshold' :
        (r : ℝ) * Real.log a + Real.log (Real.log (z : ℝ)) ≤
          Real.log (Real.log (w : ℝ)) := by
      rw [Real.log_mul hapow.ne' hzlog.ne', Real.log_pow] at hlogThreshold
      exact hlogThreshold
    change (∑ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤ _
    calc
      (∑ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ dimensionPrimeRange w z,
            (ν p : ℝ) / (p : ℝ) := hsumSubset
      _ ≤ 2 * (Real.log (Real.log (z : ℝ)) -
          Real.log (Real.log (w : ℝ)) +
            2 * primeReciprocalErrorConstant + 1 / 2) := hdim
      _ ≤ 2 * (-(r : ℝ) * Real.log a +
          2 * primeReciprocalErrorConstant + 1 / 2) := by
        nlinarith
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have hsumzero :
        (∑ p ∈ logPrimeTail z r a, (ν p : ℝ) / (p : ℝ)) = 0 := by
      change (∑ p ∈ T, (ν p : ℝ) / (p : ℝ)) = 0
      rw [hTempty]
      simp
    rw [hsumzero]
    exact htarget0

end

end ErdosAverageCertificates
