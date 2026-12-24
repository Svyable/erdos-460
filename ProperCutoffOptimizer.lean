/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import ProperMeanTailCap
@[expose] public section

open scoped BigOperators

namespace Erdos460.CutoffOptimizer

/-- Cost for a prime-owner row of normalized mass x with an integer cutoff L. -/
noncomputable def chargeCost (x : ℝ) (p L : ℕ) : ℝ :=
  1 / (L : ℝ) + x * ∑ d ∈ Finset.Ico p L, 1 / (d : ℝ)

/-- The sign of this discrete derivative changes at the reciprocal row density. -/
theorem chargeCost_step (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L) :
    chargeCost x p (L+1) - chargeCost x p L =
      (x - 1 / ((L : ℝ) + 1)) / (L : ℝ) := by
  have hL : 0 < L := hp.trans_le h
  have hs : Finset.Ico p (L+1) = insert L (Finset.Ico p L) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  unfold chargeCost
  rw [hs, Finset.sum_insert (by simp)]
  push_cast
  have hn : (L : ℝ) ≠ 0 := by positivity
  have hn' : (L : ℝ)+1 ≠ 0 := by positivity
  field_simp [hn, hn']
  ring

theorem chargeCost_step_le (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L)
    (hx : x * ((L : ℝ)+1) ≤ 1) :
    chargeCost x p (L+1) ≤ chargeCost x p L := by
  have ht : 0 < (L : ℝ)+1 := by positivity
  have hr : x ≤ 1 / ((L : ℝ)+1) := (le_div_iff₀ ht).2 hx
  have hd := chargeCost_step x hp h
  have hn : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hs : (x - 1/((L : ℝ)+1)) / (L : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hn
  linarith only [hd,hs]

theorem chargeCost_le_step (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L)
    (hx : 1 ≤ x * ((L : ℝ)+1)) :
    chargeCost x p L ≤ chargeCost x p (L+1) := by
  have ht : 0 < (L : ℝ)+1 := by positivity
  have hr : 1 / ((L : ℝ)+1) ≤ x := (div_le_iff₀ ht).2 hx
  have hd := chargeCost_step x hp h
  have hs : 0 ≤ (x - 1/((L : ℝ)+1)) / (L : ℝ) :=
    div_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)
  linarith only [hd,hs]

/-- A local sign change is a global discrete minimum. No analytic tail estimate is needed. -/
theorem chargeCost_minimum (x : ℝ) (hx : 0 ≤ x) {p O : ℕ}
    (hp : 0 < p) (hO : p ≤ O)
    (hleft : x * (O : ℝ) ≤ 1) (hright : 1 ≤ x * ((O : ℝ)+1))
    (L : ℕ) (hL : p ≤ L) :
    chargeCost x p O ≤ chargeCost x p L := by
  by_cases h : O ≤ L
  · have up (d : ℕ) : chargeCost x p O ≤ chargeCost x p (O+d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        apply ih.trans
        have ht : (O : ℝ)+1 ≤ ((O+d : ℕ):ℝ)+1 := by exact_mod_cast (show O+1 ≤ O+d+1 by omega)
        exact chargeCost_le_step x hp (by omega)
          (hright.trans (mul_le_mul_of_nonneg_left ht hx))
    simpa only [Nat.add_sub_of_le h] using up (L-O)
  · have down (d : ℕ) (j : ℕ) (hj : p ≤ j) (he : j+d=O) :
        chargeCost x p O ≤ chargeCost x p j := by
      induction d generalizing j with
      | zero =>
        have hEq : j=O := by omega
        subst j
        exact le_refl _
      | succ d ih =>
        have hl : (j : ℝ)+1 ≤ (O : ℝ) := by exact_mod_cast (show j+1 ≤ O by omega)
        have hh := chargeCost_step_le x hp hj ((mul_le_mul_of_nonneg_left hl hx).trans hleft)
        exact (ih (j+1) (by omega) (by omega)).trans hh
    exact down (O-L) L hL (by omega)

/-- A nonzero finite population c gives the optimal cutoff floor(N/c). -/
theorem finite_cutoff_minimum {p N c : ℕ} (hp : 0 < p) (hc : 0 < c)
    (hN : 0 < N) (hpc : p*c ≤ N) (L : ℕ) (hL : p ≤ L) :
    chargeCost ((c : ℝ)/(N : ℝ)) p (N/c) ≤ chargeCost ((c : ℝ)/(N : ℝ)) p L := by
  have hO : p ≤ N/c := (Nat.le_div_iff_mul_le hc).2 hpc
  have hmul := Nat.div_add_mod N c
  have hmod := Nat.mod_lt N hc
  have h1 : c*(N/c) ≤ N := by omega
  have h2 : N ≤ c*(N/c+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1r : (c : ℝ)*((N/c : ℕ):ℝ) ≤ N := by exact_mod_cast h1
  have h2r : (N : ℝ) ≤ (c : ℝ)*(((N/c : ℕ):ℝ)+1) := by exact_mod_cast h2
  apply chargeCost_minimum _ (div_nonneg (Nat.cast_nonneg _) hNr.le) hp hO _ _ L hL
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hNr).2 (by simpa using h1r)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hNr).2 (by simpa using h2r)

end Erdos460.CutoffOptimizer

#print axioms Erdos460.CutoffOptimizer.chargeCost_step
#print axioms Erdos460.CutoffOptimizer.chargeCost_step_le
#print axioms Erdos460.CutoffOptimizer.chargeCost_le_step
#print axioms Erdos460.CutoffOptimizer.chargeCost_minimum
#print axioms Erdos460.CutoffOptimizer.finite_cutoff_minimum
