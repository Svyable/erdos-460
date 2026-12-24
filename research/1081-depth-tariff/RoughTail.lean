/-
Copyright 2026 Sven Hardy Benson
Released under Apache 2.0. Uses the licensed JSP000704 elementary Mertens
estimate and the certified all-integer depth tariff (#346).
-/
module
public import DepthTariff
public import Mertens

@[expose] public noncomputable section

namespace SvyableDepthTariff
open Finset

/-- Positive integers up to N with every prime factor strictly above y. -/
def roughPopulation (N y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, y < q)

/-- A uniform rough-count bound with explicit constants, from the
global hereditary count and Mertens interval estimate. Unlike a
factorial-period bound, the error does not grow with the band level. -/
theorem roughPopulation_le (N y : ℕ) (hN : 4 ≤ N) (hy : 2 ≤ y) (hyN : y ≤ N) :
    ((roughPopulation N y).card : ℝ) ≤
      Real.sqrt (N : ℝ) + 4 * (Real.log 4 + 4) *
        ((N : ℝ) / Real.log (y : ℝ)) * Real.exp (40 / Real.log (y : ℝ)) := by
  let P : Set ℕ := {q | y < q ∧ q.Prime}
  have hP : ∀ q ∈ P, q.Prime := fun _ hq => hq.2
  have hX : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hY : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpop : shallowAll P ∅ (N : ℝ) 0 = roughPopulation N y := by
    ext m
    simp only [shallowAll, roughPopulation, Nat.floor_natCast, Finset.mem_filter,
      Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.zero_le,
      and_true]
    apply and_congr_right
    intro _
    constructor
    · intro h q hq
      exact (h q hq).1
    · intro h q hq
      exact ⟨h q hq, Nat.prime_of_mem_primeFactors hq⟩
  have hQ : primePool P (N : ℝ) = (Finset.Ioc y N).filter Nat.Prime := by
    ext q
    simp only [primePool, Nat.floor_natCast, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc, P, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨_,hN⟩,hyq,hpr⟩
      exact ⟨⟨hyq,hN⟩,hpr⟩
    · rintro ⟨⟨hyq,hN⟩,hpr⟩
      exact ⟨⟨by omega,hN⟩,hyq,hpr⟩
  have hS : harmonic (primePool P (N : ℝ)) ≤
      Real.log (Real.log (N : ℝ) / Real.log (y : ℝ)) +
        40 / Real.log (y : ℝ) := by
    rw [hQ]
    unfold harmonic
    have h := JSP000704.abs_mertens_second_Ioc_le hy hyN
    simp only [one_div] at h
    linarith [(abs_le.mp h).2]
  have ht := shallowAll_card_tilt P ∅ hP hX 0 1 (by norm_num) (by norm_num)
  rw [hpop] at ht
  simp only [sub_self, zero_mul, sub_zero, pow_zero, div_one] at ht
  have hexp : Real.exp (harmonic (primePool P (N : ℝ))) ≤
      (Real.log (N : ℝ) / Real.log (y : ℝ)) *
        Real.exp (40 / Real.log (y : ℝ)) := by
    calc
      _ ≤ Real.exp (Real.log (Real.log (N : ℝ) / Real.log (y : ℝ)) +
          40 / Real.log (y : ℝ)) := Real.exp_le_exp.mpr hS
      _ = _ := by rw [Real.exp_add, Real.exp_log (div_pos hL hY)]
  refine ht.trans ?_
  calc
    _ ≤ Real.sqrt (N : ℝ) + 4 * (Real.log 4 + 4) * ((N : ℝ) / Real.log (N : ℝ)) *
        ((Real.log (N : ℝ) / Real.log (y : ℝ)) * Real.exp (40 / Real.log (y : ℝ))) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by field_simp [hL.ne', hY.ne'] <;> ring

end SvyableDepthTariff

#print axioms SvyableDepthTariff.roughPopulation_le
