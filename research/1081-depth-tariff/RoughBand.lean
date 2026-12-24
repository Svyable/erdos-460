/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Uniform summable band tails, using the certified rough count.
-/
module
public import RoughTail
public import ProperTransfer

@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset ElementaryDyadic ElementaryTail SvyableDepthTariff

def roughBandConstant : ℝ :=
  1 + 4 * (Real.log 4 + 4) * Real.exp (40 / Real.log 2) / Real.log 2

private theorem two_mul_le_pow (j : ℕ) : 2*j ≤ (2:ℕ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases h : j = 0
    · subst j; norm_num
    · rw [pow_succ]
      omega

theorem bandBase_square_le (j : ℕ) : (2^j:ℕ)^2 ≤ bandBase j := by
  unfold bandBase
  rw [← pow_mul]
  apply pow_le_pow_right' (by decide : 1 ≤ (2:ℕ))
  simpa [Nat.mul_comm] using two_mul_le_pow j

/-- The same finite rough-count bound pays every double-exponential
least-factor tail uniformly by a summable geometric tariff. -/
theorem levelTail_geometric (N j : ℕ) (hN : 4 ≤ N) :
    ((levelTail N j).card:ℝ) ≤ (N:ℝ)*roughBandConstant*(1/2:ℝ)^j := by
  classical
  have hc : 0 < roughBandConstant := by
    unfold roughBandConstant
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  by_cases htail : (levelTail N j).Nonempty
  · obtain ⟨m,hm⟩ := htail
    have hsub : levelTail N j ⊆ roughPopulation N (bandBase j) := by
      intro a ha
      have hh := Finset.mem_filter.mp ha
      have hi := Finset.mem_Icc.mp hh.1
      have hpr : a.minFac.Prime := Nat.minFac_prime (by omega)
      have hl := bandLevel_lower hpr.two_le
      have hlt : bandBase j < bandBase (bandLevel a.minFac) := by
        unfold bandBase
        apply pow_lt_pow_right₀ (by norm_num : 1 < (2:ℕ))
        apply pow_lt_pow_right₀ (by norm_num : 1 < (2:ℕ))
        exact hh.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hi.2⟩,?_⟩
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have hd := Nat.dvd_of_mem_primeFactors hq
      exact (hlt.trans_le hl).trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
    have hyN : bandBase j ≤ N := by
      have hh := Finset.mem_filter.mp hm
      have hi := Finset.mem_Icc.mp hh.1
      have hpr : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hl := bandLevel_lower hpr.two_le
      have hmono : bandBase j ≤ bandBase (bandLevel m.minFac) := by
        unfold bandBase
        apply pow_le_pow_right' (by decide : 1 ≤ (2:ℕ))
        apply pow_le_pow_right' (by decide : 1 ≤ (2:ℕ))
        exact hh.2.le
      exact hmono.trans (hl.trans ((Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)).trans hi.2))
    have hcard : ((levelTail N j).card:ℝ) ≤ ((roughPopulation N (bandBase j)).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hb := hcard.trans (roughPopulation_le N (bandBase j) hN (bandBase_ge_two j) hyN)
    have hlog : Real.log (bandBase j:ℝ) = (2:ℝ)^j * Real.log 2 := by
      unfold bandBase
      push_cast
      rw [Real.log_pow]
      push_cast
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp : 0 < (2:ℝ)^j := by positivity
    have hp1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
    have hlog2 : Real.log 2 ≤ Real.log (bandBase j:ℝ) := by
      rw [hlog]
      simpa using mul_le_mul_of_nonneg_right hp1 h2.le
    have hexp : Real.exp (40 / Real.log (bandBase j:ℝ)) ≤ Real.exp (40 / Real.log 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) h2 hlog2)
    have hsq : ((2:ℝ)^j)^2 ≤ (N:ℝ) := by
      exact_mod_cast (bandBase_square_le j).trans hyN
    have hsqrt : (2:ℝ)^j ≤ Real.sqrt (N:ℝ) := by
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
      nlinarith [Real.sqrt_nonneg (N:ℝ)]
    have hs : Real.sqrt (N:ℝ) ≤ (N:ℝ)/(2:ℝ)^j := by
      apply (le_div_iff₀ hp).mpr
      have hm' := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (N:ℝ))
      nlinarith only [hm', Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)]
    have hmult : 4 * (Real.log 4 + 4) * ((N:ℝ)/Real.log (bandBase j:ℝ)) ≥ 0 := by
      have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hpos := h2.trans_le hlog2
      positivity
    calc
      _ ≤ Real.sqrt (N:ℝ) + 4 * (Real.log 4 + 4) * ((N:ℝ)/Real.log (bandBase j:ℝ)) *
          Real.exp (40 / Real.log (bandBase j:ℝ)) := hb
      _ ≤ (N:ℝ)/(2:ℝ)^j + 4 * (Real.log 4 + 4) * ((N:ℝ)/Real.log (bandBase j:ℝ)) *
          Real.exp (40 / Real.log 2) :=
        add_le_add hs (mul_le_mul_of_nonneg_left hexp hmult)
      _ = _ := by
        rw [hlog, roughBandConstant, div_pow, one_pow]
        field_simp [hp.ne',h2.ne'] <;> ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp htail,Finset.card_empty,Nat.cast_zero]
    positivity

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.bandBase_square_le
#print axioms Erdos460.CutoffOptimizer.levelTail_geometric
