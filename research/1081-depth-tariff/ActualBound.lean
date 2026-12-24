/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Transfer of the strict limiting-density certificate to the actual finite
ledger and to the proper reciprocal sum, both FC conventions.
-/
module
public import FiniteTail
public import PrefixTariff
@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset Filter ElementaryDyadic SvyableDepthTariff

def headError (Y : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range Y).filter Nat.Prime,
    ((p-1).factorial.totient:ℝ) *
      ∑ d ∈ Finset.Ico p (densityCutoff p),1/(d:ℝ)

theorem headError_nonneg (Y : ℕ) : 0 ≤ headError Y := by
  unfold headError
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem finiteHead_le (N Y : ℕ) (hN : 0 < N) :
    (∑ p ∈ (Finset.range Y).filter Nat.Prime,
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p)) ≤
      limitingPrefix Y + headError Y/(N:ℝ) := by
  classical
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold limitingPrefix headError
  rw [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := (Finset.mem_filter.mp hp).2
  have hb := ownerCount_le_density_plus_period N p hpr
  have hx : (ownerCount N p:ℝ)/(N:ℝ) ≤ primeResidual p/(p:ℝ) +
      ((p-1).factorial.totient:ℝ)/(N:ℝ) := by
    apply (div_le_iff₀ hNr).mpr
    calc
      _ ≤ (N:ℝ)*(primeResidual p/(p:ℝ)) + ((p-1).factorial.totient:ℝ) := hb
      _ = _ := by field_simp [hNr.ne']; ring
  unfold chargeCost limitingRowCharge
  let H := ∑ d ∈ Finset.Ico p (densityCutoff p),1/(d:ℝ)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  change 1/(densityCutoff p:ℝ)+((ownerCount N p:ℝ)/(N:ℝ))*H ≤
    (1/(densityCutoff p:ℝ)+(primeResidual p/(p:ℝ))*H) +
          ((p-1).factorial.totient:ℝ)*H/(N:ℝ)
  calc
    _ ≤ 1/(densityCutoff p:ℝ)+(primeResidual p/(p:ℝ)+
        ((p-1).factorial.totient:ℝ)/(N:ℝ))*H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hx hH)
    _ = _ := by ring

theorem limitingPrefix_plain_le (Y : ℕ) (hY : 8 ≤ Y) :
    limitingPrefix Y ≤ 199/100 := by
  have h := limitingPrefix_le Y hY
  have hr := primeResidual_pos Y
  have hp : 0 ≤ limitingPotential (primeResidual Y) := by
    unfold limitingPotential
    have hlog := Real.log_nonpos hr.le (primeResidual_le_one Y)
    exact mul_nonneg hr.le (by linarith)
  have hq : 0 ≤ 3*primeResidual Y/7 := by positivity
  linarith only [h,hp,hq]

def mixedCutoff (J p : ℕ) : ℕ :=
  if J < bandLevel p then cutoff p else densityCutoff p

theorem mixedCutoff_feasible (J p : ℕ) (hp : p.Prime) : p ≤ mixedCutoff J p := by
  unfold mixedCutoff
  split
  · unfold cutoff
    have hpow : 0 < (2:ℕ)^(2*bandLevel p) := by positivity
    simpa using Nat.mul_le_mul_left p (show 1 ≤ 2^(2*bandLevel p) by omega)
  · exact (densityCutoff_spec p hp.two_le).1

theorem mixedLedger_le (N J : ℕ) (hN : 4 ≤ N)
    (hY : 8 ≤ bandBase (J+1)) (hNY : bandBase (J+1) ≤ N) :
    cutoffLedger N (optimalCutoff N) ≤
      199/100 + headError (bandBase (J+1))/(N:ℝ) +
        (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J := by
  classical
  let Y := bandBase (J+1)
  let P := primesThrough N
  have hcut := cutoffLedger_minimum N (mixedCutoff J)
    (fun p hp => mixedCutoff_feasible J p (Finset.mem_filter.mp hp).2)
  apply hcut.trans
  unfold cutoffLedger
  change (∑ p ∈ P,chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => J < bandLevel p)]
  have htail :
      (∑ p ∈ P.filter (fun p => J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤
          (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J := by
    rw [show (∑ p ∈ P.filter (fun p => J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) =
          ∑ p ∈ P.filter (fun p => J < bandLevel p),
            chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (cutoff p) from
      Finset.sum_congr rfl (fun p hp => by rw [mixedCutoff,ite_eq_left (Finset.mem_filter.mp hp).2])]
    exact finiteTail_le N J hN
  have hset : P.filter (fun p => ¬ J < bandLevel p) = (Finset.range Y).filter Nat.Prime := by
    ext p
    simp only [P,primesThrough,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h2,hN'⟩,hp⟩,hj⟩
      have hlt : p < Y := by
        by_contra! h
        exact hj ((bandLevel_gt_iff p J h2).mpr h)
      exact ⟨hlt,hp⟩
    · rintro ⟨hY',hp⟩
      refine ⟨⟨⟨hp.two_le,hY'.le.trans hNY⟩,hp⟩,?_⟩
      intro hj
      exact (not_le_of_gt hY') ((bandLevel_gt_iff p J hp.two_le).mp hj)
  have hhead :
      (∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤
          199/100 + headError Y/(N:ℝ) := by
    rw [show (∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) =
          ∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
            chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p) from
      Finset.sum_congr rfl (fun p hp => by rw [mixedCutoff,ite_eq_right (Finset.mem_filter.mp hp).2])]
    rw [hset]
    exact (finiteHead_le N Y (by omega)).trans
      (add_le_add (limitingPrefix_plain_le Y hY) le_rfl)
  linarith only [htail,hhead]

private theorem linear_le_geometric (J : ℕ) : (J:ℝ)+2 ≤ 2*(3/2:ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [pow_succ,Nat.cast_succ]
    have hJ : 0 ≤ (J:ℝ) := by positivity
    linarith only [ih,hJ]

theorem exists_small_tail :
    ∃ J : ℕ, 1 ≤ J ∧
      (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J ≤ 1/200 := by
  have hC : 0 ≤ roughBandConstant := by
    unfold roughBandConstant
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hc : 0 < 2+4*roughBandConstant := by linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/200:ℝ)/(2+4*roughBandConstant) by positivity)
    (by norm_num : (3/4:ℝ)<1)
  let J := j+1
  have hpow : (3/4:ℝ)^J ≤ (3/4:ℝ)^j := by
    dsimp [J]
    rw [pow_succ]
    nlinarith [show 0 ≤ (3/4:ℝ)^j by positivity]
  have h1 : 1 ≤ (3/2:ℝ)^J := one_le_pow₀ (by norm_num)
  have hh : 2+2*roughBandConstant*((J:ℝ)+2) ≤
      (2+4*roughBandConstant)*(3/2:ℝ)^J := by
    nlinarith only [mul_le_mul_of_nonneg_left (linear_le_geometric J)
      (show 0 ≤ 2*roughBandConstant by positivity),h1]
  refine ⟨J,by dsimp [J]; omega,?_⟩
  calc
    _ ≤ ((2+4*roughBandConstant)*(3/2:ℝ)^J)*(1/2:ℝ)^J :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (2+4*roughBandConstant)*(3/4:ℝ)^J := by
      rw [mul_assoc,←mul_pow]; norm_num
    _ ≤ (2+4*roughBandConstant)*(3/4:ℝ)^j :=
      mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ _ := by
      have h := (lt_div_iff₀ hc).mp hj
      linarith only [h]

theorem eventual_ledger_two :
    ∀ᶠ N : ℕ in atTop, cutoffLedger N (optimalCutoff N) ≤ 2 := by
  obtain ⟨J,hJ,hsmall⟩ := exists_small_tail
  let Y := bandBase (J+1)
  have hY : 8 ≤ Y := by
    have h : (2:ℕ) ≤ J+1 := by omega
    have hh : (2:ℕ)^2 ≤ 2^(J+1) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) h
    have hhh : (2:ℕ)^(2^2:ℕ) ≤ 2^(2^(J+1):ℕ) :=
      pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hh
    change 8 ≤ 2^(2^(J+1):ℕ)
    norm_num at hhh
    omega
  obtain ⟨T,hT⟩ := exists_nat_gt (200*headError Y)
  apply Filter.eventually_atTop.mpr
  refine ⟨max Y T,?_⟩
  intro N hN
  have hNY : Y ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have hn : 4 ≤ N := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbound : headError Y/(N:ℝ) ≤ 1/200 := by
    apply (div_le_iff₀ hNr).mpr
    have hTN : (T:ℝ) ≤ N := by exact_mod_cast hNT
    linarith only [hT,hTN]
  have h := mixedLedger_le N J hn hY hNY
  linarith only [h,hbound,hsmall]

/-- New quantitative bound on the actual FC proper reciprocal sum.
For every B>2, both initial conventions have arbitrarily late returns ≤B. -/
theorem properSum_frequently_le_two (b : Bool) (B : ℝ) (hB : 2 < B) (K : ℕ) :
    ∃ n > K, FCReference.Erdos460.properSum b n ≤ B :=
  properSum_frequently_le_of_eventual_ledger b 2 B (by norm_num) hB eventual_ledger_two K

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.finiteHead_le
#print axioms Erdos460.CutoffOptimizer.mixedLedger_le
#print axioms Erdos460.CutoffOptimizer.exists_small_tail
#print axioms Erdos460.CutoffOptimizer.eventual_ledger_two
#print axioms Erdos460.CutoffOptimizer.properSum_frequently_le_two
