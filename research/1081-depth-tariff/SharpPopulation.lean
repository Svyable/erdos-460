/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Typed five-prime sharpening of the all-admissible mean certificate.
First isolated scalar check performed using AXLE on Lean 4.36.0;
no AXLE dependency or external proof claim is used here.
-/
module
public import PopulationBound
@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset Filter ElementaryDyadic SvyableDepthTariff Erdos460

/-- The one scalar neck: a fifth exact prime row lowers the uniform
prefix potential budget to 379/200. -/
theorem five_prime_neck :
    (725419242731:ℝ)/702742540500 + limitingRowCharge (8/35) 11 48 +
       (16/77:ℝ)*(2-Real.log (16/77:ℝ)) + 3*(16/77:ℝ)/11 ≤ 379/200 := by
  have hlog : -Real.log (16/77:ℝ) ≤ 13/8 := by
    rw [← Real.log_inv]
    calc
      _ ≤ Real.log ((17/16:ℝ)^26) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 26*Real.log (17/16:ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 13/8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (17/16:ℝ))]
  unfold limitingRowCharge
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at *
  linarith only [hlog]

private theorem primeResidual_eleven_twelve :
    primeResidual 11 = 8/35 ∧ primeResidual 12 = 16/77 := by
  have h0 : primeResidual 0 = 1 := by norm_num [primeResidual]
  have h1 : primeResidual 1 = 1 := by rw [show (1:ℕ) = 0+1 by decide,primeResidual_succ,h0]; norm_num
  have h2 : primeResidual 2 = 1 := by rw [show (2:ℕ) = 1+1 by decide,primeResidual_succ,h1]; norm_num
  have h3 : primeResidual 3 = 1/2 := by rw [show (3:ℕ) = 2+1 by decide,primeResidual_succ,h2]; norm_num
  have h4 : primeResidual 4 = 1/3 := by rw [show (4:ℕ) = 3+1 by decide,primeResidual_succ,h3]; norm_num
  have h5 : primeResidual 5 = 1/3 := by rw [show (5:ℕ) = 4+1 by decide,primeResidual_succ,h4]; norm_num
  have h6 : primeResidual 6 = 4/15 := by rw [show (6:ℕ) = 5+1 by decide,primeResidual_succ,h5]; norm_num
  have h7 : primeResidual 7 = 4/15 := by rw [show (7:ℕ) = 6+1 by decide,primeResidual_succ,h6]; norm_num
  have h8 : primeResidual 8 = 8/35 := by rw [show (8:ℕ) = 7+1 by decide,primeResidual_succ,h7]; norm_num
  have h9 : primeResidual 9 = 8/35 := by rw [show (9:ℕ) = 8+1 by decide,primeResidual_succ,h8]; norm_num
  have h10 : primeResidual 10 = 8/35 := by rw [show (10:ℕ) = 9+1 by decide,primeResidual_succ,h9]; norm_num
  have h11 : primeResidual 11 = 8/35 := by rw [show (11:ℕ) = 10+1 by decide,primeResidual_succ,h10]; norm_num
  have h12 : primeResidual 12 = 16/77 := by rw [show (12:ℕ) = 11+1 by decide,primeResidual_succ,h11]; norm_num
  exact ⟨h11,h12⟩

private theorem limitingPrefix_twelve :
    limitingPrefix 12 = (725419242731:ℝ)/702742540500 + limitingRowCharge (8/35) 11 48 := by
  have h9 : limitingPrefix 9 = limitingPrefix 8 := by
    rw [show (9:ℕ)=8+1 by decide,limitingPrefix_succ]; norm_num
  have h10 : limitingPrefix 10 = limitingPrefix 9 := by
    rw [show (10:ℕ)=9+1 by decide,limitingPrefix_succ]; norm_num
  have h11 : limitingPrefix 11 = limitingPrefix 10 := by
    rw [show (11:ℕ)=10+1 by decide,limitingPrefix_succ]; norm_num
  have hc : densityCutoff 11 = 48 := by
    unfold densityCutoff
    rw [primeResidual_eleven_twelve.1]
    norm_num
  rw [show (12:ℕ) = 11+1 by decide,limitingPrefix_succ,h11,h10,h9,limitingPrefix_eight,
    primeResidual_eleven_twelve.1,hc]
  norm_num

theorem sharp_limitingPrefix_le (n : ℕ) (hn : 12 ≤ n) :
    limitingPrefix n + limitingPotential (primeResidual n) +
      3*primeResidual n/11 ≤ 379/200 := by
  have step (k : ℕ) (hk : 12 ≤ k) :
      limitingPrefix (k+1) + limitingPotential (primeResidual (k+1)) +
        3*primeResidual (k+1)/11 ≤
      limitingPrefix k + limitingPotential (primeResidual k) + 3*primeResidual k/11 := by
    rw [limitingPrefix_succ,primeResidual_succ]
    by_cases hp : k.Prime
    · simp only [ite_eq_left hp]
      let r := primeResidual k
      have hr := primeResidual_pos k
      have hkR : (11:ℝ) ≤ k := by exact_mod_cast (show 11≤k by omega)
      obtain ⟨hL,hleft,hright⟩ := densityCutoff_spec k hp.two_le
      have hrow := limitingRow_le_potential r k (densityCutoff k) hr hp.two_le hL hleft hright
      have hdiv : 3*(r/(k:ℝ))/(k:ℝ) ≤ 3*(r/(k:ℝ))/11 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
      change limitingPrefix k + limitingRowCharge r k (densityCutoff k) +
        limitingPotential (r-r/(k:ℝ)) + 3*(r-r/(k:ℝ))/11 ≤
        limitingPrefix k + limitingPotential r + 3*r/11
      linarith only [hrow,hdiv]
    · simp [hp]
  have hbase : limitingPrefix 12 + limitingPotential (primeResidual 12) +
      3*primeResidual 12/11 ≤ 379/200 := by
    rw [limitingPrefix_twelve,primeResidual_eleven_twelve.2]
    unfold limitingPotential
    exact five_prime_neck
  have aux (j : ℕ) : limitingPrefix (12+j) + limitingPotential (primeResidual (12+j)) +
      3*primeResidual (12+j)/11 ≤ 379/200 := by
    induction j with
    | zero => simpa using hbase
    | succ j ih => exact (step (12+j) (by omega)).trans ih
  simpa only [Nat.add_sub_of_le hn] using aux (n-12)

theorem sharp_limitingPrefix_plain_le (Y : ℕ) (hY : 12 ≤ Y) :
    limitingPrefix Y ≤ 379/200 := by
  have h := sharp_limitingPrefix_le Y hY
  have hr := primeResidual_pos Y
  have hp : 0 ≤ limitingPotential (primeResidual Y) := by
    unfold limitingPotential
    have hlog := Real.log_nonpos hr.le (primeResidual_le_one Y)
    exact mul_nonneg hr.le (by linarith)
  have hq : 0 ≤ 3*primeResidual Y/11 := by positivity
  linarith only [h,hp,hq]

theorem mixedLedger_le_of_cap (C : ℝ) (N J : ℕ) (hN : 4 ≤ N)
    (hcap : limitingPrefix (bandBase (J+1)) ≤ C) (hNY : bandBase (J+1) ≤ N) :
    cutoffLedger N (optimalCutoff N) ≤
      C + headError (bandBase (J+1))/(N:ℝ) +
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
          C + headError Y/(N:ℝ) := by
    rw [show (∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) =
          ∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
            chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p) from
      Finset.sum_congr rfl (fun p hp => by rw [mixedCutoff,ite_eq_right (Finset.mem_filter.mp hp).2])]
    rw [hset]
    exact (finiteHead_le N Y (by omega)).trans
      (add_le_add hcap le_rfl)
  linarith only [htail,hhead]


private theorem sharp_linear_le_geometric (J : ℕ) : (J:ℝ)+2 ≤ 2*(3/2:ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [pow_succ,Nat.cast_succ]
    have hJ : 0 ≤ (J:ℝ) := by positivity
    linarith only [ih,hJ]

theorem exists_small_tail_at (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧
      (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J ≤ ε := by
  have hC : 0 ≤ roughBandConstant := by
    unfold roughBandConstant
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hc : 0 < 2+4*roughBandConstant := by linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (show 0 < (ε:ℝ)/(2+4*roughBandConstant) by positivity)
    (by norm_num : (3/4:ℝ)<1)
  let J := j+1
  have hpow : (3/4:ℝ)^J ≤ (3/4:ℝ)^j := by
    dsimp [J]
    rw [pow_succ]
    nlinarith [show 0 ≤ (3/4:ℝ)^j by positivity]
  have h1 : 1 ≤ (3/2:ℝ)^J := one_le_pow₀ (by norm_num)
  have hh : 2+2*roughBandConstant*((J:ℝ)+2) ≤
      (2+4*roughBandConstant)*(3/2:ℝ)^J := by
    nlinarith only [mul_le_mul_of_nonneg_left (sharp_linear_le_geometric J)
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


theorem eventual_ledger_nineteen_tenths :
    ∀ᶠ N : ℕ in atTop, cutoffLedger N (optimalCutoff N) ≤ 19/10 := by
  obtain ⟨J,hJ,hsmall⟩ := exists_small_tail_at (1/400) (by norm_num)
  let Y := bandBase (J+1)
  have hY : 12 ≤ Y := by
    have h : (2:ℕ) ≤ J+1 := by omega
    have hh : (2:ℕ)^2 ≤ 2^(J+1) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) h
    have hhh : (2:ℕ)^(2^2:ℕ) ≤ 2^(2^(J+1):ℕ) :=
      pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hh
    change 12 ≤ 2^(2^(J+1):ℕ)
    norm_num at hhh
    omega
  obtain ⟨T,hT⟩ := exists_nat_gt (400*headError Y)
  apply Filter.eventually_atTop.mpr
  refine ⟨max Y T,?_⟩
  intro N hN
  have hNY : Y ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have hn : 4 ≤ N := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbound : headError Y/(N:ℝ) ≤ 1/400 := by
    apply (div_le_iff₀ hNr).mpr
    have hTN : (T:ℝ) ≤ N := by exact_mod_cast hNT
    linarith only [hT,hTN]
  have h := mixedLedger_le_of_cap (379/200) N J hn (sharp_limitingPrefix_plain_le Y hY) hNY
  linarith only [h,hbound,hsmall]


theorem eventual_proper_prefix_nineteen_tenths :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ n, Admissible n (A n)) →
      (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ (19/10)*(N:ℝ) := by
  filter_upwards [eventual_ledger_nineteen_tenths,Filter.eventually_ge_atTop (1:ℕ)] with N hN hpos A hA
  have h := proper_prefix_le_optimized_ledger N (by omega) A hA
  calc
    _ ≤ (N:ℝ)*cutoffLedger N (optimalCutoff N) := h
    _ ≤ (N:ℝ)*(19/10) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := mul_comm _ _


private def sharpWitnessFamily (T : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact if h : ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A
    then Classical.choose h else ∅

private theorem sharpWitnessFamily_admissible (T : ℝ) (n : ℕ) :
    Admissible n (sharpWitnessFamily T n) := by
  classical
  unfold sharpWitnessFamily
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · simp [Admissible]

private theorem sharpWitnessFamily_gt (T : ℝ) (n : ℕ)
    (h : ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A) :
    T < properWeight n (sharpWitnessFamily T n) := by
  classical
  unfold sharpWitnessFamily
  split
  · rename_i h'
    exact (Classical.choose_spec h').2
  · rename_i h'
    exact (h' h).elim

/-- One price is paid for each endpoint, not once for each convention.
The finite witness selection avoids any measurable or maximum API. -/
theorem eventual_badEndpoints_cost_nineteen_tenths :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℝ,
      T*((badEndpoints N T).card:ℝ) ≤ (19/10)*(N:ℝ) := by
  classical
  filter_upwards [eventual_proper_prefix_nineteen_tenths] with N hN T
  let A := sharpWitnessFamily T
  have hmean := hN A (sharpWitnessFamily_admissible T)
  calc
    _ = ∑ _n ∈ badEndpoints N T, T := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ n ∈ badEndpoints N T, properWeight n (A n) := by
      apply Finset.sum_le_sum
      intro n hn
      exact (sharpWitnessFamily_gt T n (Finset.mem_filter.mp hn).2).le
    _ ≤ ∑ n ∈ Finset.Icc 1 N, properWeight n (A n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro n _ _
        unfold properWeight weight
        exact Finset.sum_nonneg fun _ _ => by positivity
    _ ≤ _ := hmean


theorem eventual_goodEndpoints_four_21_40 :
    ∀ᶠ N : ℕ in atTop, 21*N ≤ 40*(goodEndpoints N 4).card := by
  filter_upwards [eventual_badEndpoints_cost_nineteen_tenths] with N hN
  have h := hN 4
  have h' : 40*((badEndpoints N 4).card:ℝ) ≤ 19*(N:ℝ) := by linarith
  have hc : 40*(badEndpoints N 4).card ≤ 19*N := by exact_mod_cast h'
  have he := good_add_bad_card N 4
  omega

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.five_prime_neck
#print axioms Erdos460.CutoffOptimizer.sharp_limitingPrefix_le
#print axioms Erdos460.CutoffOptimizer.mixedLedger_le_of_cap
#print axioms Erdos460.CutoffOptimizer.exists_small_tail_at
#print axioms Erdos460.CutoffOptimizer.eventual_ledger_nineteen_tenths
#print axioms Erdos460.CutoffOptimizer.eventual_proper_prefix_nineteen_tenths
#print axioms Erdos460.CutoffOptimizer.eventual_badEndpoints_cost_nineteen_tenths
#print axioms Erdos460.CutoffOptimizer.eventual_goodEndpoints_four_21_40
