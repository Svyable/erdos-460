/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import FC460Bridge
@[expose] public section

open scoped BigOperators
open Filter
namespace Erdos460.MeanTailCap
open Erdos460 ElementaryCharge ElementaryDyadic ElementaryTail

/-- The cardinality of a level tail cannot exceed its ambient population. -/
theorem levelTail_population (N j : ℕ) : ((levelTail N j).card : ℝ) ≤ N := by
  classical
  have hsub : levelTail N j ⊆ Finset.Icc 1 N := by
    intro m hm
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Icc.mpr ⟨by omega,hi.2⟩
  have hcard : (levelTail N j).card ≤ N :=
    (Finset.card_le_card hsub).trans (by simp)
  exact_mod_cast hcard

/-- The first three layer-cake tails cost at most N each. For the rest,
the geometric contribution is at most N and the period correction
at most 8N. This retains the original elementary sieve. -/
theorem minFac_level_sum_le_12 (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, (bandLevel m.minFac : ℝ)) ≤ 12*(N:ℝ) := by
  classical
  let K := bandLevel N
  let f := fun j : ℕ => ((levelTail N j).card : ℝ)
  have hlevel : ∀ m ∈ Finset.Icc 2 N, bandLevel m.minFac ≤ K := by
    intro m hm
    have hi := Finset.mem_Icc.mp hm
    have hp := Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)
    exact bandLevel_mono (hp.trans hi.2)
  have hcake : (∑ m ∈ Finset.Icc 2 N, (bandLevel m.minFac : ℝ)) =
      ∑ j ∈ Finset.range K, f j :=
    level_sum_eq_tail_counts (Finset.Icc 2 N) (fun m => bandLevel m.minFac) K hlevel
  rw [hcake]
  by_cases hsmall : K ≤ 3
  · calc
      _ ≤ ∑ _j ∈ Finset.range K, (N:ℝ) :=
        Finset.sum_le_sum (fun j _=>levelTail_population N j)
      _ = (K:ℝ)*(N:ℝ) := by simp
      _ ≤ 12*(N:ℝ) := mul_le_mul_of_nonneg_right
        (show (K:ℝ)≤12 by exact_mod_cast (show K≤12 by omega)) (by positivity)
  · have hK2 : 2≤K := by omega
    have hN2 : 2≤N := by
      by_contra! hn
      have h := bandLevel_mono (show N≤1 by omega)
      have h1 : bandLevel 1=0 := by
        unfold bandLevel
        apply Nat.eq_zero_of_le_zero
        exact Nat.find_min' (band_exists 1) (by decide)
      rw [h1] at h
      change K≤0 at h
      omega
    have hK : bandBase K≤N := bandLevel_lower hN2
    let B := K/2
    have hB : 0<B := by dsimp [B]; omega
    have hBR : (0:ℝ)<B := by exact_mod_cast hB
    have hK' : K-3≤2*B := by dsimp [B]; omega
    have htail (j : ℕ) : f (3+j) ≤ 4*(N:ℝ)*((1/2:ℝ)^(3+j)+1/(B:ℝ)) := by
      have hh := levelTail_card_le (j:=3+j) hK hK2
      change f (3+j)≤4*(N:ℝ)/(min (2^(3+j)) B:ℕ) at hh
      have hrec : (1:ℝ)/((min (2^(3+j)) B:ℕ):ℝ) ≤
          (1:ℝ)/((2:ℕ)^(3+j):ℕ)+1/(B:ℝ) := by
        by_cases h : (2:ℕ)^(3+j)≤B
        · rw [min_eq_left h]
          have h0 : 0≤1/(B:ℝ) := by positivity
          linarith
        · rw [min_eq_right (by omega)]
          have h0 : 0≤(1:ℝ)/((2:ℕ)^(3+j):ℕ) := by positivity
          linarith
      have hpow : (1:ℝ)/((2:ℕ)^(3+j):ℕ)=(1/2:ℝ)^(3+j) := by
        rw [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
      rw [hpow] at hrec
      calc
        _ ≤ 4*(N:ℝ)/(min (2^(3+j)) B:ℕ) := hh
        _ = 4*(N:ℝ)*(1/((min (2^(3+j)) B:ℕ):ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
    have hgeo : (∑ j ∈ Finset.range (K-3), (1/2:ℝ)^j)≤2 := by
      rw [geometric_half_prefix]
      have h0 : 0≤2*(1/2:ℝ)^(K-3) := by positivity
      linarith
    have hgeotail : (∑ j ∈ Finset.range (K-3), (1/2:ℝ)^(3+j))≤1/4 := by
      calc
        _ = (1/2:ℝ)^3*(∑ j ∈ Finset.range (K-3), (1/2:ℝ)^j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_add]
        _ ≤ (1/2:ℝ)^3*2 := mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 1/4 := by norm_num
    have hperiod : (∑ _j ∈ Finset.range (K-3), 1/(B:ℝ))≤2 := by
      calc
        _ = ((K-3:ℕ):ℝ)/(B:ℝ) := by simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
        _ ≤ 2 := (div_le_iff₀ hBR).mpr (by exact_mod_cast hK')
    have hsplit : (∑ j ∈ Finset.range K, f j) =
        (∑ j ∈ Finset.range 3, f j)+(∑ j ∈ Finset.range (K-3), f (3+j)) := by
      calc
        _ = ∑ j ∈ Finset.range (3+(K-3)), f j := by rw [show 3+(K-3)=K by omega]
        _ = _ := by rw [Finset.sum_range_add] <;> simp [Nat.add_comm]
    have hfirst : (∑ j ∈ Finset.range 3, f j)≤3*(N:ℝ) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range 3, (N:ℝ) :=
          Finset.sum_le_sum (fun j _=>levelTail_population N j)
        _ = _ := by simp
    have hrest : (∑ j ∈ Finset.range (K-3),f (3+j))≤9*(N:ℝ) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (K-3), 4*(N:ℝ)*((1/2:ℝ)^(3+j)+1/(B:ℝ)) :=
          Finset.sum_le_sum (fun j _=>htail j)
        _ = 4*(N:ℝ)*((∑ j ∈ Finset.range (K-3), (1/2:ℝ)^(3+j))+
            (∑ _j ∈ Finset.range (K-3), 1/(B:ℝ))) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
        _ ≤ 4*(N:ℝ)*(1/4+2) := mul_le_mul_of_nonneg_left
          (add_le_add hgeotail hperiod) (by positivity)
        _ = _ := by ring
    rw [hsplit]
    linarith only [hfirst,hrest]

theorem near_translate_budget_24 (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (cutoff m.minFac), 1/(d:ℝ))
      ≤ 24*(N:ℝ) := by
  calc
    _ ≤ ∑ m ∈ Finset.Icc 2 N, (2:ℝ)*bandLevel m.minFac := by
      apply Finset.sum_le_sum
      intro m hm
      have hi := Finset.mem_Icc.mp hm
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      exact near_harmonic_budget hp.pos
    _ = 2*(∑ m ∈ Finset.Icc 2 N, (bandLevel m.minFac:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith [minFac_level_sum_le_12 N]

theorem proper_mean_26 (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ 26*(N:ℝ) := by
  have hc := proper_prefix_le_charging_budgets N A hA cutoff
    (fun p hp ↦ cutoff_pos hp.pos)
  have hf := far_prime_budget N
  have hn := near_translate_budget_24 N
  have hfar := mul_le_mul_of_nonneg_left hf (show 0 ≤ (N:ℝ) by positivity)
  linarith only [hc,hfar,hn]

theorem proper_dyadic_52 (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properWeight n (A n) ≤ 52 := by
  classical
  by_contra hnone
  push_neg at hnone
  have hs : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn
    have hi := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,hi.2⟩
  have hblock : (∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n)) ≤
      ∑ n ∈ Finset.Icc 1 (2*m), properWeight n (A n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ by
      unfold properWeight weight
      exact Finset.sum_nonneg (fun _ _ ↦ by positivity))
  have hmemb : m+1 ∈ Finset.Ioc m (2*m) :=
    Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  have hlt : (∑ _n ∈ Finset.Ioc m (2*m), (52:ℝ)) <
      ∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n) := by
    apply Finset.sum_lt_sum
    · intro n hn
      exact le_of_lt (hnone n hn)
    · exact ⟨m+1,hmemb,hnone _ hmemb⟩
  have hsum : (∑ _n ∈ Finset.Ioc m (2*m), (52:ℝ)) = (m:ℝ)*52 := by
    simp [show 2*m-m=m by omega,nsmul_eq_mul]
  rw [hsum] at hlt
  have hmean := proper_mean_26 (2*m) A hA
  push_cast at hmean
  linarith

end Erdos460.MeanTailCap

namespace FCReference.Erdos460

theorem properSum_mean_26 (b : Bool) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, properSum b n) ≤ 26*(N:ℝ) := by
  simp_rw [properSum_eq]
  exact _root_.Erdos460.MeanTailCap.proper_mean_26 N (translates b) (translates_admissible b)

theorem properSum_dyadic_52 (b : Bool) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properSum b n ≤ 52 := by
  obtain ⟨n,hn,h⟩ := _root_.Erdos460.MeanTailCap.proper_dyadic_52
    (translates b) (translates_admissible b) m hm
  exact ⟨n,hn,(properSum_eq b n).trans_le h⟩

theorem properSum_frequently_le_26 (b : Bool) (B : ℝ) (hB : 26 < B) (K : ℕ) :
    ∃ n > K, properSum b n ≤ B := by
  classical
  by_contra! hn
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) * B / (B-26))
  have hgap : (K : ℝ) * B < (N : ℝ) * (B-26) :=
    (div_lt_iff₀ (sub_pos.mpr hB)).mp hN
  have hKN : K ≤ N := by
    by_contra! h
    have h' : (N : ℝ) ≤ K := by exact_mod_cast h.le
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ B by linarith)
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith only [hgap,h'',hN0]
  let A := translates b
  have hu : (∑ n ∈ Finset.Ioc K N, properSum b n) ≤ 26 * (N : ℝ) := by
    simp_rw [properSum_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ioc K N ⊆ Finset.Icc 1 N from fun n h => by
        have hh := Finset.mem_Ioc.mp h
        exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
      (fun n _ _ => by
        unfold _root_.Erdos460.properWeight _root_.Erdos460.weight
        exact Finset.sum_nonneg fun _ _ => by positivity)).trans
      (_root_.Erdos460.MeanTailCap.proper_mean_26 N A (translates_admissible b))
  have hl : (∑ _n ∈ Finset.Ioc K N, B) ≤ ∑ n ∈ Finset.Ioc K N, properSum b n :=
    Finset.sum_le_sum (fun n h => (hn n (Finset.mem_Ioc.mp h).1).le)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hKN] at hl
  linarith only [hl,hu,hgap]

end FCReference.Erdos460

#print axioms Erdos460.MeanTailCap.levelTail_population
#print axioms Erdos460.MeanTailCap.minFac_level_sum_le_12
#print axioms Erdos460.MeanTailCap.near_translate_budget_24
#print axioms Erdos460.MeanTailCap.proper_mean_26
#print axioms Erdos460.MeanTailCap.proper_dyadic_52
#print axioms FCReference.Erdos460.properSum_mean_26
#print axioms FCReference.Erdos460.properSum_dyadic_52
#print axioms FCReference.Erdos460.properSum_frequently_le_26
