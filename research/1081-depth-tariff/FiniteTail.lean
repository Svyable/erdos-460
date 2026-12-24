/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Uniform vanishing tail of the finite charging ledger, no limiting-density
claim is assumed for large primes.
-/
module
public import RoughBand
@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset ElementaryDyadic ElementaryTail

private theorem bandBase_mono {i j : ℕ} (h : i ≤ j) : bandBase i ≤ bandBase j := by
  unfold bandBase
  apply pow_le_pow_right' (by decide : 1 ≤ (2:ℕ))
  exact pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) h

theorem bandLevel_gt_iff (p J : ℕ) (hp : 2 ≤ p) :
    J < bandLevel p ↔ bandBase (J+1) ≤ p := by
  constructor
  · intro h
    exact (bandBase_mono (show J+1 ≤ bandLevel p by omega)).trans (bandLevel_lower hp)
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) ((bandLevel_upper p).trans_le (bandBase_mono (by omega)))

private theorem geometric_Ico_le (J K : ℕ) :
    (∑ j ∈ Finset.Ico J K, (1/2:ℝ)^j) ≤ 2*(1/2:ℝ)^J := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [←Finset.mul_sum,geometric_half_prefix]
  have h : 0 ≤ (1/2:ℝ)^J * (2*(1/2:ℝ)^(K-J)) := by positivity
  nlinarith only [h]

theorem levelTail_weighted_le (N J : ℕ) (hN : 4 ≤ N) :
    (∑ m ∈ levelTail N J,(bandLevel m.minFac:ℝ)) ≤
      (N:ℝ)*roughBandConstant*((J:ℝ)+2)*(1/2:ℝ)^J := by
  classical
  let K := bandLevel N
  have hlevel : ∀ m ∈ levelTail N J, bandLevel m.minFac ≤ K := by
    intro m hm
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact bandLevel_mono ((Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)).trans h.2)
  have hrow : ∀ j : ℕ, (((levelTail N J).filter (fun m => j < bandLevel m.minFac)).card:ℝ) ≤
      (N:ℝ)*roughBandConstant*(1/2:ℝ)^(max J j) := by
    intro j
    have hs : (levelTail N J).filter (fun m => j < bandLevel m.minFac) ⊆ levelTail N (max J j) := by
      intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨h3,max_lt h4 h2⟩
    exact (by exact_mod_cast Finset.card_le_card hs : _ ≤ ((levelTail N (max J j)).card:ℝ)).trans
      (levelTail_geometric N (max J j) hN)
  have hC : 0 ≤ (N:ℝ)*roughBandConstant := by
    unfold roughBandConstant
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hsum : (∑ j ∈ Finset.range K,(1/2:ℝ)^(max J j)) ≤ ((J:ℝ)+2)*(1/2:ℝ)^J := by
    by_cases hk : J ≤ K
    · have hu : Finset.range K = Finset.range J ∪ Finset.Ico J K := by
        ext i; simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range J) (Finset.Ico J K) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        have := Finset.mem_range.mp hi
        have := Finset.mem_Ico.mp hj
        omega
      rw [hu,Finset.sum_union hd]
      have h1 : (∑ j ∈ Finset.range J,(1/2:ℝ)^(max J j)) = (J:ℝ)*(1/2:ℝ)^J := by
        rw [show (∑ j ∈ Finset.range J,(1/2:ℝ)^(max J j)) =
            ∑ _j ∈ Finset.range J,(1/2:ℝ)^J from
          Finset.sum_congr rfl (fun j hj => by rw [max_eq_left (Finset.mem_range.mp hj).le])]
        simp [nsmul_eq_mul]
      have h2 : (∑ j ∈ Finset.Ico J K,(1/2:ℝ)^(max J j)) ≤ 2*(1/2:ℝ)^J := by
        rw [show (∑ j ∈ Finset.Ico J K,(1/2:ℝ)^(max J j)) =
            ∑ j ∈ Finset.Ico J K,(1/2:ℝ)^j from
          Finset.sum_congr rfl (fun j hj => by rw [max_eq_right (Finset.mem_Ico.mp hj).1])]
        exact geometric_Ico_le J K
      rw [h1]
      nlinarith only [h2]
    · calc
        _ = ∑ _j ∈ Finset.range K,(1/2:ℝ)^J := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [max_eq_left (by have := Finset.mem_range.mp hj; omega)]
        _ = (K:ℝ)*(1/2:ℝ)^J := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ J+2 by omega)) (by positivity)
  calc
    _ = ∑ j ∈ Finset.range K, (((levelTail N J).filter (fun m => j < bandLevel m.minFac)).card:ℝ) :=
      level_sum_eq_tail_counts _ _ _ hlevel
    _ ≤ ∑ j ∈ Finset.range K,(N:ℝ)*roughBandConstant*(1/2:ℝ)^(max J j) :=
      Finset.sum_le_sum (fun j _ => hrow j)
    _ = (N:ℝ)*roughBandConstant*(∑ j ∈ Finset.range K,(1/2:ℝ)^(max J j)) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum hC
      nlinarith only [h]

/-- Far charges beyond any prescribed band have a geometric tail even
if every integer is treated as a prime. -/
theorem farBand_tail_le (N J : ℕ) :
    (∑ p ∈ (Finset.Icc 2 N).filter (fun p => J < bandLevel p),
       1/(cutoff p:ℝ)) ≤ 2*(1/2:ℝ)^J := by
  classical
  let P := (Finset.Icc 2 N).filter (fun p => J < bandLevel p)
  let K := Finset.Ico J (N+1)
  have hrow : ∀ p ∈ P, 1/(cutoff p:ℝ) =
      ∑ k ∈ K, if bandLevel p = k then 1/(cutoff p:ℝ) else 0 := by
    intro p hp
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hp
    have hmem : bandLevel p ∈ K := Finset.mem_Ico.mpr
      ⟨hj.le, by have h := bandLevel_le (Finset.mem_Icc.mp hi).2; omega⟩
    symm
    calc
      _ = (if bandLevel p = bandLevel p then 1/(cutoff p:ℝ) else 0) := by
        apply Finset.sum_eq_single (bandLevel p)
        · intro k _ hne
          simp [Ne.symm hne]
        · intro hn
          exact (hn hmem).elim
      _ = _ := by simp
  have hband (k : ℕ) :
      (∑ p ∈ P.filter (fun p => bandLevel p = k), 1/(cutoff p:ℝ)) ≤ (1/2:ℝ)^k := by
    let S := P.filter (fun p => bandLevel p = k)
    have hs : S ⊆ Finset.Ico (bandBase k) (bandBase (k+1)) := by
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      have hl := bandLevel_lower (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have hu := bandLevel_upper p
      rw [h2] at hl hu
      exact Finset.mem_Ico.mpr ⟨hl,hu⟩
    change (∑ p ∈ S, 1/(cutoff p:ℝ)) ≤ _
    calc
      _ = ∑ p ∈ S,1/((p*2^(2*k):ℕ):ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [cutoff,(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ p ∈ Finset.Ico (bandBase k) (bandBase (k+1)),1/((p*2^(2*k):ℕ):ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ ≤ _ := far_band_budget k
  change (∑ p ∈ P,1/(cutoff p:ℝ)) ≤ _
  calc
    _ = ∑ p ∈ P,∑ k ∈ K,if bandLevel p = k then 1/(cutoff p:ℝ) else 0 :=
      Finset.sum_congr rfl hrow
    _ = ∑ k ∈ K,∑ p ∈ P,if bandLevel p = k then 1/(cutoff p:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ K,(1/2:ℝ)^k := by
      apply Finset.sum_le_sum
      intro k _
      rw [←Finset.sum_filter]
      exact hband k
    _ ≤ _ := geometric_Ico_le J (N+1)

theorem finiteTail_le (N J : ℕ) (hN : 4 ≤ N) :
    (∑ p ∈ (primesThrough N).filter (fun p => J < bandLevel p),
       chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (cutoff p))
      ≤ (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J := by
  classical
  let P := (primesThrough N).filter (fun p => J < bandLevel p)
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hfar : (∑ p ∈ P,1/(cutoff p:ℝ)) ≤ 2*(1/2:ℝ)^J := by
    apply le_trans _ (farBand_tail_le N J)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1,hp2⟩
    · intro p _ _
      positivity
  have hgrp : (∑ p ∈ P,(ownerCount N p:ℝ)*(bandLevel p:ℝ)) =
      ∑ m ∈ levelTail N J,(bandLevel m.minFac:ℝ) := by
    let g : ℕ→ℝ := fun p => if J < bandLevel p then (bandLevel p:ℝ) else 0
    have h := owner_group_sum N g
    unfold g at h
    rw [←Finset.sum_filter] at h
    simp_rw [mul_ite,mul_zero] at h
    rw [←Finset.sum_filter] at h
    exact h.symm
  have hnear : (∑ p ∈ P, ((ownerCount N p:ℝ)/(N:ℝ)) *
      (∑ d ∈ Finset.Ico p (cutoff p),1/(d:ℝ))) ≤
        2*roughBandConstant*((J:ℝ)+2)*(1/2:ℝ)^J := by
    calc
      _ ≤ ∑ p ∈ P,((ownerCount N p:ℝ)/(N:ℝ))*(2*(bandLevel p:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact mul_le_mul_of_nonneg_left (near_harmonic_budget hpr.pos) (by positivity)
      _ = 2/(N:ℝ)*(∑ p ∈ P,(ownerCount N p:ℝ)*(bandLevel p:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = 2/(N:ℝ)*(∑ m ∈ levelTail N J,(bandLevel m.minFac:ℝ)) := by rw [hgrp]
      _ ≤ 2/(N:ℝ)*((N:ℝ)*roughBandConstant*((J:ℝ)+2)*(1/2:ℝ)^J) :=
        mul_le_mul_of_nonneg_left (levelTail_weighted_le N J hN) (by positivity)
      _ = _ := by field_simp [hNr.ne']
  change (∑ p ∈ P,chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (cutoff p)) ≤ _
  unfold chargeCost
  rw [Finset.sum_add_distrib]
  linarith only [hfar,hnear]

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.bandLevel_gt_iff
#print axioms Erdos460.CutoffOptimizer.levelTail_weighted_le
#print axioms Erdos460.CutoffOptimizer.farBand_tail_le
#print axioms Erdos460.CutoffOptimizer.finiteTail_le
