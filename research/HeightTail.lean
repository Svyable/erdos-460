import research.HeightCharge

open Finset
namespace Erdos460.HeightCharge
open SixReturns

/-- The short prefix may be adversarial, including an entire CRT trap. -/
noncomputable def late (n s Y : ℕ) (A : Finset ℕ) :=
  (hard n s (n-2) A).filter fun p => Y < p

private theorem split_cost (n s Y : ℕ) (A : Finset ℕ) :
    mass s (hard n s (n-2) A) ≤ mass 0 (ps Y) + mass s (late n s Y A) := by
  classical
  let P := hard n s (n-2) A
  have sub : late n s Y A ⊆ P := filter_subset _ _
  have t : mass s (P \ late n s Y A) + mass s (late n s Y A) = mass s P := by
    unfold mass
    exact sum_sdiff sub
  change mass s P ≤ _
  rw [← t]
  apply add_le_add _ le_rfl
  have map : P \ late n s Y A ⊆ ps Y := by
    intro p hp
    obtain ⟨r,u⟩ := mem_sdiff.mp hp
    have le : p ≤ Y := le_of_not_gt fun l => u (mem_filter.mpr ⟨r,l⟩)
    obtain ⟨pr,_⟩ := (mem_filter.mp (mem_filter.mp (mem_filter.mp r).1).1).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,le⟩,pr⟩
  apply le_trans (b := mass 0 (P \ late n s Y A))
  · unfold mass
    apply sum_le_sum
    intro p hp
    have pos := (mem_filter.mp (map hp)).2.pos
    rw [zero_add]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_left p s)
  · exact sum_le_sum_of_subset_of_nonneg map (by intros; positivity)

theorem beyond_polylog (a : ℕ) (ha : 0 < a) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
        C < weight n A + mass s (late n s ((Nat.log 2 n)^a) A) := by
  obtain ⟨B,hB⟩ := prime_bound
  let c := Real.log 2 / 2
  have cp : 0 < c := by unfold c; exact half_pos (Real.log_pos (by norm_num))
  let F := 200*C + 102*B + 101*(Real.log a + Real.log 202) + 10400 - Real.log c
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (2*F))
  refine ⟨2^(k+4),?_⟩
  intro n hn A G
  let L := Nat.log 2 n
  let Y := L^a
  let D := n-2
  let s := n%2
  have hs : s ≤ 1 := by unfold s; omega
  refine ⟨s,hs,by unfold s; omega,?_⟩
  have hl : k+4 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have nn : 16 ≤ n := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ k+4 by omega)) hn
  have dn : 3 ≤ D := by unfold D; omega
  have hi : s+D < n := by unfold D; omega
  have ly : L ≤ Y := Nat.le_self_pow ha.ne' _
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have lg : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have large : 2*F < Real.log L := by
    apply (Real.lt_log_iff_exp_lt lp).mpr
    exact hk.trans_le (by exact_mod_cast (show k ≤ L by omega))
  have cmp : Real.log L + Real.log c ≤ Real.log (Real.log D) := by
    rw [← Real.log_mul lp.ne' cp.ne']
    apply Real.log_le_log (by positivity)
    have le : 2^L ≤ D^2 := by
      apply (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans
      unfold D
      have hn2 : n = n-2+2 := by omega
      nlinarith only [hn2,show 3 ≤ n-2 by omega]
    have r := Real.log_le_log (by positivity : (0:ℝ) < 2^L)
      (by exact_mod_cast le : (2:ℝ)^L ≤ (D:ℝ)^2)
    rw [Real.log_pow,Real.log_pow] at r
    norm_num at r
    unfold c
    linarith
  have short : Real.log (Real.log Y) ≤ Real.log a + Real.log 202 + Real.log L / 202 := by
    have z := Real.log_le_sub_one_of_pos (div_pos lg (by norm_num : (0:ℝ)<202))
    rw [Real.log_div lg.ne' (by norm_num)] at z
    unfold Y
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) lg.ne']
    linarith
  have l := (abs_le.mp (hB D (by omega))).1
  have y := (abs_le.mp (hB Y (by omega))).2
  have u := supply (s := s) (D := D) (by omega : s < n)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by change 4 ≤ L; omega)
  have mono : mass 0 (ps L) ≤ mass 0 (ps Y) := by
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    obtain ⟨i,r⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp i).1,(mem_Ioc.mp i).2.trans ly⟩,r⟩
  have b := ledger G hs dn hi
  have d := distant_charge G hi
  have w := split_cost n s Y A
  have t : 0 ≤ mass s (late n s Y A) := by unfold mass; positivity
  change C < weight n A + mass s (late n s Y A)
  unfold F at large
  change mass 0 (ps D) ≤ mass 0 (ps L) + 1 + mass 0 (sources n s D) at u
  change mass s (hard n s D A) ≤ _ at w
  linarith only [large,cmp,short,l,y,u,mono,b,d,w,t]

end Erdos460.HeightCharge
#print axioms Erdos460.HeightCharge.beyond_polylog
