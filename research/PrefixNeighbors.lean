import ProblemSpec

open Finset
namespace Erdos460.PrefixNeighbors
open ProblemSpec

noncomputable def bill (n x : ℕ) : ℝ :=
  (1 / ((n-x : ℕ) : ℝ)) / x.primeFactors.card

noncomputable def load (n m : ℕ) : ℝ := by
  classical
  exact ∑ x ∈ Ico 1 n, if m < x ∧ ¬ Nat.Coprime m x then bill n x else 0

noncomputable def total (n : ℕ) : ℝ := weight n (Ico 1 n)

noncomputable def keep (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  open Classical in A.filter fun m => load n m < total n * (1 / ((n-m : ℕ) : ℝ))

theorem capacity {n : ℕ} {A : Finset ℕ} (h : Admissible n A) :
    ∑ m ∈ A, load n m ≤ total n := by
  classical
  unfold load total weight
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [← sum_filter]
  let S := A.filter fun m => m < x ∧ ¬ Nat.Coprime m x
  have hx0 := (mem_Ico.mp hx).1
  have ex : ∀ m ∈ S, ∃ q ∈ x.primeFactors, q ∣ m := by
    intro m hm
    obtain ⟨q,pr,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hm).2.2
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨pr,e,by omega⟩,d⟩
  choose! f hf using ex
  have c : S.card ≤ x.primeFactors.card := by
    apply card_le_card_of_injOn f (fun m hm => (hf m hm).1)
    intro i hi j hj e
    by_contra ne
    have d := (hf i hi).2
    rw [e] at d
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,(Nat.mem_primeFactors.mp (hf j hj).1).1,d,(hf j hj).2⟩
      (h.2 (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (by unfold bill; positivity : 0 ≤ bill n x))
  unfold bill
  by_cases z : x.primeFactors.card = 0
  · rw [z,Nat.cast_zero,zero_mul]; positivity
  · rw [mul_div_cancel₀ _ (by exact_mod_cast z : (x.primeFactors.card:ℝ) ≠ 0)]

theorem trim {n : ℕ} {A : Finset ℕ} (h : Admissible n A) :
    weight n A ≤ weight n (keep n A) + 1 := by
  classical
  by_cases hn : 1 < n
  · have pos : 0 < total n := by
      unfold total weight
      apply sum_pos
      · intro x hx
        have := Nat.sub_pos_of_lt (mem_Ico.mp hx).2
        positivity
      · exact ⟨1,mem_Ico.mpr ⟨le_rfl,hn⟩⟩
    have b : total n * weight n (A \ keep n A) ≤ total n := by
      unfold weight
      rw [mul_sum]
      apply le_trans _ (capacity h)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := load n)
        (show A \ keep n A ⊆ A from sdiff_subset) (by
          intros; unfold load; apply sum_nonneg; intros; split
          · unfold bill; positivity
          · exact le_rfl))
      apply sum_le_sum
      intro m hm
      obtain ⟨a,b⟩ := mem_sdiff.mp hm
      exact le_of_not_gt fun t => b (mem_filter.mpr ⟨a,t⟩)
    have c : weight n (A \ keep n A) ≤ 1 :=
      le_of_mul_le_mul_left (by rwa [mul_one]) pos
    have e : weight n (A \ keep n A) + weight n (keep n A) = weight n A :=
      sum_sdiff (show keep n A ⊆ A from filter_subset _ _)
    linarith
  · have a : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun m hm => by
      have := mem_Ico.mp (h.1 hm); omega)
    simp [a,keep,weight]

theorem full_iff (b : Bool) :
    FullDiverges b ↔ Diverges b (fun n A => weight n (keep n A)) := by
  constructor
  · intro h C
    obtain ⟨K,k⟩ := h (C+1)
    refine ⟨K,fun n hn A G => ?_⟩
    linarith only [k n hn A G,trim G.1]
  · intro h C
    obtain ⟨K,k⟩ := h C
    refine ⟨K,fun n hn A G => lt_of_lt_of_le (k n hn A G) ?_⟩
    apply sum_le_sum_of_subset_of_nonneg (show keep n A ⊆ A from filter_subset _ _)
    intros; positivity

end Erdos460.PrefixNeighbors
#print axioms Erdos460.PrefixNeighbors.capacity
#print axioms Erdos460.PrefixNeighbors.trim
#print axioms Erdos460.PrefixNeighbors.full_iff
