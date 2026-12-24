import Oscillation

open Finset
namespace Erdos460.IntermediateLoss

/-- A fixed center blocks the entire indicated age range in either scan. -/
theorem center_blocks {Q y : ℕ} (tall : y+2 < Q)
    (div : ∀ q : ℕ, 0 < q → q ≤ y → q ∣ Q)
    {b : Bool} {A : Finset ℕ} (G : Greedy b (Q+1) A)
    {m : ℕ} (lo : 2 ≤ Q-m) (hi : Q-m ≤ y) : m ∉ A := by
  classical
  have one : Q ∈ roughSet (Q+1) := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  intro hm
  have cop := G.1.2 hm (rough_forced G one) (show m ≠ Q by omega)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show Q-m ≠ 1 by omega)
  have hQ := div p hp.pos ((Nat.le_of_dvd (by omega) hd).trans hi)
  have h := Nat.dvd_sub hQ hd
  rw [show Q-(Q-m) = m by omega] at h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hQ⟩) cop

/-- At every positive multiple Q of one period, an arbitrary bounded
deletion from the preliminary supply leaves arbitrarily large rejected
mass. The marks were forced two steps earlier. Their least factor is
exactly the final age minus one. -/
theorem masked_loss (H : ℕ) (h : 0 < H) (C B : ℝ) :
    ∃ y M : ℕ, 0 < M ∧ ∀ Q : ℕ, M ∣ Q → M ≤ Q →
      ∃ S : Finset ℕ,
        (∀ m ∈ S, m ∈ roughSet (Q-1) ∧ H < Q-m ∧ Q-m ≤ y ∧
          (Q-m).Prime ∧ Q-m ∣ m ∧
          ∀ b A, Greedy b (Q+1) A → m ∉ A) ∧
        ∀ F : Finset ℕ, weight (Q+1) F ≤ B → C < weight (Q+1) (S \ F) := by
  classical
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (2*(C+B) + ∑ p ∈ range (H+1), 1/(p:ℝ))
  let P := (Icc 3 y).filter Nat.Prime
  let S := P \ (P ∩ range (H+1))
  have big : 2*(C+B) < ∑ p ∈ S, 1/(p:ℝ) := by
    have u := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ range (H+1) from inter_subset_right) (by intros; positivity)
    have e := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ P from inter_subset_left)
    change _ < ∑ p ∈ P, 1/(p:ℝ) at hy
    unfold S
    linarith
  let M := (y+3).factorial
  refine ⟨y,M,Nat.factorial_pos _,?_⟩
  intro Q hMQ hM
  have tall : y+2 < Q := by
    have hh : y+3 ≤ M := Nat.self_le_factorial _
    omega
  have div : ∀ q : ℕ, 0 < q → q ≤ y → q ∣ Q :=
    fun q pos le => (Nat.dvd_factorial pos (by omega : q ≤ y+3)).trans hMQ
  have spec : ∀ p ∈ S, p.Prime ∧ H < p ∧ p ≤ y := by
    intro p a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨b,c⟩ := mem_filter.mp u
    exact ⟨c,lt_of_not_ge fun l => v (mem_inter.mpr ⟨u,mem_range.mpr (by omega)⟩),
      (mem_Icc.mp b).2⟩
  let f := fun p => Q-p
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro p a q b e
    have := (spec p a).2.2
    have := (spec q b).2.2
    unfold f at e
    omega
  let T := S.image f
  refine ⟨T,?_,?_⟩
  · intro m hm
    obtain ⟨p,a,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,l,u⟩ := spec p a
    have pm := Nat.dvd_sub (div p pr.pos u) (dvd_refl p)
    unfold f
    rw [show Q-(Q-p)=p by omega]
    refine ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩,l,u,pr,pm,?_⟩
    · intro q pq qm
      by_contra z
      have d := Nat.dvd_sub (div q pq.pos (by omega)) qm
      rw [show Q-(Q-p)=p by omega] at d
      have := (pr.dvd_iff_eq pq.ne_one).mp d
      omega
    · intro b A G
      exact center_blocks tall div G (by omega) (by omega)
  · have lower : (∑ p ∈ S, 1/(p:ℝ))/2 ≤ weight (Q+1) T := by
      unfold weight T
      rw [sum_image inj,sum_div]
      apply sum_le_sum
      intro p a
      obtain ⟨_,l,u⟩ := spec p a
      have hpR : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      rw [div_div,show Q+1-f p=p+1 by unfold f; omega,Nat.cast_add,Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    intro F hF
    have sub : weight (Q+1) (T ∩ F) ≤ weight (Q+1) F := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intros; positivity
    have eq : weight (Q+1) (T \ F) + weight (Q+1) (T ∩ F) = weight (Q+1) T := by
      unfold weight
      have diff : T \ F = T \ (T ∩ F) := by ext; simp <;> tauto
      rw [diff]
      exact sum_sdiff inter_subset_left
    linarith only [lower,big,hF,sub,eq]

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.center_blocks
#print axioms Erdos460.IntermediateLoss.masked_loss
