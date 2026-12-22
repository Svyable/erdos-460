import research.FutureTransfer
open Finset
namespace Erdos460.PowerWindow
open SixReturns

def Link (n s p m : ℕ) : Prop :=
  m < n-(s+p) ∧ ¬ Nat.Coprime m (n-(s+p))

noncomputable def load (n s m : ℕ) (P : Finset ℕ) : ℝ :=
  open Classical in mass s (P.filter fun p => Link n s p m)

noncomputable def crowded (n s : ℕ) (A P : Finset ℕ) (B : ℝ) :=
  open Classical in P.filter fun p =>
    ∀ m ∈ A, Link n s p m → B * (1 / ((n-m:ℕ):ℝ)) < load n s m P

theorem pay (n s : ℕ) (A P : Finset ℕ) (B : ℝ) (hb : 0 ≤ B) :
    mass s P ≤ mass s (crowded n s A P B) + B * weight n A := by
  classical
  let w := fun p : ℕ => (1:ℝ)/((s+p:ℕ):ℝ)
  let U := P \ crowded n s A P B
  let F := fun m p => Link n s p m ∧ load n s m P ≤ B * (1 / ((n-m:ℕ):ℝ))
  have cover : mass s U ≤ ∑ m ∈ A, mass s (U.filter (F m)) := by
    unfold mass
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    have no : ¬ ∀ m ∈ A, Link n s p m → B * (1 / ((n-m:ℕ):ℝ)) < load n s m P :=
      fun h => b (mem_filter.mpr ⟨a,h⟩)
    push Not at no
    obtain ⟨m,hm,t,e⟩ := no
    have u := single_le_sum (f := fun j => if F j p then w p else 0)
      (fun j _ => by unfold w; split <;> positivity) hm
    rwa [ite_eq_left (show F m p from ⟨t,e⟩)] at u
  have c : mass s U ≤ B * weight n A := by
    apply cover.trans
    rw [weight,mul_sum]
    apply sum_le_sum
    intro m _
    by_cases a : (U.filter (F m)).Nonempty
    · obtain ⟨p,hp⟩ := a
      apply le_trans _ (show load n s m P ≤ _ from (mem_filter.mp hp).2.2)
      unfold load mass
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro r hr
      obtain ⟨u,v⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(mem_sdiff.mp u).1,v.1⟩
    · rw [not_nonempty_iff_eq_empty.mp a,mass,sum_empty]
      positivity
  have t : mass s U + mass s (crowded n s A P B) = mass s P := by
    unfold mass
    exact sum_sdiff (show crowded n s A P B ⊆ P from filter_subset _ _)
  linarith

theorem every_route (K : ℕ) (hk : 0 < K) (B C : ℝ) (hb : 0 ≤ B) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let D := (Nat.log 2 n)^a
      let P := live true n s D (D^K) A
      let U := crowded n s A P B
      C < weight n A + mass s U ∧
        ∀ p ∈ U, (∃ m ∈ A \ roughSet n, Link n s p m) ∧
          ∀ m ∈ A, Link n s p m → B * (1 / ((n-m:ℕ):ℝ)) < load n s m P := by
  classical
  obtain ⟨a,N,ha,h⟩ := transfer K hk ((1+B)*C)
  refine ⟨a,N,ha,?_⟩
  intro n hn A G
  obtain ⟨s,hs,e,_,_,v⟩ := h n hn A G
  let D := (Nat.log 2 n)^a
  let P := live true n s D (D^K) A
  let U := crowded n s A P B
  refine ⟨s,hs,e,?_,?_⟩
  · have t : (1+B)*C < weight n A + mass s P := v true
    have u : 0 ≤ mass s U := by unfold mass; positivity
    have z : mass s P ≤ mass s U + B * weight n A := pay n s A P B hb
    change C < weight n A + mass s U
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+B)
    nlinarith [mul_nonneg hb u]
  intro p hp
  obtain ⟨r,g⟩ := mem_filter.mp hp
  obtain ⟨q,key,m,hm,l,d⟩ := later_of_live r
  obtain ⟨pr,t,_⟩ := Nat.mem_primeFactors.mp key.1
  exact ⟨⟨m,hm,l,Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pr,d,t⟩⟩,g⟩

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.pay
#print axioms Erdos460.PowerWindow.every_route
