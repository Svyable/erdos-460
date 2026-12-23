import research.EscapeOwners

open Finset
namespace Erdos460.PowerWindow
open SixReturns

/-- All selected marks sharing a prime, on either side of the probe. -/
noncomputable def hits (n s : ℕ) (P V : Finset ℕ) :=
  open Classical in P.filter fun p => ∃ m ∈ V, ¬ Nat.Coprime m (n-(s+p))

noncomputable def inside (n s : ℕ) (A P T : Finset ℕ) :=
  open Classical in P.filter fun p =>
    ∀ m ∈ A, ¬ Nat.Coprime m (n-(s+p)) → m ∈ T

/-- Optimize a single finite cut. The surviving rows simultaneously
pay every subset of the retained owners, counting each row only once. -/
theorem reverse_cut (n s : ℕ) (A P : Finset ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ T ⊆ A, let U := inside n s A P T;
      mass s P ≤ mass s U + b * weight n A ∧
      ∀ V ⊆ T, b * weight n V ≤ mass s (hits n s U V) := by
  classical
  let f := fun T => mass s (inside n s A P T) - b * weight n T
  obtain ⟨T,hT,opt⟩ := exists_max_image A.powerset f ⟨A,mem_powerset.mpr (by intro i hi; exact hi)⟩
  have ta := mem_powerset.mp hT
  let U := inside n s A P T
  refine ⟨T,ta,?_,?_⟩
  · have a : inside n s A P A = P := by
      ext p
      simp only [inside,mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h,fun _ hm _ => hm⟩⟩
    have c := opt A (mem_powerset.mpr (by intro i hi; exact hi))
    unfold f at c
    rw [a] at c
    linarith only [c,mul_nonneg hb (ProblemSpec.weight_nonneg n T)]
  intro V hv
  have c := opt (T \ V) (mem_powerset.mpr (by intro i hi; exact ta (mem_sdiff.mp hi).1))
  have e : inside n s A P (T \ V) = U \ hits n s U V := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,g⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,fun m hm d => (mem_sdiff.mp (g m hm d)).1⟩,?_⟩
      intro t
      obtain ⟨_,m,hm,d⟩ := mem_filter.mp t
      exact (mem_sdiff.mp (g m (ta (hv hm)) d)).2 hm
    · intro hp
      obtain ⟨a,g⟩ := mem_sdiff.mp hp
      obtain ⟨r,h⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨r,fun m hm d => mem_sdiff.mpr ⟨h m hm d,
        fun v => g (mem_filter.mpr ⟨a,m,v,d⟩)⟩⟩
  have x : mass s (U \ hits n s U V) + mass s (hits n s U V) = mass s U := by
    unfold mass
    exact sum_sdiff (show hits n s U V ⊆ U from filter_subset _ _)
  have y : weight n (T \ V) + weight n V = weight n T := by
    unfold weight
    exact sum_sdiff hv
  unfold f at c
  rw [e,← y,mul_add] at c
  change b * weight n V ≤ mass s (hits n s U V)
  unfold U at *
  linarith only [c,x]

/-- At a bounded full endpoint there is a large family closed under
all selected neighbors, with expansion in the reverse direction. -/
theorem obstruction (B : ℕ) (R C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A, Greedy true n A → weight n A ≤ R →
      ∃ s ≤ 1, 2 ∣ n-s ∧ ∀ S ⊆ Icc 1 n, S.card ≤ tower (level n) →
        let P := freeRows n s (tower (400*level n)) (tower (level n+2)) A S B
        ∃ T ⊆ A, let U := inside n s A P T;
          C < mass s U ∧ ∀ V ⊆ T, B * weight n V ≤ mass s (hits n s U V) := by
  obtain ⟨N,h⟩ := escape B (R+C+B*R)
  refine ⟨N,?_⟩
  intro n hn A G low
  obtain ⟨s,hs,e,u⟩ := h n hn A G
  refine ⟨s,hs,e,?_⟩
  intro S sub size
  let P := freeRows n s (tower (400*level n)) (tower (level n+2)) A S B
  have t : R+C+B*R < weight n A + mass s P := u S sub size
  obtain ⟨T,a,c,d⟩ := reverse_cut n s A P B (by positivity)
  refine ⟨T,a,?_,d⟩
  change C < mass s (inside n s A P T)
  linarith only [t,c,low,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) B)]

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.reverse_cut
#print axioms Erdos460.PowerWindow.obstruction
