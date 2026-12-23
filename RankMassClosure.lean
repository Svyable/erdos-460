import RankLeastFactorMass

/-! Research candidate; kernel replay pending.
The arithmetic supply premise is not proved here. -/
namespace Erdos460.RankMassClosure
open Finset

/-- Disjoint translated certificates, all at the same endpoint. -/
theorem disjoint_mass_lower (n : ℕ) (J : Finset ℕ)
    (S : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hs : ∀ j ∈ J, S j ⊆ Erdos460.roughSet n)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ j ∈ J, L j ≤ Erdos460.weight n (S j)) :
    (∑ j ∈ J, L j) ≤ Erdos460.weight n (Erdos460.roughSet n) := by
  classical
  have hu : J.biUnion S ⊆ Erdos460.roughSet n := by
    intro m hm
    obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp hm
    exact hs j hj hmem
  calc
    (∑ j ∈ J, L j) ≤ ∑ j ∈ J, Erdos460.weight n (S j) :=
      Finset.sum_le_sum hl
    _ = Erdos460.weight n (J.biUnion S) := by
      unfold Erdos460.weight
      rw [Finset.sum_biUnion]
      exact hd
    _ ≤ Erdos460.weight n (Erdos460.roughSet n) :=
      ChowlaAdapter.certified_subset_mass n _ hu

/-- The single remaining uniform arithmetic supply premise. -/
def Supply : Prop :=
  ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    ∃ (J : Finset ℕ) (S : ℕ → Finset ℕ) (L : ℕ → ℝ),
      (∀ j ∈ J, S j ⊆ Erdos460.roughSet n) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ j ∈ J, L j ≤ Erdos460.weight n (S j)) ∧
      C < ∑ j ∈ J, L j

theorem closure (h : Supply) :
    Erdos460.ProblemSpec.RoughDiverges true := by
  apply ChowlaAdapter.rough_target_of_mass
  intro C
  obtain ⟨N, hN⟩ := h C
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨J, S, L, hs, hd, hl, hg⟩ := hN n hn
  exact lt_of_lt_of_le hg (disjoint_mass_lower n J S L hs hd hl)

/-- Every bounded endpoint constrains every disjoint certificate budget. -/
theorem inverse_budget (n : ℕ) (C : ℝ)
    (hb : Erdos460.weight n (Erdos460.roughSet n) ≤ C)
    (J : Finset ℕ) (S : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hs : ∀ j ∈ J, S j ⊆ Erdos460.roughSet n)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ j ∈ J, L j ≤ Erdos460.weight n (S j)) :
    (∑ j ∈ J, L j) ≤ C :=
  (disjoint_mass_lower n J S L hs hd hl).trans hb

end Erdos460.RankMassClosure

#print axioms Erdos460.RankMassClosure.disjoint_mass_lower
#print axioms Erdos460.RankMassClosure.closure
#print axioms Erdos460.RankMassClosure.inverse_budget
