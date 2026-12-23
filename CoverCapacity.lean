import Mathlib

open Finset
namespace CoverCapacity

theorem weighted_deficit (S U P : Finset ℕ) (w : ℕ → ℝ)
    (B : ℕ → Finset ℕ) (c : ℕ → ℝ)
    (hU : U ⊆ S)
    (hw : ∀ a, 0 ≤ w a)
    (hcover : S \ U ⊆ P.biUnion B)
    (hc : ∀ p ∈ P, (∑ a ∈ B p, w a) ≤ c p) :
    (∑ a ∈ S, w a) - (∑ p ∈ P, c p) ≤ ∑ a ∈ U, w a := by
  classical
  have hsplit : (∑ a ∈ S \ U, w a) + (∑ a ∈ U, w a) =
      ∑ a ∈ S, w a := Finset.sum_sdiff hU
  have h1 : (∑ a ∈ S \ U, w a) ≤ ∑ a ∈ P.biUnion B, w a :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover (fun a _ _ => hw a)
  have aux : ∀ Q : Finset ℕ, (∑ a ∈ Q.biUnion B, w a) ≤ ∑ p ∈ Q, ∑ a ∈ B p, w a := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert p Q hp ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hp]
      have hs : (∑ a ∈ (B p ∪ Q.biUnion B) \ B p, w a) +
          (∑ a ∈ B p, w a) = ∑ a ∈ B p ∪ Q.biUnion B, w a :=
        Finset.sum_sdiff Finset.subset_union_left
      have ht : (B p ∪ Q.biUnion B) \ B p ⊆ Q.biUnion B := by
        intro a ha
        obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp ha
        exact (Finset.mem_union.mp hu).resolve_left hn
      have hh := Finset.sum_le_sum_of_subset_of_nonneg ht (fun a _ _ => hw a)
      linarith
  have h2 := aux P
  have h3 := Finset.sum_le_sum hc
  linarith

end CoverCapacity
#print axioms CoverCapacity.weighted_deficit
