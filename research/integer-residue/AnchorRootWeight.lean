import AnchorPerturbation
import IntegerResidueDivergence

namespace Erdos460.IntegerResidue
open Acquisition
open scoped BigOperators

noncomputable def roots (n : ℕ) (S : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range n).filter
    (Root (fun d => Nat.Coprime (n-d) (n+1)) S)

/-- The direct source cost is bounded by one charge per prime factor
of the extra anchor. Descendant cost is NOT included in this bound. -/
theorem direct_root_weight {n : ℕ} {S : ℕ → Prop} (hg : Greedy n S) :
    (∑ d ∈ roots n S, 1 / (d : ℝ)) ≤
      ∑ q ∈ (Finset.range (n+2)).filter
        (fun q => Nat.Prime q ∧ q ∣ n+1), 1 / ((q-1 : ℕ) : ℝ) := by
  classical
  let R := roots n S
  have hex (d : ℕ) (hd : d ∈ R) :
      ∃ q, Acquisition.Prime q ∧ q ∣ n+1 ∧ q ∣ n-d ∧ q ≤ d+1 :=
    direct_root_prime hg (Finset.mem_filter.mp hd).2
  let q (d : ℕ) : ℕ := if hd : d∈R then Classical.choose (hex d hd) else 2
  have hq (d : ℕ) (hd : d ∈ R) :
      Acquisition.Prime (q d) ∧ q d ∣ n+1 ∧ q d ∣ n-d ∧ q d ≤ d+1 := by
    simpa [q,hd] using Classical.choose_spec (hex d hd)
  have hinj : Set.InjOn q (R : Set ℕ) := by
    intro d hd e he hh
    have hd' : d∈R := hd
    have he' : e∈R := he
    have h₁ := hq d hd'
    have h₂ := hq e he'
    exact root_prime_injective hg
      (Finset.mem_filter.mp hd').2.1 (Finset.mem_filter.mp he').2.1
      h₁.1 h₁.2.2.1 (by rw [hh]; exact h₂.2.2.1)
  have hsub : R.image q ⊆ (Finset.range (n+2)).filter
      (fun q => Nat.Prime q ∧ q ∣ n+1) := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    have h := hq d hd
    have hle := Nat.le_of_dvd (by omega : 0<n+1) h.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (prime_iff_nat _).mp h.1,h.2.1⟩
  calc
    _ ≤ ∑ d ∈ R, 1 / ((q d-1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h := hq d hd
      have hp := h.1.1
      have hl := h.2.2.2
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0<q d-1 by omega)
      · exact_mod_cast (show q d-1≤d by omega)
    _ = ∑ p ∈ R.image q, 1 / ((p-1 : ℕ) : ℝ) :=
      (Finset.sum_image (f := fun p : ℕ => 1 / ((p-1 : ℕ) : ℝ)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro p _ _
      positivity)

end Erdos460.IntegerResidue

#print axioms Erdos460.IntegerResidue.direct_root_weight
