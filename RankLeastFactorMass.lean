import ChowlaAdapter

/-! Candidate source, kernel replay pending.
Rank is the length of a supplied prime factorization, with multiplicity.
The minimum-factor certificate is checked against all prime divisors.
The uniform supply of certificates is an explicit open arithmetic premise.
No claim of resolution of 460(iii).
-/

namespace Erdos460.RankLeastFactorMass

open Finset

/-- Each certified translate contributes at least 1/U, regardless of
rank. The rank and least-factor constraints are retained at the same endpoint. -/
theorem mass_lower (n U : ℕ) (S : Finset ℕ)
    (rank least : ℕ → ℕ) (factors : ℕ → List ℕ)
    (hU : 0 < U)
    (h : ∀ m ∈ S,
      0 < m ∧ m < n ∧ n - m ≤ U ∧
      (factors m).prod = m ∧ (factors m).length = rank m ∧
      (∀ p ∈ factors m, p.Prime) ∧
      (least m).Prime ∧ least m ∣ m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → least m ≤ p) ∧
      n - m < least m) :
    (S.card : ℝ) / (U : ℝ) ≤
      Erdos460.weight n (Erdos460.roughSet n) := by
  have hs : ∀ m ∈ S, m ∈ Erdos460.roughSet n := by
    intro m hm
    obtain ⟨hm0, hmn, _, _, _, _, _, _, hmin, hlt⟩ := h m hm
    have he : n - (n - m) = m := by omega
    have hr := (ChowlaAdapter.rough_offset_iff n (n-m)
      (by omega) (by omega)).2
    rw [he] at hr
    apply hr
    intro p hp hd
    exact lt_of_lt_of_le hlt (hmin p hp hd)
  calc
    (S.card : ℝ) / (U : ℝ) =
        ∑ m ∈ S, (1 : ℝ) / (U : ℝ) := by
          simp [div_eq_mul_inv]
    _ ≤ Erdos460.weight n S := by
      unfold Erdos460.weight
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm0, hmn, hage, _⟩ := h m hm
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-m by omega)
      · exact_mod_cast hage
    _ ≤ Erdos460.weight n (Erdos460.roughSet n) :=
      ChowlaAdapter.certified_subset_mass n S hs

/-- A weighted budget on disjoint certified translates suffices.
The hard arithmetic input is the uniform growth of that budget. -/
theorem uniform_closure (S : ℕ → Finset ℕ)
    (hs : ∀ n m, m ∈ S n → m ∈ Erdos460.roughSet n)
    (hg : ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      C < Erdos460.weight n (S n)) :
    Erdos460.ProblemSpec.RoughDiverges true := by
  apply ChowlaAdapter.rough_target_of_mass
  intro C
  obtain ⟨N, hN⟩ := hg C
  exact ⟨N, fun n hn => lt_of_lt_of_le (hN n hn)
    (ChowlaAdapter.certified_subset_mass n (S n) (hs n))⟩

end Erdos460.RankLeastFactorMass

#print axioms Erdos460.RankLeastFactorMass.mass_lower
#print axioms Erdos460.RankLeastFactorMass.uniform_closure
