module
public import RoughLongBand
public import ProblemSpec

@[expose] public section
open scoped BigOperators
namespace Erdos460.AdmissibleTail

open Erdos460.RoughLongBand

/-- Small least prime factors cannot be reused in a pairwise coprime set. -/
theorem small_owners_card (A : Finset ℕ) (hA : (A : Set ℕ).Pairwise Nat.Coprime)
    (z : ℕ) :
    (A.filter (fun m => m ≠ 1 ∧ m.minFac ≤ z)).card ≤ z := by
  classical
  let B := A.filter (fun m => m ≠ 1 ∧ m.minFac ≤ z)
  have hh : B.card ≤ (Finset.Icc 1 z).card := by
    apply Finset.card_le_card_of_injOn Nat.minFac
    · intro m hm
      have hb := Finset.mem_filter.mp (show m ∈ B from hm)
      exact Finset.mem_Icc.mpr ⟨(Nat.minFac_prime hb.2.1).pos, hb.2.2⟩
    · intro m hm t ht he
      have hmA := Finset.mem_filter.mp (show m ∈ B from hm)
      have htA := Finset.mem_filter.mp (show t ∈ B from ht)
      by_contra hne
      have hc : Nat.Coprime m t := hA hmA.1 htA.1 hne
      have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (he.symm ▸ Nat.minFac_dvd t)
      rw [hc.gcd_eq_one] at hd
      exact (Nat.minFac_prime hmA.2.1).not_dvd_one hd
  exact hh.trans (by rw [Nat.card_Icc]; omega)

/-- In a genuine translated interval, every admissible point either spends a
unique small prime or belongs to the same sifted interval as rough points. -/
theorem interval_card_le (A : Finset ℕ) (hA : (A : Set ℕ).Pairwise Nat.Coprime)
    (L Y z : ℕ) (hI : A ⊆ Finset.Icc L (L + Y)) :
    A.card ≤ z + (siftedInterval L Y (z : ℝ)).card := by
  classical
  let bad := A.filter (fun m => m ≠ 1 ∧ m.minFac ≤ z)
  have hsub : A ⊆ bad ∪ siftedInterval L Y (z : ℝ) := by
    intro m hm
    by_cases hb : m ≠ 1 ∧ m.minFac ≤ z
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm, hb⟩))
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hI hm, ?_⟩
      intro p hp hpz hd
      have hm1 : m ≠ 1 := by
        intro e
        exact hp.not_dvd_one (e ▸ hd)
      have hpz' : p ≤ z := by exact_mod_cast hpz
      exact hb ⟨hm1, (Nat.minFac_le_of_dvd hp.two_le hd).trans hpz'⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (small_owners_card A hA z) _))

/-- The analytic upper sieve now applies to any admissible family, without
asserting that the greedy rule has enough survivors. -/
theorem interval_sieve_bound (A : Finset ℕ) (hA : (A : Set ℕ).Pairwise Nat.Coprime)
    (L Y z : ℕ) (hI : A ⊆ Finset.Icc L (L + Y))
    (hL : 1 ≤ L) (hY : 1 ≤ Y) (hz : 1 < z) :
    (A.card : ℝ) ≤ z + (2 * Y / Real.log z + 5 * z * (1 + Real.log z) ^ 3) := by
  have hc : (A.card : ℝ) ≤ z + ((siftedInterval L Y (z : ℝ)).card : ℝ) := by
    exact_mod_cast interval_card_le A hA L Y z hI
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  exact hc.trans (add_le_add_right (siftedInterval_card_le L Y hL hY hz') (z : ℝ))

/-- Generic endpoint transfer, with the uniform tail estimate left explicit. -/
theorem diverges_iff_prefix (b : Bool) (w u : ℕ → Finset ℕ → ℝ) (D : ℝ)
    (hle : ∀ n A, Greedy b n A → u n A ≤ w n A)
    (hupper : ∀ n A, Greedy b n A → w n A ≤ u n A + D) :
    ProblemSpec.Diverges b w ↔ ProblemSpec.Diverges b u := by
  constructor
  · intro h C
    obtain ⟨K, hK⟩ := h (C + D)
    refine ⟨K, ?_⟩
    intro n hn A hg
    linarith [hK n hn A hg, hupper n A hg]
  · intro h C
    obtain ⟨K, hK⟩ := h C
    exact ⟨K, fun n hn A hg => (hK n hn A hg).trans_le (hle n A hg)⟩


/-- The upper half of the dyadic argument, independent of how shell counts
are obtained. Uniform bounds on the finite initial shells are kept explicit. -/
theorem sum_long_shell_budgets (B : ℕ → ℝ) (c : ℝ) (k₀ n : ℕ)
    (hk₀ : 1 ≤ k₀) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsmall : ∀ k < k₀, B k ≤ 1)
    (hlarge : ∀ k, k₀ ≤ k → B k ≤ c * (1 / (k : ℝ))) :
    ∑ k ∈ longShells ε n, B k ≤ (k₀ : ℝ) + c * (1 + Real.log 2 + Real.log (1 / ε)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (longShells ε n) (fun k => k < k₀)]
  have hs : ∑ k ∈ (longShells ε n).filter (fun k => k < k₀), B k ≤ (k₀ : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ (longShells ε n).filter (fun k => k < k₀), (1 : ℝ) :=
        Finset.sum_le_sum (fun k hk => hsmall k (Finset.mem_filter.mp hk).2)
      _ = (((longShells ε n).filter (fun k => k < k₀)).card : ℝ) := by simp
      _ ≤ (k₀ : ℝ) := by
        have hsub : (longShells ε n).filter (fun k => k < k₀) ⊆ Finset.range k₀ :=
          fun _ hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range k₀).le
  have hl : ∑ k ∈ (longShells ε n).filter (fun k => ¬ k < k₀), B k ≤
      c * (1 + Real.log 2 + Real.log (1 / ε)) := by
    calc
      _ ≤ ∑ k ∈ (longShells ε n).filter (fun k => ¬ k < k₀), c * (1 / (k : ℝ)) :=
        Finset.sum_le_sum (fun k hk => hlarge k (Nat.le_of_not_gt (Finset.mem_filter.mp hk).2))
      _ = c * ∑ k ∈ (longShells ε n).filter (fun k => ¬ k < k₀), (1 : ℝ) / k := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        simpa only [not_lt] using
          mul_le_mul_of_nonneg_left (band_sum_le hε hε₁ n k₀ hk₀) hc
  exact add_le_add hs hl

end Erdos460.AdmissibleTail

#print axioms Erdos460.AdmissibleTail.small_owners_card
#print axioms Erdos460.AdmissibleTail.interval_card_le
#print axioms Erdos460.AdmissibleTail.interval_sieve_bound
#print axioms Erdos460.AdmissibleTail.diverges_iff_prefix

#print axioms Erdos460.AdmissibleTail.sum_long_shell_budgets
