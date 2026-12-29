-- SPDX-License-Identifier: MIT
import Hybrid
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace Erdos460.Threshold
open Finset Acquisition ForcedDescent

open scoped Classical in
noncomputable def paid (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ)
    (G : ℕ → Prop) (i : ℕ) : ℕ :=
  ∑ d ∈ T i, if G d then w i d else 0

open scoped Classical in
noncomputable def mass (n : ℕ) (G : ℕ → Prop) : ℚ :=
  ∑ d ∈ range n, if 0 < d ∧ G d then 1 / (d : ℚ) else 0

variable {I P : Finset ℕ} {u τ : ℕ → ℕ} {T : ℕ → Finset ℕ}
  {G : ℕ → Prop} {H : ℕ → ℕ → ℕ → Prop} {n c D K : ℕ}
  {S : ℕ → Prop} {w : ℕ → ℕ → ℕ}

/-- A strict budget deficit prevents simultaneous underperformance.
The local thresholds b may differ, including zero on untested bands. -/
theorem no_simultaneous_drought (hu : Monotone u) (hc : Charges I P u τ T G H)
    (b : ℕ → ℕ)
    (surplus : (∑ i ∈ I, b i) + (∑ p ∈ P, I.sup (price T w H p)) <
      ∑ i ∈ I, ∑ d ∈ T i, w i d) :
    ∃ i ∈ I, b i < paid T w G i := by
  classical
  by_contra! bad
  apply (Nat.not_le_of_lt surplus)
  apply le_trans _ (Nat.add_le_add (sum_le_sum bad) (joint_loss hu hc w))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold paid loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases h : G d <;> simp [h]

theorem mass_bound (hu : Monotone u) (hc : Charges I P u τ T G H)
    (grid : ∀ i ∈ I, ∀ d ∈ T i, Inside u i d ∧ d < n)
    (pos : 0 < D) (rate : ∀ i ∈ I, ∀ d ∈ T i, w i d * d ≤ D)
    (supply : K * D + (∑ p ∈ P, I.sup (price T w H p)) ≤
      ∑ i ∈ I, ∑ d ∈ T i, w i d) : (K : ℚ) ≤ mass n G := by
  classical
  have lower : K * D ≤ ∑ i ∈ I, paid T w G i := by
    have h := joint_loss hu hc w
    have e : (∑ i ∈ I, paid T w G i) + (∑ i ∈ I, loss T w G i) =
        ∑ i ∈ I, ∑ d ∈ T i, w i d := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold paid loss
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      by_cases hg : G d <;> simp [hg]
    omega
  have disj : (I : Set ℕ).PairwiseDisjoint T := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨d,hd⟩
    obtain ⟨h1,h2⟩ := mem_inter.mp hd
    exact unique_band hu (grid i hi d h1).1 (grid j hj d h2).1
  have sub : I.biUnion T ⊆ range n := by
    intro d hd
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hd
    exact mem_range.mpr (grid i hi d h).2
  let f := fun d : ℕ => if 0 < d ∧ G d then (1 : ℚ) / d else 0
  have dp : (0 : ℚ) < D := Nat.cast_pos.mpr pos
  apply le_of_mul_le_mul_right _ dp
  calc
    _ ≤ ((∑ i ∈ I, paid T w G i : ℕ) : ℚ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr lower
    _ ≤ (∑ d ∈ I.biUnion T, f d) * D := by
      rw [sum_biUnion disj, sum_mul, Nat.cast_sum]
      apply sum_le_sum
      intro i hi
      unfold paid
      rw [sum_mul, Nat.cast_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := Nat.zero_lt_of_lt (grid i hi d hd).1.1
      by_cases h : G d
      · simp only [h,ite_true,f,hd0,and_self]
        rw [one_div, inv_mul_eq_div]
        apply (le_div_iff₀ (Nat.cast_pos.mpr hd0)).mpr
        rw [← Nat.cast_mul]
        exact Nat.cast_le.mpr (rate i hi d hd)
      · simp [f,h]
    _ ≤ mass n G * D := by
      apply mul_le_mul_of_nonneg_right _ dp.le
      apply sum_le_sum_of_subset_of_nonneg sub
      intro d _ _
      unfold f
      split
      · exact div_nonneg zero_le_one (Nat.cast_nonneg d)
      · exact le_rfl

/-- At switch zero the supply statement has no greedy-history requirement. -/
theorem rough_supply (hu : Monotone u)
    (grid : ∀ i ∈ I, ∀ d ∈ T i, Inside u i d ∧ d < n ∧
      ∀ a ≤ u i, Nat.Coprime (n-d) (n-a))
    (labels : ∀ i ∈ I, ∀ d ∈ T i, ∀ p, Acquisition.Prime p → p ≤ d → p ∣ n-d → p ∈ P)
    (pos : 0 < D) (rate : ∀ i ∈ I, ∀ d ∈ T i, w i d * d ≤ D)
    (supply : K * D + (∑ p ∈ P, I.sup (price T w (Possible n 0 (selected n) I u T) p)) ≤
      ∑ i ∈ I, ∑ d ∈ T i, w i d) : (K : ℚ) ≤ mass n (Forced n) := by
  classical
  have hc := hybrid_charges (c := 0) (selected_greedy n) hu
    (fun i hi d hd => ⟨(grid i hi d hd).1, (grid i hi d hd).2.1,
      fun a ha _ => (grid i hi d hd).2.2 a ha⟩) labels
  have eq : mass n (Win n 0 (selected n)) = mass n (Forced n) := by
    apply sum_congr rfl
    intro d _
    by_cases hd : d = 0
    · simp [hd]
    · simp [Win,hd]
  rw [← eq]
  exact mass_bound hu hc (fun i hi d hd => ⟨(grid i hi d hd).1,
    (grid i hi d hd).2.1⟩) pos rate supply

end Erdos460.Threshold
