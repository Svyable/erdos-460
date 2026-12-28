module
public import GreedyShiftBudget

@[expose] public section

/-! A single shared shell controls every short translation simultaneously.
The shell is chosen using selected mass, before choosing any shift or
disagreement subset. No independence or mean-over-endpoints hypothesis. -/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftBudget

/-- A single shell is cheap simultaneously for every shift up to its
lower edge. This reverses the quantifier order versus a separately
selected shell for each shift. -/
theorem uniform_shell {J : Type*} {K : Finset J} {n : ℕ}
    {A : Finset ℕ} (hA : A⊆Ico 1 n) (hK : K.Nonempty)
    (L U : J → ℕ) (hL : ∀ j∈K, 0<L j)
    (hdom : ∀ j∈K, U j+L j<n)
    (hdis : Set.PairwiseDisjoint (↑K) (fun j => Icc (L j) (U j+L j))) :
    ∃ j∈K, ∀ h≤L j, ∀ (D : Finset ℕ), D⊆Icc (L j) (U j) →
      (∀ a∈D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
        (n-(a+h) ∈ A ∧ n-a ∉ A)) →
      ∑ a∈D, (1:ℝ)/a ≤ 3*weight n A/(K.card:ℝ) := by
  classical
  let S := fun j => Icc (L j) (U j+L j)
  have hsub : K.biUnion S ⊆ Ico 1 n := by
    intro a ha
    obtain ⟨j,hj,ha'⟩ := mem_biUnion.mp ha
    have ha'' := mem_Icc.mp ha'
    have hl := hL j hj
    have hu := hdom j hj
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hmass : ∑ j∈K, selectedWeight n A (S j) ≤ weight n A := by
    unfold selectedWeight
    rw [← sum_biUnion hdis]
    exact (selected_mono n A (K.biUnion S) _ hsub).trans_eq (selected_full_eq_weight hA)
  obtain ⟨j,hj,hsmall⟩ := some_shell_small hK _ _ hmass
  refine ⟨j,hj,?_⟩
  intro h hh D hb hd
  have hbase := defect_le_window (hL j hj) hh hb hd
  have hsub' : Icc (L j) (U j+h) ⊆ S j := by
    intro a ha
    have ha' := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨ha'.1,by omega⟩
  have hm := selected_mono n A _ _ hsub'
  rw [mul_div_assoc]
  linarith

/-- Fourth-adic windows, including their full shift margin, give
a single small shell for every permitted shift. -/
theorem uniform_four_adic {K : Finset ℕ} {n : ℕ} {A : Finset ℕ}
    (hA : A⊆Ico 1 n) (hK : K.Nonempty)
    (hdom : ∀ j∈K, 3*4^j<n) :
    ∃ j∈K, ∀ h≤4^j, ∀ (D : Finset ℕ), D⊆Icc (4^j) (2*4^j) →
      (∀ a∈D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
        (n-(a+h) ∈ A ∧ n-a ∉ A)) →
      ∑ a∈D, (1:ℝ)/a ≤ 3*weight n A/(K.card:ℝ) := by
  apply uniform_shell hA hK (fun j => 4^j) (fun j => 2*4^j)
  · intro j _
    positivity
  · intro j hj
    have := hdom j hj
    omega
  · apply four_adic_disjoint
    intro j _
    have hp : 0 < (4:ℕ)^j := by positivity
    rw [pow_succ]
    omega

end Erdos460.GreedyShiftBudget

#print axioms Erdos460.GreedyShiftBudget.uniform_shell
#print axioms Erdos460.GreedyShiftBudget.uniform_four_adic
