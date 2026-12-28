module
public import GreedyShiftOwner

@[expose] public section

/-!
# Same-endpoint harmonic discrepancy under bounded selected mass

One of the compared offsets must be selected for a disagreement. When
the shift is at most the lower shell edge, converting its reciprocal
weight to the selected offset loses at most two. This yields a pointwise
sum budget over disjoint expanded shells, valid even for adaptive shifts.

This is an estimate on a single endpoint, not a Cesàro statement.
-/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftBudget

/-- Harmonic weight of selected translates at the supplied offsets. -/
noncomputable def selectedWeight (n : ℕ) (A S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, if n-a ∈ A then (1:ℝ)/a else 0

theorem selected_mono (n : ℕ) (A S T : Finset ℕ) (h : S⊆T) :
    selectedWeight n A S ≤ selectedWeight n A T := by
  unfold selectedWeight
  apply sum_le_sum_of_subset_of_nonneg h
  intro a _ _
  split_ifs <;> positivity

/-- Exact shifted selected sum changes variables without any density
or probabilistic independence hypothesis. -/
theorem shifted_weight (n h : ℕ) (A D : Finset ℕ) :
    selectedWeight n A (D.image fun a => a+h) =
      ∑ a ∈ D, if n-(a+h) ∈ A then (1:ℝ)/(a+h : ℕ) else 0 := by
  unfold selectedWeight
  apply sum_image
  intro a _ b _ he
  change a+h=b+h at he
  omega

/-- Every disagreement costs the harmonic mass of one selected endpoint;
a shift of at most the lower edge multiplies the late-endpoint price by
at most two. -/
theorem defect_le_selected {n h L : ℕ} {A D : Finset ℕ}
    (hL : 0<L) (hh : h≤L) (hband : ∀ a ∈ D, L≤a)
    (hd : ∀ a ∈ D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
      (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    ∑ a ∈ D, (1:ℝ)/a ≤
      selectedWeight n A D + 2*selectedWeight n A (D.image fun a => a+h) := by
  have hpoint : ∑ a ∈ D, (1:ℝ)/a ≤
      ∑ a ∈ D, ((if n-a ∈ A then (1:ℝ)/a else 0) +
        2*(if n-(a+h) ∈ A then (1:ℝ)/(a+h : ℕ) else 0)) := by
    apply sum_le_sum
    intro a ha
    rcases hd a ha with h₁ | h₂
    · simp [h₁.1,h₁.2]
    · simp only [h₂.1,h₂.2,ite_true,ite_false,zero_add]
      have ha' : 0<a := by have := hband a ha; omega
      have ht : 0<a+h := by omega
      have hle : a+h ≤ 2*a := by have := hband a ha; omega
      have hreal : ((a+h : ℕ) : ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hle
      have har : 0 < (a:ℝ) := by exact_mod_cast ha'
      have htr : 0 < ((a+h : ℕ):ℝ) := by exact_mod_cast ht
      have hdiv : (1:ℝ)/(a:ℝ) ≤ 2/((a+h : ℕ):ℝ) :=
        (div_le_div_iff₀ har htr).2 (by simpa only [one_mul] using hreal)
      rw [mul_one_div]
      exact hdiv
  rw [sum_add_distrib, ← mul_sum, ← shifted_weight] at hpoint
  exact hpoint

/-- Put both endpoints in one expanded shell. -/
theorem defect_le_window {n h L U : ℕ} {A D : Finset ℕ}
    (hL : 0<L) (hh : h≤L) (hband : D⊆Icc L U)
    (hd : ∀ a ∈ D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
      (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    ∑ a ∈ D, (1:ℝ)/a ≤ 3*selectedWeight n A (Icc L (U+h)) := by
  have h₀ : D⊆Icc L (U+h) := by
    intro a ha
    have hh' := mem_Icc.mp (hband ha)
    exact mem_Icc.mpr ⟨hh'.1,by omega⟩
  have h₁ : D.image (fun a => a+h) ⊆ Icc L (U+h) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hh' := mem_Icc.mp (hband hx)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hbase := defect_le_selected hL hh (fun a ha => (mem_Icc.mp (hband ha)).1) hd
  have hs := selected_mono n A D _ h₀
  have ht := selected_mono n A (D.image fun a => a+h) _ h₁
  linarith

/-- The selected offset mass over the full positive domain is the native
translated harmonic weight. -/
theorem selected_full_eq_weight {n : ℕ} {A : Finset ℕ} (hA : A⊆Ico 1 n) :
    selectedWeight n A (Ico 1 n) = weight n A := by
  classical
  have himage : A.image (fun m => n-m) = (Ico 1 n).filter (fun a => n-a ∈ A) := by
    ext a
    simp only [mem_image,mem_filter,mem_Ico]
    constructor
    · rintro ⟨m,hm,rfl⟩
      have h := mem_Ico.mp (hA hm)
      exact ⟨⟨by omega,by omega⟩, by
        rw [show n-(n-m)=m by omega]
        exact hm⟩
    · rintro ⟨⟨h₁,h₂⟩,hm⟩
      exact ⟨n-a,hm,by omega⟩
  unfold selectedWeight weight
  rw [← sum_filter, ← himage]
  apply sum_image
  intro x hx y hy he
  change n-x=n-y at he
  have hx' := mem_Ico.mp (hA hx)
  have hy' := mem_Ico.mp (hA hy)
  omega

/-- The entire shift-disagreement budget across pairwise disjoint
expanded shells is at most three times the literal weight at one n. -/
theorem disjoint_defect_budget {J : Type*} {K : Finset J} {n : ℕ}
    {A : Finset ℕ} (hA : A⊆Ico 1 n) (D : J → Finset ℕ)
    (L U h : J → ℕ)
    (hL : ∀ j∈K, 0<L j) (hh : ∀ j∈K,h j≤L j)
    (hband : ∀ j∈K,D j⊆Icc (L j) (U j))
    (hdom : ∀ j∈K,U j+h j<n)
    (hd : ∀ j∈K,∀ a∈D j, (n-a ∈ A ∧ n-(a+h j) ∉ A) ∨
      (n-(a+h j) ∈ A ∧ n-a ∉ A))
    (hdis : Set.PairwiseDisjoint (↑K) (fun j => Icc (L j) (U j+h j))) :
    ∑ j∈K, ∑ a∈D j, (1:ℝ)/a ≤ 3*weight n A := by
  classical
  let S := fun j => Icc (L j) (U j+h j)
  have hsum : ∑ j∈K, ∑ a∈D j, (1:ℝ)/a ≤
      ∑ j∈K, 3*selectedWeight n A (S j) :=
    sum_le_sum fun j hj => defect_le_window (hL j hj) (hh j hj) (hband j hj) (hd j hj)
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
  rw [←mul_sum] at hsum
  linarith

/-- For any nonempty collection of shells under a shared mass budget,
one shell has at most the proportional tariff. -/
theorem some_shell_small {J : Type*} {K : Finset J}
    (hK : K.Nonempty) (w : J → ℝ) (B : ℝ)
    (hb : ∑ j∈K, w j ≤ B) :
    ∃ j∈K, w j ≤ B/(K.card:ℝ) := by
  classical
  by_contra! h
  have ht : (∑ j∈K, B/(K.card:ℝ)) < ∑ j∈K, w j :=
    sum_lt_sum_of_nonempty hK h
  have hcard : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hK
  have he : (∑ _j∈K, B/(K.card:ℝ)) = B := by
    simp only [sum_const, nsmul_eq_mul]
    field_simp
  rw [he] at ht
  linarith

/-- Every fourth-scale expanded window is disjoint from the others. -/
theorem four_adic_disjoint (K : Finset ℕ) (U h : ℕ → ℕ)
    (hu : ∀ j∈K, U j+h j < 4^(j+1)) :
    Set.PairwiseDisjoint (↑K) (fun j => Icc (4^j) (U j+h j)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  have ha₁ := mem_Icc.mp ha
  have ha₂ := mem_Icc.mp ha'
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hp : 4^(i+1) ≤ 4^j := Nat.pow_le_pow_right (by decide) (by omega)
    have h := hu i hi
    omega
  · have hp : 4^(j+1) ≤ 4^i := Nat.pow_le_pow_right (by decide) (by omega)
    have h := hu j hj
    omega

end Erdos460.GreedyShiftBudget

#print axioms Erdos460.GreedyShiftBudget.selected_mono
#print axioms Erdos460.GreedyShiftBudget.shifted_weight
#print axioms Erdos460.GreedyShiftBudget.defect_le_selected
#print axioms Erdos460.GreedyShiftBudget.defect_le_window
#print axioms Erdos460.GreedyShiftBudget.selected_full_eq_weight
#print axioms Erdos460.GreedyShiftBudget.disjoint_defect_budget

#print axioms Erdos460.GreedyShiftBudget.some_shell_small
#print axioms Erdos460.GreedyShiftBudget.four_adic_disjoint
