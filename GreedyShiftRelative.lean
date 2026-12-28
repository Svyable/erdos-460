module
public import RoughWilsonShell

@[expose] public section

/-! # Shift-relative exact harmonic tariff

The factor three is the endpoint h/L=1 of a more precise bound. This
module proves a bound for arbitrary shift and attains it on the actual
forced-rough Wilson windows for every nonzero h≤L−1.
-/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftRelative
open GreedyShiftBudget RoughWilsonShell

/-- A shift of h from a lower edge L costs at most 2+h/L, without h≤L. -/
theorem defect_le_relative {n h L U : ℕ} {A D : Finset ℕ}
    (hL : 0 < L) (hband : D ⊆ Icc L U)
    (hd : ∀ a ∈ D, (n-a ∈ A ∧ n-(a+h) ∉ A) ∨
      (n-(a+h) ∈ A ∧ n-a ∉ A)) :
    (∑ a ∈ D, (1:ℝ)/a) ≤ (2+(h:ℝ)/L)*selectedWeight n A (Icc L (U+h)) := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  let c : ℝ := 1+(h:ℝ)/L
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint : ∑ a ∈ D, (1:ℝ)/a ≤
      ∑ a ∈ D, ((if n-a ∈ A then (1:ℝ)/a else 0) +
        c*(if n-(a+h) ∈ A then (1:ℝ)/(a+h : ℕ) else 0)) := by
    apply sum_le_sum
    intro a ha
    rcases hd a ha with h₁ | h₂
    · simp [h₁.1,h₁.2]
    · simp only [h₂.1,h₂.2,ite_true,ite_false,zero_add]
      have hb := mem_Icc.mp (hband ha)
      have ha' : 0<a := by omega
      have ht : 0<a+h := by omega
      have har : 0 < (a:ℝ) := by exact_mod_cast ha'
      have htr : 0 < ((a+h : ℕ):ℝ) := by exact_mod_cast ht
      have hLa : (L:ℝ) ≤ a := by exact_mod_cast hb.1
      have hmul : (h:ℝ) ≤ (h:ℝ)/L*a := by
        calc
          (h:ℝ) = (h:ℝ)/L*L := by field_simp
          _ ≤ (h:ℝ)/L*a := mul_le_mul_of_nonneg_left hLa (by positivity)
      have hreal : ((a+h : ℕ):ℝ) ≤ c*(a:ℝ) := by
        push_cast
        dsimp [c]
        nlinarith
      rw [mul_one_div]
      exact (div_le_div_iff₀ har htr).2 (by simpa only [one_mul] using hreal)
  rw [sum_add_distrib, ← mul_sum, ← shifted_weight] at hpoint
  have h₀ : D ⊆ Icc L (U+h) := by
    intro a ha
    have hh := mem_Icc.mp (hband ha)
    exact mem_Icc.mpr ⟨hh.1,by omega⟩
  have h₁ : D.image (fun a => a+h) ⊆ Icc L (U+h) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hh := mem_Icc.mp (hband hx)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  change (∑ a ∈ D, (1:ℝ)/a) ≤ selectedWeight n A D +
    c*selectedWeight n A (D.image (fun a => a+h)) at hpoint
  have hs := selected_mono n A D _ h₀
  have ht := mul_le_mul_of_nonneg_left (selected_mono n A _ _ h₁) hc
  calc
    _ ≤ selectedWeight n A (Icc L (U+h)) + c*selectedWeight n A (Icc L (U+h)) := hpoint.trans (add_le_add hs ht)
    _ = _ := by dsimp [c]; ring

theorem wilson_relative_mass {L h : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (hh : h ≤ L-1) :
    selectedWeight (endpoint L) (roughSet (endpoint L)) (Icc (2*L-h) (2*L+h)) =
      (1:ℝ)/(2*L : ℕ) := by
  classical
  have hcen := (member_singleton hL hp (a := 2*L) (by omega) (by omega)).2 rfl
  unfold selectedWeight
  rw [Finset.sum_eq_single (2*L)]
  · simp [hcen]
  · intro a ha hne
    have hb := mem_Icc.mp ha
    have hn : endpoint L-a ∉ roughSet (endpoint L) := fun hm =>
      hne ((member_singleton hL hp (by omega) (by omega)).1 hm)
    simp [hn]
  · intro hn
    exact (hn (mem_Icc.mpr (by omega))).elim

theorem wilson_relative_defects {L h : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (hh : 0<h ∧ h≤L-1) :
    ({2*L-h,2*L} : Finset ℕ) ⊆ Icc (2*L-h) (2*L) ∧
    ∀ a ∈ ({2*L-h,2*L} : Finset ℕ),
      (endpoint L-a ∈ roughSet (endpoint L) ∧
        endpoint L-(a+h) ∉ roughSet (endpoint L)) ∨
      (endpoint L-(a+h) ∈ roughSet (endpoint L) ∧
        endpoint L-a ∉ roughSet (endpoint L)) := by
  constructor
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> exact mem_Icc.mpr (by omega)
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · right
      constructor
      · apply (member_singleton hL hp (by omega) (by omega)).2
        omega
      · intro hm
        have he := (member_singleton hL hp (by omega) (by omega)).1 hm
        omega
    · left
      constructor
      · exact (member_singleton hL hp (by omega) (by omega)).2 rfl
      · intro hm
        have he := (member_singleton hL hp (by omega) (by omega)).1 hm
        omega

/-- Every nonzero admissible shift attains the shift-relative coefficient. -/
theorem wilson_relative_ratio {L h : ℕ} (hL : 3≤L) (hp : (2*L+1).Prime)
    (hh : 0<h ∧ h≤L-1) :
    (∑ a ∈ ({2*L-h,2*L} : Finset ℕ), (1:ℝ)/a) /
      selectedWeight (endpoint L) (roughSet (endpoint L)) (Icc (2*L-h) (2*L+h)) =
      2+(h:ℝ)/(2*L-h : ℕ) := by
  have hne : 2*L-h ∉ ({2*L}:Finset ℕ) := by simp only [mem_singleton]; omega
  rw [sum_insert hne,sum_singleton,wilson_relative_mass hL hp hh.2]
  have hpos : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hp' : 0 < ((2*L-h : ℕ):ℝ) := by exact_mod_cast (by omega : 0<2*L-h)
  have he : ((2*L-h : ℕ):ℝ) = 2*(L:ℝ)-h := by
    rw [Nat.cast_sub (by omega : h≤2*L)]
    push_cast
    ring
  rw [he] at hp' ⊢
  push_cast
  field_simp [ne_of_gt hpos, ne_of_gt hp']
  ring

end Erdos460.GreedyShiftRelative

#print axioms Erdos460.GreedyShiftRelative.defect_le_relative
#print axioms Erdos460.GreedyShiftRelative.wilson_relative_mass
#print axioms Erdos460.GreedyShiftRelative.wilson_relative_defects
#print axioms Erdos460.GreedyShiftRelative.wilson_relative_ratio
