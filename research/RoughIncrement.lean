import Mathlib

/-! Standalone finite transport core for the strict Chojecki forced sum.
The empirical-law argument is in RoughIncrementLaw.md, not certified here.
-/
namespace RoughIncrement

def Rough (n a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ a → ¬ p ∣ n - a

theorem shift_rough_iff (n a : ℕ) :
    Rough (n + 1) (a + 1) ↔
      Rough n a ∧ ((a + 1).Prime → ¬ (a + 1) ∣ n - a) := by
  have he : n + 1 - (a + 1) = n - a := by omega
  simp only [Rough, he]
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (by omega), fun hp => h _ hp (by omega)⟩
  · rintro ⟨h, h'⟩ p hp hpa
    by_cases e : p = a + 1
    · subst p
      exact h' hp
    · exact h p hp (by omega)

theorem composite_step (n a : ℕ) (h : ¬ (a + 1).Prime) :
    Rough (n + 1) (a + 1) ↔ Rough n a := by
  rw [shift_rough_iff]
  simp [h]

theorem expiry_iff (n a : ℕ) (h : Rough n a) :
    ¬ Rough (n + 1) (a + 1) ↔ (a + 1).Prime ∧ (a + 1) ∣ n - a := by
  classical
  rw [shift_rough_iff]
  tauto

theorem expiry_dvd_endpoint (n a : ℕ) (ha : a ≤ n) (h : Rough n a)
    (he : ¬ Rough (n + 1) (a + 1)) : (a + 1) ∣ n + 1 := by
  have hd := ((expiry_iff n a h).mp he).2
  have hsum : n + 1 = (n - a) + (a + 1) := by omega
  rw [hsum]
  exact dvd_add hd (dvd_refl _)

example : Rough 3 2 := by
  intro p hp hpa hd
  have ht := hp.two_le
  have hh : p = 2 := by omega
  subst p
  norm_num at hd

example : ¬ Rough 4 2 := by
  intro h
  exact h 2 (by decide) (by decide) (by decide)

example : Rough 2 1 := by
  intro p hp hpa
  have ht := hp.two_le
  omega

#print axioms shift_rough_iff
#print axioms composite_step
#print axioms expiry_iff
#print axioms expiry_dvd_endpoint
end RoughIncrement
