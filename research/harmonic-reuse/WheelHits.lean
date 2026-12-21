import Ternary

namespace Erdos460.Ternary
open Erdos460.HarmonicReuse

/-- In a wheel prefix the least divisor away from three can be read on
the offset itself. The residue test accounts for the omitted divisor. -/
theorem wheel_hit_iff {D n p a : Nat} (w : Wheel D n) (hp : 5 ≤ p)
    (ha : 0 < a) (le : a ≤ D) :
    Hit n p a ↔ a%3 ≠ n%3 ∧ p%3 ≠ 0 ∧ p ∣ a ∧
      ∀ d, 1 < d → d%3 ≠ 0 → d ∣ a → p ≤ d := by
  obtain ⟨dn,_,all⟩ := w
  constructor
  · rintro ⟨_,pa,_,div,least⟩
    have away : a%3 ≠ n%3 := by
      intro h
      have := least 3 (by decide) (by omega)
      omega
    have nz : p%3 ≠ 0 := by
      intro h
      have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) div
      omega
    refine ⟨away,nz,(Nat.dvd_sub_iff_right (by omega : a ≤ n) (all p (by omega) nz)).mp div,?_⟩
    intro d hd dz da
    have := Nat.le_of_dvd ha da
    exact least d hd (Nat.dvd_sub (all d (by omega) dz) da)
  · rintro ⟨away,nz,div,least⟩
    have pa := Nat.le_of_dvd ha div
    refine ⟨by omega,pa,by omega,Nat.dvd_sub (all p (by omega) nz) div,?_⟩
    intro d hd dvd
    by_cases h : p ≤ d
    · exact h
    have dz : d%3 ≠ 0 := by
      intro z
      have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero z) dvd
      omega
    exact least d hd dz ((Nat.dvd_sub_iff_right (by omega : a ≤ n)
      (all d (by omega) dz)).mp dvd)

/-- Below the square cutoff the chains exhaust all possibilities.
A non-ternary cofactor would supply a smaller divisor. -/
theorem below_square_iff {D n p a : Nat} (w : Wheel D n) (hp : 5 ≤ p)
    (ha : 0 < a) (le : a ≤ D) (lt : a < p*p) :
    Hit n p a ↔ Prime p ∧ a%3 ≠ n%3 ∧ ∃ j : Nat, a = 3^j*p := by
  constructor
  · intro h
    obtain ⟨away,_,div,least⟩ := (wheel_hit_iff w hp ha le).mp h
    refine ⟨⟨by omega,fun d hd dvd => h.2.2.2.2 d hd (Nat.dvd_trans dvd h.2.2.2.1)⟩,away,?_⟩
    obtain ⟨m,eq⟩ := div
    have small : m < p := by
      apply Nat.lt_of_not_ge
      intro ge
      have := Nat.mul_le_mul_left p ge
      omega
    have pos : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [z] at eq
      omega
    have pure (u : Nat) (hu : 0 < u) (um : u ∣ m) : ∃ j : Nat, u = 3^j := by
      induction u using Nat.strongRecOn with
      | ind u ih =>
        by_cases one : u = 1
        · exact ⟨0,one⟩
        have dz : u%3 = 0 := by
          apply Classical.byContradiction
          intro nz
          have ua : u ∣ a := by rw [eq]; exact Nat.dvd_mul_left_of_dvd um p
          have := least u (by omega) nz ua
          have := Nat.le_of_dvd pos um
          omega
        obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero dz
        have vu : v ∣ u := ⟨3,hv.trans (Nat.mul_comm _ _)⟩
        obtain ⟨j,hj⟩ := ih v (by omega) (by omega) (Nat.dvd_trans vu um)
        exact ⟨j+1,by rw [hv,hj,Nat.pow_succ,Nat.mul_comm]⟩
    obtain ⟨j,hj⟩ := pure m pos (Nat.dvd_refl _)
    exact ⟨j,by rw [eq,hj,Nat.mul_comm]⟩
  · rintro ⟨pr,away,j,rfl⟩
    exact chain_hit w pr hp le away

#print axioms wheel_hit_iff
/-- The strict cutoff cannot be closed, even on arbitrarily late wheels. -/
theorem square_boundary (K : Nat) :
    ∃ n, K < n ∧ Wheel 25 n ∧ Hit n 5 25 ∧ ¬ ∃ j : Nat, 25 = 3^j*5 := by
  obtain ⟨n,late,r,w⟩ := late_wheel 25 K 2 (.inr rfl)
  refine ⟨n,late,w,?_,?_⟩
  · apply (wheel_hit_iff w (by decide : 5 ≤ 5) (by decide : 0 < 25) (by decide)).mpr
    refine ⟨by omega,by decide,by decide,?_⟩
    intro d hd _ dvd
    by_cases h : 5 ≤ d
    · exact h
    have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases cases with rfl|rfl|rfl <;> omega
  · rintro ⟨j,h⟩
    cases j with
    | zero => simp at h
    | succ j =>
      rw [Nat.pow_succ] at h
      omega

#print axioms square_boundary
#print axioms below_square_iff
end Erdos460.Ternary
