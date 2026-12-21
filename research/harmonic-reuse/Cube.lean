import WheelHits

namespace Erdos460.Ternary
open Erdos460.HarmonicReuse

private theorem stripThree (m : Nat) (pos : 0 < m) :
    ∃ j q : Nat, m = 3^j*q ∧ q%3 ≠ 0 := by
  by_cases h : m%3 = 0
  · obtain ⟨v,e⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨j,q,r,t⟩ := stripThree v (by omega)
    refine ⟨j+1,q,?_,t⟩
    rw [e,r,Nat.pow_succ]
    ac_rfl
  exact ⟨0,m,by simp,h⟩
termination_by m
decreasing_by omega

/-- On the entire interval up to the cube, the only new offsets after
the square threshold are ternary multiples of ordered semiprimes.
The second prime may equal the first. -/
theorem below_cube {D n p a : Nat} (w : Wheel D n) (hp : 5 ≤ p)
    (le : a ≤ D) (lt : a < p*p*p) (hit : Hit n p a) :
    Prime p ∧ ∃ j q : Nat, a = 3^j*q*p ∧ (q = 1 ∨ (p ≤ q ∧ Prime q)) := by
  have ha : 0 < a := Nat.lt_of_lt_of_le (by omega : 0 < p) hit.2.1
  obtain ⟨_,_,⟨m,e⟩,least⟩ := (wheel_hit_iff w hp ha le).mp hit
  have pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at e
    omega
  obtain ⟨j,q,eq,nz⟩ := stripThree m pos
  have qa : q ∣ a := by rw [e,eq]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
  have small : q < p*p := by
    have qm : q ≤ m := Nat.le_of_dvd pos (by rw [eq]; exact Nat.dvd_mul_left _ _)
    apply Nat.lt_of_not_ge
    intro ge
    have t := Nat.mul_le_mul_right p (Nat.le_trans ge qm)
    rw [Nat.mul_comm m p] at t
    omega
  refine ⟨⟨by omega,fun d hd dvd => hit.2.2.2.2 d hd (Nat.dvd_trans dvd hit.2.2.2.1)⟩,
    j,q,by rw [e,eq,Nat.mul_comm p],?_⟩
  by_cases one : q = 1
  · exact .inl one
  have lower (d : Nat) (hd : 1 < d) (dvd : d ∣ q) : p ≤ d := by
    apply least d hd _ (Nat.dvd_trans dvd qa)
    intro z
    exact nz (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero z) dvd))
  refine .inr ⟨least q (by omega) nz qa,by omega,?_⟩
  intro d hd dvd
  by_cases h : q ≤ d
  · exact h
  have pd := lower d hd dvd
  obtain ⟨v,hv⟩ := dvd
  have big : 1 < v := by
    by_cases z : v = 0
    · rw [z,Nat.mul_zero] at hv; omega
    by_cases u : v = 1
    · rw [u,Nat.mul_one] at hv; omega
    omega
  have pv := lower v big ⟨d,hv.trans (Nat.mul_comm _ _)⟩
  have := Nat.mul_le_mul pd pv
  omega

#print axioms below_cube
end Erdos460.Ternary
