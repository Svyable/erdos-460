/- First-principles finite arithmetic for the local blocker budget.
   Does not formalize the analytic sieve or actual greedy scan. -/
namespace BlockerScaleGap460

theorem quotient_gap {m i j : Nat} (hij : i < j) (hjm : j ≤ m) :
    (m-i)-(m-j) = j-i := by omega

theorem distinct_slot_blockers {q m i j J : Nat}
    (hij : i < j) (hjm : j ≤ m) (hj : j-i ≤ J) (hq : J < q)
    (hi : q ∣ m-i) (hd : q ∣ m-j) : False := by
  have h := Nat.dvd_sub hi hd
  rw [quotient_gap hij hjm] at h
  have hh := Nat.le_of_dvd (by omega : 0 < j-i) h
  omega

theorem small_blocker_from_good {R p q : Nat} (h : ¬ p ≤ R*q) :
    R*q < p := by omega

theorem near_owner_floor {P R F q b : Nat}
    (hq : P ≤ R*q) (hb : q ≤ F*b) :
    P ≤ R*F*b := by
  have h := Nat.mul_le_mul_left R hb
  rw [← Nat.mul_assoc] at h
  exact Nat.le_trans hq h

theorem bad_mass_budget {bad pool inc far near c k s : Nat}
    (hbad : bad ≤ pool+inc) (hi : inc ≤ k*pool)
    (hp : pool = far+near) (hf : far ≤ c) (hn : near ≤ s) :
    bad ≤ (1+k)*(c+s) := by
  have h : pool ≤ c+s := by omega
  calc
    bad ≤ pool+inc := hbad
    _ ≤ pool+k*pool := Nat.add_le_add_left hi _
    _ = (1+k)*pool := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (1+k)*(c+s) := Nat.mul_le_mul_left _ h

theorem shared_hit_control :
    5 ∣ (397-12) ∧ 7 ∣ (397-12) ∧
    11 ∣ (397-12) ∧ 11 ∣ (397-1) := by decide

#print axioms quotient_gap
#print axioms distinct_slot_blockers
#print axioms small_blocker_from_good
#print axioms near_owner_floor
#print axioms bad_mass_budget
#print axioms shared_hit_control
end BlockerScaleGap460
