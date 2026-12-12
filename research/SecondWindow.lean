import Init
namespace Erdos460SecondWindow
/-- An odd blocker of two odd offsets has an even positive gap multiplier. -/
theorem even_gap_multiplier (p a b : Nat) (hp : p % 2 = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : a < b)
    (hd : p ∣ b-a) : ∃ k : Nat, 0 < k ∧ b-a = 2*p*k := by
  obtain ⟨t, ht⟩ := hd
  have hm := Nat.mul_mod p t 2
  have he : (b-a)%2 = 0 := by omega
  rw [← ht, he, hp] at hm
  have ht0 : t % 2 = 0 := by omega
  refine ⟨t/2, ?_, ?_⟩
  · have htpos : 0 < t := by
      cases t with
      | zero => simp at ht; omega
      | succ t => omega
    omega
  · have htw : t = 2*(t/2) := by omega
    calc
      b-a = p*t := ht
      _ = p*(2*(t/2)) := congrArg (p*·) htw
      _ = 2*p*(t/2) := by rw [← Nat.mul_assoc, Nat.mul_comm p 2]
/-- Two non-anchor odd offsets at least q cannot collide below 3q
through an odd prime at least q. -/
theorem no_second_window_collision (q p a b : Nat)
    (_hq : 0 < q) (hpq : q ≤ p) (hqa : q ≤ a) (hbq : b < 3*q)
    (hp : p % 2 = 1) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hab : a < b) : ¬ p ∣ b-a := by
  intro hd
  obtain ⟨k,hk,he⟩ := even_gap_multiplier p a b hp ha hb hab hd
  have hmul := Nat.mul_le_mul_left (2*p) (show 1 ≤ k by omega)
  omega
/-- In the same window a collision with offset 1 must have gap exactly 2p. -/
theorem first_owner_gap (q p b : Nat) (_hq : 3 ≤ q) (hpq : q ≤ p)
    (hbq : b < 3*q) (hp : p % 2 = 1) (hb : b % 2 = 1)
    (hb1 : 1 < b) (hd : p ∣ b-1) : b = 2*p+1 := by
  obtain ⟨k,hk,he⟩ := even_gap_multiplier p 1 b hp (by decide) hb hb1 hd
  by_cases h : k = 1
  · simp [h] at he
    omega
  · have hm := Nat.mul_le_mul_left (2*p) (show 2 ≤ k by omega)
    omega
#print axioms even_gap_multiplier
#print axioms no_second_window_collision
#print axioms first_owner_gap
end Erdos460SecondWindow
