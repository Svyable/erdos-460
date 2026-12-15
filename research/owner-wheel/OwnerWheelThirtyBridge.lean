import OwnerWheel

set_option warningAsError true

namespace Erdos460.HalfRough

/-- The local 2,3,5-wheel, without asserting primality. -/
def WheelMask (b p : ℕ) : Prop :=
  p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ (b + 2*p) % 3 ≠ 0 ∧
    p % 5 ≠ 0 ∧ (b + 2*p) % 5 ≠ 0

theorem wheelMask_mod (b p : ℕ) :
    WheelMask b p ↔ WheelMask (b % 15) (p % 30) := by
  unfold WheelMask
  omega

/-- All actual owner-witness primes live in the 30-wheel palette. -/
theorem owner_wheel_thirty {n b p : ℕ}
    (h : OwnerTarget n b p)
    (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn5 : 5 ∣ n)
    (hb2 : ¬ 2 ∣ b) (ha : 20 ≤ b + 2*p) :
    WheelMask b p := by
  obtain ⟨hp, hb, hlt, hdiv, hq⟩ := h
  have hodd : ¬ 2 ∣ p := by
    intro htwo
    have hnb : 2 ∣ n - b := htwo.trans hdiv
    omega
  have hthree := owner_wheel ⟨hp, hb, hlt, hdiv, hq⟩
    (by decide : Nat.Prime 3) hn3 (by omega)
  have hfive := owner_wheel ⟨hp, hb, hlt, hdiv, hq⟩
    (by decide : Nat.Prime 5) hn5 (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero] at hodd hthree hfive
  exact ⟨hodd, hthree.1, hthree.2, hfive.1, hfive.2⟩

/-- These are actual anchored greedy rejections, not merely abstract
number-theoretic collisions.  The universally selected owner is 1. -/
theorem greedy_three_hits_sharp {B : ℕ → Prop}
    (hG : Greedy true 51360 B) :
    B 1 ∧ ¬ B 23 ∧ ¬ B 47 ∧ ¬ B 59 := by
  have hb : B 1 := by
    apply (hG 1).2
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro b hb hact
    have he : b = 0 := by omega
    subst b
    decide
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro ha
    have hcop := ((hG 23).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-23) (51360-1) := by decide
    exact hn hcop
  · intro ha
    have hcop := ((hG 47).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-47) (51360-1) := by decide
    exact hn hcop
  · intro ha
    have hcop := ((hG 59).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-59) (51360-1) := by decide
    exact hn hcop

/-- A genuinely selected anchored owner cannot be divisible by any
prime divisor of n: offset zero already owns that prime. -/
theorem selected_owner_avoids_prime {n b : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : B b)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : ¬ q ∣ b := by
  have hstate := (hG b).mp hb
  have hcop : Nat.Coprime (n-b) n := by
    simpa [Active] using hstate.2.2 0 (by omega) (Or.inr ⟨rfl, rfl⟩)
  intro hqb
  have hqnb : q ∣ n-b := Nat.dvd_sub hqn hqb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqnb, hqn⟩) hcop


#print axioms wheelMask_mod
#print axioms owner_wheel_thirty
#print axioms selected_owner_avoids_prime
#print axioms greedy_three_hits_sharp

end Erdos460.HalfRough
