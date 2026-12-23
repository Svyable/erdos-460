import Mathlib

namespace PrivatePrime

theorem private_blocker_injective (n L : ℕ) (S : Finset ℕ)
    (p : ℕ → ℕ)
    (hb : ∀ a ∈ S, a ≤ n ∧ L < p a ∧ p a ∣ n-a)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → b-a ≤ L) :
    Set.InjOn p (S : Set ℕ) := by
  intro a ha b hb' he
  have ha' := hb a ha
  have hc := hb b hb'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd : p a ∣ n-b := by rw [he]; exact hc.2.2
    have hg := Nat.dvd_sub ha'.2.2 hd
    have hx : n-a-(n-b) = b-a := by omega
    rw [hx] at hg
    have hh := Nat.le_of_dvd (show 0 < b-a by omega) hg
    have hk := hdiam a ha b hb' hlt.le
    omega
  · have hd : p b ∣ n-a := by rw [← he]; exact ha'.2.2
    have hg := Nat.dvd_sub hc.2.2 hd
    have hx : n-b-(n-a) = a-b := by omega
    rw [hx] at hg
    have hh := Nat.le_of_dvd (show 0 < a-b by omega) hg
    have hk := hdiam b hb' a ha hlt.le
    omega

end PrivatePrime
#print axioms PrivatePrime.private_blocker_injective
