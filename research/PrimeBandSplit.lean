import Mathlib.Data.Nat.Prime.Basic

namespace PrimeBandSplit

/-- Prime offsets in the upper two thirds cannot share a translated prime
factor when the endpoint absorbs every prime in the lower third. -/
theorem noCommonPrime {D n p q r : ℕ} (hn : D ≤ n) (hp : p.Prime)
    (hp' : D < 3 * p) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p < q) (hqD : q ≤ D) (hr : r.Prime)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hD : 9 ≤ D) (hrp : r ∣ n - p) (hrq : r ∣ n - q) : False := by
  by_cases hrs : 3 * r ≤ D
  · have h := Nat.dvd_sub (hsmall r hr hrs) hrp
    have e : n - (n - p) = p := by omega
    rw [e] at h
    have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
    omega
  · have hd := Nat.dvd_sub hrp hrq
    have e : n - p - (n - q) = q - p := by omega
    rw [e] at hd
    obtain ⟨k, hk⟩ := hd
    have hb : q - p < r * 2 := by omega
    have hk2 : k < 2 := by
      by_contra! hc
      have hm := Nat.mul_le_mul_left r hc
      omega
    have hk0 : k ≠ 0 := by
      intro h
      simp [h] at hk
      omega
    have hk1 : k = 1 := by omega
    simp [hk1] at hk
    have hoP := hp.odd_of_ne_two hp2
    have hoQ := hq.odd_of_ne_two hq2
    have hoR := hr.odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := hoP
    obtain ⟨b, hb'⟩ := hoQ
    obtain ⟨c, hc⟩ := hoR
    omega

/-- Any blocker shared with offset one must come from a safe-prime pair. -/
theorem oneBlocker {D n q r : ℕ} (hn : D ≤ n) (hD : 9 ≤ D)
    (hq : q.Prime) (hqD : q ≤ D) (hq' : D < 3 * q) (hr : r.Prime)
    (hsmall : ∀ t : ℕ, t.Prime → 3 * t ≤ D → t ∣ n)
    (hr1 : r ∣ n - 1) (hrq : r ∣ n - q) : q = 2 * r + 1 := by
  have hr' : D < 3 * r := by
    by_contra! h
    have hd := Nat.dvd_sub (hsmall r hr h) hr1
    have e : n - (n - 1) = 1 := by omega
    rw [e] at hd
    exact hr.not_dvd_one hd
  have hd := Nat.dvd_sub hr1 hrq
  have e : n - 1 - (n - q) = q - 1 := by omega
  rw [e] at hd
  obtain ⟨k, hk⟩ := hd
  have hbound : q - 1 < r * 3 := by omega
  have hk3 : k < 3 := by
    by_contra! hc
    have hm := Nat.mul_le_mul_left r hc
    omega
  have hq2 := hq.two_le
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrodd := hr.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hqodd
  obtain ⟨b, hb⟩ := hrodd
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases casesK with h | h | h <;> simp [h, Nat.mul_comm r 2] at hk <;> omega

#print axioms noCommonPrime
#print axioms oneBlocker
end PrimeBandSplit
