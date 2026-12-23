/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Erdos460.VirtualCentre

/-- Move the centre to the remainder of the actual endpoint modulo a wheel. -/
def centre (n M : ℕ) : ℕ := n % M

def probe (n M p : ℕ) : ℕ := centre n M + p

theorem translate_eq (n M p : ℕ) :
    n - probe n M p = M * (n / M) - p := by
  unfold probe centre
  have h := Nat.mod_add_div n M
  omega

/-- For any prime of the wheel, the only possible dividing source is that
very prime. No selected centre, CRT existence, or density hypothesis. -/
theorem wheel_prime_iff {n M p q : ℕ} (hqM : q ∣ M)
    (ha : probe n M p ≤ n) :
    q ∣ n - probe n M p ↔ q ∣ p := by
  rw [translate_eq]
  have hm : q ∣ M * (n / M) := hqM.trans (dvd_mul_right M _)
  have hp : p ≤ M * (n / M) := by
    unfold probe centre at ha
    have h := Nat.mod_add_div n M
    omega
  constructor
  · intro h
    have h' := Nat.dvd_sub hm h
    rwa [show M * (n / M) - (M * (n / M) - p) = p by omega] at h'
  · exact fun h => Nat.dvd_sub hm h

theorem no_small_prime {n M p Y : ℕ} (hp : p.Prime) (hY : Y < p)
    (hM : ∀ q : ℕ, q.Prime → q ≤ Y → q ∣ M)
    (ha : probe n M p < n) :
    ∀ q : ℕ, q.Prime → q ≤ Y → ¬ q ∣ n - probe n M p := by
  intro q hq hqY hdiv
  have h := (wheel_prime_iff (hM q hq hqY) ha.le).mp hdiv
  exact (Nat.not_lt_of_ge hqY) (by
    have eq := (hp.dvd_iff_eq hq.ne_one).mp h
    omega)

theorem coprime_early {n M p Y t : ℕ} (hp : p.Prime) (hY : Y < p)
    (hM : ∀ q : ℕ, q.Prime → q ≤ Y → q ∣ M)
    (ha : probe n M p < n)
    (hlarge : ∀ q : ℕ, q.Prime → Y < q → q ∣ t →
      ¬ q ∣ n - probe n M p) :
    Nat.Coprime (n-probe n M p) t := by
  by_contra h
  obtain ⟨q,hq,hd,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  by_cases hqY : q ≤ Y
  · exact no_small_prime hp hY hM ha q hq hqY hd
  · exact hlarge q hq (by omega) ht hd

/-- No small prime can be a blocker, regardless of who owns it. -/
theorem blocking_prime_large {n M p Y t : ℕ} (hp : p.Prime) (hY : Y < p)
    (hM : ∀ q : ℕ, q.Prime → q ≤ Y → q ∣ M)
    (ha : probe n M p < n)
    (hb : ¬ Nat.Coprime (n-probe n M p) t) :
    ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ (n - probe n M p) ∧ q ∣ t := by
  obtain ⟨q,hq,hd,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  refine ⟨q,hq,?_ ,hd,ht⟩
  by_contra! hqY
  exact no_small_prime hp hY hM ha q hq hqY hd

#print axioms translate_eq
#print axioms wheel_prime_iff
#print axioms no_small_prime
#print axioms coprime_early
#print axioms blocking_prime_large

end Erdos460.VirtualCentre
