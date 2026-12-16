/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module


/-!
# Erdős 460(iii): large-killer pair uniqueness (R = 1)

Window `W_K = [2^K, 2^(2K))`, large killers `p > 2^K`. Two distinct large
killers `p ≠ q` co-occurring at offsets `a, a' ∈ W_K` (both dividing
`n - a` and `n - a'`) force `a = a'`: `pq ∣ a - a'` but
`|a - a'| < 2^(2K) < pq`. Hence large killers form a partial linear space
on the window: each ordered pair occurs at most once (pair ratio `R = 1`).

This is the exact residue of the Tape salvage test (2026-12-16): the cap
hypothesis `max_a m_a ≤ K` is false worst-case in-window (CRT), and the
small-prime interface relocates the wall; pair uniqueness itself is
unconditional and elementary. Parts (i)/(iii) remain open; nothing here
proves `ScaleBlock` or `LevDeficit`.
-/

@[expose] public section

namespace FCReference.Erdos460.WeightedCap

/-- Core arithmetic: coprime `p, q > 2^K` both dividing `a' - a` with
`a ≤ a' < 2^(2K)` force `a = a'`, since `pq > 2^(2K) > a' - a`. -/
theorem eq_of_coprime_dvd_sub {K p q a a' : Nat}
    (hp : 2 ^ K < p) (hq : 2 ^ K < q) (hcop : Nat.Coprime p q)
    (ha' : a' < 2 ^ (2 * K)) (hle : a ≤ a')
    (hpa : p ∣ a' - a) (hqa : q ∣ a' - a) : a = a' := by
  have hpq : p * q ∣ a' - a := hcop.mul_dvd_of_dvd_of_dvd hpa hqa
  have hgt : 2 ^ (2 * K) < p * q := by
    have h1 : 2 ^ K * 2 ^ K < p * q :=
      Nat.mul_lt_mul_of_lt_of_le hp (Nat.le_of_lt hq)
        (Nat.lt_trans (Nat.pow_pos (show 0 < 2 by decide)) hq)
    have h2 : 2 ^ K * 2 ^ K = 2 ^ (2 * K) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  rcases Nat.eq_zero_or_pos (a' - a) with h | h
  · omega
  · have := Nat.le_of_dvd h hpq
    omega

/-- Pair uniqueness in killer form: distinct large killers `p, q > 2^K`
(primes, so coprime) dividing both `n - a` and `n - a'` in integers,
with `a, a' ∈ [2^K, 2^(2K))`, force `a = a'`. Stated with nat
divisibility of the difference to stay core-only; the integer form
`p ∣ (n : ℤ) - a` implies `p ∣ a' - a ∨ p ∣ a - a'` by subtraction. -/
theorem pair_unique {K p q a a' : Nat}
    (hp : 2 ^ K < p) (hq : 2 ^ K < q) (hcop : Nat.Coprime p q)
    (ha : a < 2 ^ (2 * K)) (ha' : a' < 2 ^ (2 * K))
    (hpa : p ∣ a' - a) (hqa : q ∣ a' - a)
    (hpa' : p ∣ a - a') (hqa' : q ∣ a - a') : a = a' := by
  rcases Nat.le_total a a' with h | h
  · exact eq_of_coprime_dvd_sub hp hq hcop ha' h hpa hqa
  · exact (eq_of_coprime_dvd_sub hp hq hcop ha h hpa' hqa').symm

-- Boundary / falsifier controls (kernel-checked):
-- p = q is not excluded by coprimality alone unless p = 1; p ≤ 2^K can
-- recur: K = 2, p = 3 ≤ 4, q = 5 > 4, a = 4, a' = 19 < 16 is false, so
-- use a = 4, a' = 4 + 15 = 19 ≥ 2^(2K) = 16: recurrence needs room pq.
example : ¬ (19 < 2 ^ (2 * 2)) := by decide
-- Positive instance: no distinct a, a' < 16 share killers 5 and 7 (K = 2).
example : ∀ a a' : Nat, a < 16 → a' < 16 → 5 ∣ a' - a → 7 ∣ a' - a →
    5 ∣ a - a' → 7 ∣ a - a' → a = a' :=
  fun a a' ha ha' h1 h2 h3 h4 =>
    pair_unique (K := 2) (by decide) (by decide) (by decide) ha ha' h1 h2 h3 h4

end FCReference.Erdos460.WeightedCap
