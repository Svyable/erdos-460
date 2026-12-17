import Mathlib

namespace Erdos1210.SemiprimeRounding

/-- A repeated factor of distinct translates in the same width-D window
    is strictly smaller than D. No primality assumption is needed. -/
theorem repeated_factor_lt_width {n D u v p : ℕ}
    (hu : n - D ≤ u) (hu' : u < n)
    (hv : n - D ≤ v) (hv' : v < n)
    (hne : u ≠ v) (hpu : p ∣ u) (hpv : p ∣ v) : p < D := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hpos : 0 < v - u := by omega
    have hdiv : p ∣ v - u := Nat.dvd_sub hpv hpu
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  · have hpos : 0 < u - v := by omega
    have hdiv : p ∣ u - v := Nat.dvd_sub hpu hpv
    have hle := Nat.le_of_dvd hpos hdiv
    omega

/-- A product of two positive factors cannot have both factors repeated
    in a window of width at most sqrt(n). -/
theorem square_window_product_no_two_small_factors {n D p q : ℕ}
    (hp : 0 < p) (hpD : p < D) (hqD : q < D)
    (hlo : n - D ≤ p * q) (hs : D * D ≤ n) : False := by
  have hp' : p ≤ D - 1 := by omega
  have hq' : q ≤ D - 1 := by omega
  have hmul : p * q ≤ (D - 1) * (D - 1) := Nat.mul_le_mul hp' hq'
  have hd : 0 < D - 1 := by omega
  have heq : D - 1 + 1 = D := by omega
  have hgap : (D - 1) * (D - 1) + D < D * D := by
    calc
      (D - 1) * (D - 1) + D =
          (D - 1) * (D - 1) + (D - 1 + 1) := by rw [heq]
      _ < (D - 1 + 1) * (D - 1 + 1) := by nlinarith
      _ = D * D := by rw [heq]
  omega

/-- Finite arithmetic core of the squarefree-semiprime star-forest lemma.
    The two witnesses need not themselves be semiprimes. -/
theorem no_double_repeated_factors {n D p q u v : ℕ}
    (hp : 0 < p) (hs : D * D ≤ n)
    (hm : n - D ≤ p * q) (hm' : p * q < n)
    (hu : n - D ≤ u) (hu' : u < n)
    (hv : n - D ≤ v) (hv' : v < n)
    (hmu : p * q ≠ u) (hmv : p * q ≠ v)
    (hpu : p ∣ u) (hqv : q ∣ v) : False := by
  have hpM : p ∣ p * q := ⟨q, rfl⟩
  have hqM : q ∣ p * q := ⟨p, Nat.mul_comm p q⟩
  have hpD := repeated_factor_lt_width hm hm' hu hu' hmu hpM hpu
  have hqD := repeated_factor_lt_width hm hm' hv hv' hmv hqM hqv
  exact square_window_product_no_two_small_factors hp hpD hqD hm hs

-- Beyond the square-root window the triangle 6,10,15 is legal.
example : 16 - 10 ≤ 6 ∧ 6 < 16 ∧ 16 - 10 ≤ 10 ∧ 10 < 16 ∧
    16 - 10 ≤ 15 ∧ 15 < 16 ∧ 2 ∣ 6 ∧ 2 ∣ 10 ∧ 3 ∣ 6 ∧ 3 ∣ 15 := by decide

-- Allowing higher powers destroys the short-window star property:
-- 36 = 2^2 * 3^2 shares 2 with 34 and 3 with 33, all in [31,37).
example : 6 * 6 ≤ 37 ∧ 37 - 6 ≤ 33 ∧ 33 < 37 ∧
    37 - 6 ≤ 34 ∧ 34 < 37 ∧ 37 - 6 ≤ 36 ∧ 36 < 37 ∧
    2 ∣ 34 ∧ 2 ∣ 36 ∧ 3 ∣ 33 ∧ 3 ∣ 36 := by decide

#print axioms repeated_factor_lt_width
#print axioms square_window_product_no_two_small_factors
#print axioms no_double_repeated_factors


/-- In a square-root window the larger semiprime factor is at least the width. -/
theorem short_larger_factor_large {n D p q : ℕ}
    (hp : 0 < p) (hpq : p < q)
    (hD : D * D ≤ n) (hm : n - D ≤ p * q) : D ≤ q := by
  by_contra h
  have hqD : q < D := by omega
  exact square_window_product_no_two_small_factors hp (by omega) hqD hm hD

/-- The larger factor cannot divide another integer in the same short window. -/
theorem short_larger_factor_unique {n D p q u : ℕ}
    (hp : 0 < p) (hpq : p < q) (hD : D * D ≤ n)
    (hm : n - D ≤ p * q) (hmn : p * q < n)
    (hu : n - D ≤ u) (hun : u < n) (hne : p * q ≠ u) :
    ¬ q ∣ u := by
  intro hqu
  have hqM : q ∣ p * q := ⟨p, Nat.mul_comm p q⟩
  have hlt := repeated_factor_lt_width hm hmn hu hun hne hqM hqu
  have hge := short_larger_factor_large hp hpq hD hm
  omega

/-- Distinct owner classes in the short window are arithmetically compatible. -/
theorem different_short_owners_coprime {n D p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hrs : r < s) (hD : D * D ≤ n)
    (hm : n - D ≤ p * q) (hmn : p * q < n)
    (hk : n - D ≤ r * s) (hkn : r * s < n)
    (hne : p * q ≠ r * s) (ho : p ≠ r) :
    Nat.Coprime (p * q) (r * s) := by
  have hqnot : ¬ q ∣ r * s :=
    short_larger_factor_unique hp.pos hpq hD hm hmn hk hkn hne
  have hsnot : ¬ s ∣ p * q :=
    short_larger_factor_unique hr.pos hrs hD hk hkn hm hmn (Ne.symm hne)
  have hps : p ≠ s := by
    intro heq
    apply hsnot
    rw [← heq]
    exact ⟨q, rfl⟩
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · apply Nat.coprime_mul_iff_right.mpr
    exact ⟨(Nat.coprime_primes hp hr).mpr ho, (Nat.coprime_primes hp hs).mpr hps⟩
  · exact hq.coprime_iff_not_dvd.mpr hqnot

#print axioms short_larger_factor_large
#print axioms short_larger_factor_unique
#print axioms different_short_owners_coprime

end Erdos1210.SemiprimeRounding
