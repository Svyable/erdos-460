import Mathlib

namespace QuotientCapacity

theorem composite_blocker_bound (m p k : ℕ)
    (hm : m = p * k) (hk : p ≤ k) : p * p ≤ m := by
  rw [hm]
  exact Nat.mul_le_mul_left p hk

theorem quotient_unique (L p x y k j : ℕ)
    (hp : L < p) (hx : x = p * k) (hy : y = p * j)
    (hxy : x ≤ y) (hgap : y - x ≤ L) : k = j := by
  by_contra hne
  have hpos : 0 < p := by omega
  have hkj : k < j := by
    by_contra hn
    have hle : j < k := by omega
    have hh := Nat.mul_lt_mul_of_pos_left hle hpos
    omega
  have hh := Nat.mul_le_mul_left p (show k + 1 ≤ j by omega)
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

end QuotientCapacity
#print axioms QuotientCapacity.composite_blocker_bound
#print axioms QuotientCapacity.quotient_unique
