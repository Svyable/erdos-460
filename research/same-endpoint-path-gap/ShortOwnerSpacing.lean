import PathGapBudget

namespace Erdos460.PathGapBudget

/-- Repeated use of one coprime-to-two owner costs a full owner-sized
interval in half-gap coordinates. -/
theorem half_gap_spacing {n p i j : Nat}
    (hp : p.Coprime 2) (hn : 2 * j ≤ n) (hij : i < j)
    (hi : p ∣ n - 2 * i) (hj : p ∣ n - 2 * j) : p ≤ j - i := by
  have hd := Nat.dvd_sub hi hj
  have he : (n - 2 * i) - (n - 2 * j) = 2 * (j - i) := by omega
  rw [he] at hd
  exact Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_mul_left hd)

/-- A large odd owner has at most one positive short half-gap at a
fixed endpoint. -/
theorem short_half_gap_unique {n p H i j : Nat}
    (hp : p.Coprime 2) (hlarge : H ≤ p) (hn : 2 * H ≤ n)
    (hi0 : 0 < i) (hiH : i ≤ H) (hj0 : 0 < j) (hjH : j ≤ H)
    (hi : p ∣ n - 2 * i) (hj : p ∣ n - 2 * j) : i = j := by
  rcases (show i < j ∨ i = j ∨ j < i by omega) with h | h | h
  · have hs := half_gap_spacing hp (by omega) h hi hj
    omega
  · exact h
  · have hs := half_gap_spacing hp (by omega) h hj hi
    omega

/-- At a fixed endpoint, distinct short even-gap edges cannot reuse an
owner at least as large as the half-gap cutoff and coprime to two. -/
theorem short_edge_owner_unique {n H p t u : Nat}
    (hp : p.Coprime 2) (hlarge : H ≤ p) (hn : 2 * H ≤ n)
    (ht : p < t) (hu : p < u) (htn : t ≤ n) (hun : u ≤ n)
    (htH : t - p ≤ 2 * H) (huH : u - p ≤ 2 * H)
    (hte : (t - p) % 2 = 0) (hue : (u - p) % 2 = 0)
    (hdt : p ∣ n - t) (hdu : p ∣ n - u) : t = u := by
  have ht' := gap_dvd (Nat.le_of_lt ht) htn hdt
  have hu' := gap_dvd (Nat.le_of_lt hu) hun hdu
  rw [show t - p = 2 * ((t - p) / 2) by omega] at ht'
  rw [show u - p = 2 * ((u - p) / 2) by omega] at hu'
  have h := short_half_gap_unique hp hlarge hn
    (by omega) (by omega) (by omega) (by omega) ht' hu'
  omega

/-- The cutoff is sharp: 3 is one below 4, and two different allowed
short edges are realized at endpoint 17. -/
theorem repeats_below_cutoff :
    3 ∣ 17 - 5 ∧ 3 ∣ 17 - 11 ∧
    (5 - 3 : Nat) = 2 * 1 ∧ (11 - 3 : Nat) = 2 * 4 := by decide

#print axioms short_edge_owner_unique
#print axioms repeats_below_cutoff


/-- An actual least-divisor owner has only two regimes. A composite
translated target spends at least p squared; otherwise it is p itself. -/
theorem least_owner_square_or_reflection {n p t : Nat}
    (hp : 1 < p) (ht : p < t) (htn : t < n) (hd : p ∣ n - t)
    (hmin : ∀ q : Nat, 1 < q → q ∣ n - t → p ≤ q) :
    n = p + t ∨ p * (p + 1) ≤ n - (t - p) := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    by_cases hz : k = 0
    · simp only [hz, Nat.mul_zero] at hk
      omega
    · omega
  by_cases h1 : k = 1
  · left
    simp only [h1, Nat.mul_one] at hk
    omega
  · right
    have hdiv : k ∣ n - t := ⟨p, by rw [hk, Nat.mul_comm]⟩
    have hpk := hmin k (by omega) hdiv
    have hsum : n - (t - p) = p * k + p := by omega
    rw [hsum, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left p hpk) p

/-- Above the composite cutoff, the half-gap is an exact coordinate:
the target is in the narrow reflected window just right of the midpoint. -/
theorem large_short_owner_reflection {n p t H : Nat}
    (hp : 1 < p) (ht : p < t) (htn : t < n) (hd : p ∣ n - t)
    (hmin : ∀ q : Nat, 1 < q → q ∣ n - t → p ≤ q)
    (hlarge : n - (t - p) < p * (p + 1))
    (hshort : t - p ≤ 2 * H) :
    n = p + t ∧ n < 2 * t ∧ 2 * t ≤ n + 2 * H := by
  rcases least_owner_square_or_reflection hp ht htn hd hmin with hr | hc
  · omega
  · omega

-- A genuine composite case at the boundary: n - t = 9, owner = 3
-- and n - gap = 12 = p(p+1). The strict comparison cannot be weakened.
example : (16 : Nat) - (7 - 3) = 3 * (3 + 1) ∧ 16 ≠ 3 + 7 := by decide

#print axioms least_owner_square_or_reflection
#print axioms large_short_owner_reflection

end Erdos460.PathGapBudget
