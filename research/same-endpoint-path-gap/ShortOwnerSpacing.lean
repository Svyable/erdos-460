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

end Erdos460.PathGapBudget
