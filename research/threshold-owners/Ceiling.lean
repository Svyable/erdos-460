-- SPDX-License-Identifier: MIT
import PrimeTail

/-! Scale check for the rank-one additive large sieve in constantterm/gln.
Independent rational calculation. No analytic theorem is assumed. -/
open Finset
namespace Erdos460.WheelTest

/-- Squared cost of the nonzero additive characters of a single modulus. -/
def energy (p : ℕ) : ℚ := ((p : ℚ)-1)/(p : ℚ)^2

theorem energy_lower {p H : ℕ} (lo : 2 ≤ p) (hi : p ≤ H) :
    1 ≤ 2 * (H : ℚ) * energy p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast lo
  have h : (p : ℚ) ≤ H := by exact_mod_cast hi
  have pos : (0 : ℚ) < p := by linarith
  rw [energy, ← mul_div_assoc, le_div_iff₀ (pow_pos pos 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (p : ℚ)-1 by linarith)]

/-- At the blanket scale L ≥ H² even two modulus rows consume at least
the square of the entire input mass, before the donor's constant. -/
theorem blanket_cost {p q H : ℕ} (a : 2 ≤ p) (b : p ≤ H)
    (c : 2 ≤ q) (d : q ≤ H) (w : ℕ → ℚ) :
    (∑ i ∈ range H, w i)^2 ≤ (H : ℚ)^2 * (energy p + energy q) *
      ∑ i ∈ range H, (w i)^2 := by
  have h : (1 : ℚ) ≤ H * (energy p + energy q) := by
    linarith [energy_lower a b, energy_lower c d]
  have hh : (H : ℚ) ≤ (H : ℚ)^2 * (energy p + energy q) := by
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)]
  let s := ∑ i ∈ range H, w i
  have cs : s^2 ≤ (H : ℚ) * ∑ i ∈ range H, (w i)^2 := by
    have pos : (0 : ℚ) < H := by exact_mod_cast (show 0 < H by omega)
    have z : 0 ≤ ∑ i ∈ range H, ((H : ℚ)^2 * (w i)^2 - (2 * H * s) * w i + s^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg ((H : ℚ)*w i - s)]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul] at z
    apply le_of_mul_le_mul_left _ pos
    unfold s at *
    linarith
  exact cs.trans (mul_le_mul_of_nonneg_right hh (sum_nonneg fun i _ => sq_nonneg _))

end Erdos460.WheelTest
