import QuarterRough
import Mathlib.Tactic.Omega

set_option warningAsError true

/-!
# A second static wheel beyond half-rough forcing, for strict Erdős #460

In the anchored scan at an even endpoint, a quarter-rough candidate can only be
rejected by an earlier odd offset a - 2*p (or by a reserve collision).
Anchor-coprimality rules out reserve collisions. If 3 divides the endpoint
and 3 divides a + p for every possible p, each odd predecessor is a multiple
of 3 and therefore impossible in the anchored history.

This theorem concerns *the same* endpoint n and the strict n cutoff.
It is an unconditional finite forcing theorem, not a proof of divergence.
-/

namespace Erdos460.HalfRough

theorem quarter_three_wheel_forced {n a : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B)
    (he : n % 2 = 0) (hthree : 3 ∣ n)
    (ha : 8 ≤ a) (han : a < n) (hc : Quarter n a)
    (hcop : Nat.Coprime n a)
    (hmask : ∀ p, p.Prime → p ∣ n-a → 2*p ≤ a → 3 ∣ a+p) :
    B a := by
  by_contra hno
  rcases (quarter_omitted_iff hG ha han hc).mp hno with hodd | hres
  · obtain ⟨p, hp, hpd, htwice, hact⟩ := hodd
    have hbpos : 0 < a-2*p := by
      by_contra hnot
      have heq : a = 2*p := by omega
      have hpa : p ∣ a := by
        rw [heq]
        exact dvd_mul_left p 2
      have hn_eq : n = (n-a)+a := by omega
      have hpn : p ∣ n := by
        rw [hn_eq]
        exact Nat.dvd_add hpd hpa
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, hpa⟩) hcop
    have hB : B (a-2*p) := by
      rcases hact with hB | ⟨_, hzero⟩
      · exact hB
      · omega
    have hcb : Nat.Coprime (n-(a-2*p)) n := by
      have hactive : Active true B 0 := by simp [Active]
      exact ((hG (a-2*p)).mp hB).2.2 0 hbpos hactive
    have hdivb : 3 ∣ a-2*p := by
      have hh := hmask p hp hpd htwice
      have h3p : 3 ∣ 3*p := dvd_mul_right 3 p
      have heq : a-2*p = (a+p)-(3*p) := by omega
      rw [heq]
      exact Nat.dvd_sub hh h3p
    have hdivm : 3 ∣ n-(a-2*p) := Nat.dvd_sub hthree hdivb
    have hnc : ¬ Nat.Coprime (n-(a-2*p)) n :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, by decide, hdivm, hthree⟩
    exact hnc hcb
  · obtain ⟨p, hp, hpd, hshape⟩ := hres
    have hzero : reserve true n = 0 := by simp [reserve, he]
    rw [hzero] at hpd hshape
    simp only [Nat.sub_zero] at hpd
    simp only [Nat.zero_add] at hshape
    have hpa : p ∣ a := by
      rcases hshape with h | h
      · rw [h]
      · rw [h]
        exact dvd_mul_left p 3
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpa⟩) hcop

/-- A concrete new arithmetic regime: 23 is below half the offset,
but its only odd predecessor is excluded by the 3-wheel. -/
theorem three_wheel_arithmetic_control :
    (30030 : ℕ) - 61 = 23 * 1303 ∧
    Nat.Prime 23 ∧ Nat.Prime 1303 ∧
    Nat.Coprime 30030 61 ∧
    2*23 ≤ 61 ∧ 61 < 4*23 ∧
    3 ∣ 61+23 ∧ 3 ∣ 61-2*23 := by decide

#print axioms quarter_three_wheel_forced
#print axioms three_wheel_arithmetic_control
end Erdos460.HalfRough
