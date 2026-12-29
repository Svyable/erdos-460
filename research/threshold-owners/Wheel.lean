-- SPDX-License-Identifier: MIT
import Supply
set_option autoImplicit false
namespace Erdos460.Threshold
open Finset ForcedDescent

/-- Targets surviving 2 and 3 whose label p lies in the first six quotient
slots. The union T can span arbitrarily many disjoint offset bands. -/
def Row (n p d : ℕ) : Prop :=
  d < n ∧ p ≤ d ∧ d < 7*p ∧ p ∣ n-d ∧ ¬ 2 ∣ n-d ∧ ¬ 3 ∣ n-d

variable {n p d e D : ℕ} {R T P : Finset ℕ} {w : ℕ → ℕ}

private theorem quotient (h : Row n p d) :
    (n-d)/p % 6 ∈ ({1,5} : Finset ℕ) ∧ n = d + p*((n-d)/p) := by
  obtain ⟨a,_,_,div,two,three⟩ := h
  have eq := Nat.mul_div_cancel' div
  have t : ¬2 ∣ (n-d)/p := fun hh => two (eq ▸ Nat.dvd_mul_left_of_dvd hh p)
  have s : ¬3 ∣ (n-d)/p := fun hh => three (eq ▸ Nat.dvd_mul_left_of_dvd hh p)
  exact ⟨by simp only [mem_insert,mem_singleton]; omega, by omega⟩

private theorem spread (h : Row n p d) (g : Row n p e) (lt : d < e) :
    (n-e)/p + 2 ≤ (n-d)/p ∧ (n-d)/p < (n-e)/p + 6 ∧ d + 2*p ≤ e := by
  obtain ⟨hd,eqd⟩ := quotient h
  obtain ⟨he,eqe⟩ := quotient g
  simp only [mem_insert,mem_singleton] at hd he
  have hi : (n-e)/p < (n-d)/p := by
    by_contra! le
    have := Nat.mul_le_mul_left p le
    omega
  have diff : (n-e)/p + 2 ≤ (n-d)/p := by omega
  have bound := Nat.mul_le_mul_left p diff
  rw [Nat.mul_add, Nat.mul_comm p 2] at bound
  refine ⟨diff,?_,by omega⟩
  by_contra! le
  have hh := Nat.mul_le_mul_left p le
  rw [Nat.mul_add, Nat.mul_comm p 6] at hh
  have := h.2.1
  have := g.2.2.1
  omega

theorem two_slots (rows : ∀ d ∈ R, Row n p d) : R.card ≤ 2 := by
  have inj : Set.InjOn (fun d => (n-d)/p % 6) (R : Set ℕ) := by
    intro a ha b hb eq
    change (n-a)/p % 6 = (n-b)/p % 6 at eq
    rcases lt_trichotomy a b with h|h|h
    · have := spread (rows a ha) (rows b hb) h
      omega
    · exact h
    · have := spread (rows b hb) (rows a ha) h
      omega
  exact (card_le_card_of_injOn _ (fun d hd => (quotient (rows d hd)).1) inj).trans
    (by decide : ({1,5} : Finset ℕ).card ≤ 2)

/-- Cleared denominators. Across all bands a single p costs at most 4/(3p).
At most one target lies below 3p. -/
theorem row_price (rows : ∀ d ∈ R, Row n p d) (rate : ∀ d ∈ R, w d * d ≤ D) :
    (∑ d ∈ R, w d) * (3*p) ≤ 4*D := by
  have short : (R.filter (· < 3*p)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,la⟩ := mem_filter.mp ha
    obtain ⟨hb,lb⟩ := mem_filter.mp hb
    have ap := (rows _ ha).2.1
    have bp := (rows _ hb).2.1
    rcases lt_trichotomy a b with h|h|h
    · have := (spread (rows a ha) (rows b hb) h).2.2
      omega
    · exact h
    · have := (spread (rows b hb) (rows a ha) h).2.2
      omega
  calc
    _ ≤ ∑ d ∈ R, (D + if d < 3*p then 2*D else 0) := by
      rw [sum_mul]
      apply sum_le_sum
      intro d hd
      split
      · have h := (Nat.mul_le_mul_left (w d) (rows d hd).2.1).trans (rate d hd)
        rw [← Nat.mul_assoc, Nat.mul_comm (w d) 3, Nat.mul_assoc]
        omega
      · rename_i h
        exact (Nat.mul_le_mul_left _ (Nat.le_of_not_lt h)).trans (rate d hd)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
      simp only [nsmul_eq_mul, Nat.cast_id]
      have h1 := Nat.mul_le_mul_right D (two_slots rows)
      have h2 := Nat.mul_le_mul_right (2*D) short
      omega

open scoped Classical in

/-- A single union of targets in any bands. Only 2, 3 and primes p with
7p ≤ d have to be sieved before applying the price bound. -/
theorem rough_wheel (valid : ∀ d ∈ T, 0 < d ∧ d < n ∧ ¬ 2 ∣ n-d ∧ ¬ 3 ∣ n-d)
    (sieved : ∀ d ∈ T, ∀ p, ForcedDescent.Prime p → p ∣ n-d → 7*p ≤ d → False)
    (labels : ∀ d ∈ T, ∀ p, ForcedDescent.Prime p → p ∣ n-d → p ≤ d → p ∈ P)
    (positive : ∀ p ∈ P, 0 < p)
    (rate : ∀ d ∈ T, w d * d ≤ D) :
    (∑ d ∈ T, if Forced n d then 0 else w d) ≤ ∑ p ∈ P, (4*D)/(3*p) := by
  classical
  let R := fun p => T.filter (Row n p)
  have bound (p) (hp : p ∈ P) : (∑ d ∈ R p, w d) ≤ 4*D/(3*p) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (positive p hp))).mpr
    exact row_price (fun _ hd => (mem_filter.mp hd).2) (fun d hd => rate d (mem_filter.mp hd).1)
  calc
    _ ≤ ∑ p ∈ P, ∑ d ∈ R p, w d := by
      simp only [R,sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      by_cases h : Forced n d
      · simp [h]
      obtain ⟨pd,dn,two,three⟩ := valid d hd
      have neg := (forced_iff_rough pd dn).not.mp h
      push Not at neg
      obtain ⟨p,hp,div,le⟩ := neg
      have hr : Row n p d := ⟨dn,le,Nat.lt_of_not_ge (sieved d hd p hp div),div,two,three⟩
      exact le_trans (by simp [h,hr]) (single_le_sum (fun _ _ => Nat.zero_le _)
        (labels d hd p hp div le))
    _ ≤ _ := sum_le_sum bound

/-- At n=40 both the constant and the open upper endpoint matter. -/
theorem sharp :
    Row 40 5 5 ∧ Row 40 5 15 ∧
    (105 / 5 + 105 / 15) * (3 * 5) = 4 * (105 : ℕ) ∧
    35 = 7*5 ∧ 5 ∣ 40-35 ∧ ¬ 2 ∣ 40-35 ∧ ¬ 3 ∣ 40-35 ∧
    (105 / 5 + 105 / 15 + 105 / 35) * (3 * 5) > 4 * (105 : ℕ) := by
  unfold Row
  decide

end Erdos460.Threshold
