import Mathlib

open Finset

namespace RoughChowlaTransfer

/-- Abel summation with the residual weight left at index N. -/
theorem abel (f w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, f i * w i) =
      (∑ i ∈ range N, f i) * w N +
      ∑ i ∈ range N, (∑ j ∈ range (i + 1), f j) * (w i - w (i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := f)]
    rw [sum_range_succ (f := fun i => (∑ j ∈ range (i + 1), f j) * (w i - w (i + 1)))]
    simp only [sum_range_succ (n := N) (f := f)]
    ring

/-- A one-sided prefix discrepancy bound transfers to decreasing weights. -/
theorem weighted_le (f w : ℕ → ℝ) (B : ℝ) (N : ℕ)
    (h : ∀ k ≤ N, (∑ i ∈ range k, f i) ≤ B)
    (hw : ∀ k, w (k + 1) ≤ w k) (hwN : 0 ≤ w N) :
    (∑ i ∈ range N, f i * w i) ≤ B * w 0 := by
  rw [abel]
  calc
    _ ≤ B * w N + ∑ i ∈ range N, B * (w i - w (i + 1)) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (h N le_rfl) hwN)
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (h (i + 1) (by have := mem_range.mp hi; omega))
          (sub_nonneg.mpr (hw i))
    _ = B * w 0 := by
      rw [← mul_sum, ← mul_add]
      congr 1
      clear h hwN
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]
        linarith

theorem weighted_abs_le (f w : ℕ → ℝ) (B : ℝ) (N : ℕ)
    (h : ∀ k ≤ N, |∑ i ∈ range k, f i| ≤ B)
    (hw : ∀ k, w (k + 1) ≤ w k) (hwN : 0 ≤ w N) :
    |∑ i ∈ range N, f i * w i| ≤ B * w 0 := by
  apply abs_le.mpr
  refine ⟨?_, weighted_le f w B N (fun k hk => (abs_le.mp (h k hk)).2) hw hwN⟩
  have hneg := weighted_le (fun i => -f i) w B N (fun k hk => by
    rw [sum_neg_distrib]
    have := (abs_le.mp (h k hk)).1
    linarith) hw hwN
  simp only [neg_mul, sum_neg_distrib] at hneg
  linarith

#print axioms abel
#print axioms weighted_le
#print axioms weighted_abs_le

end RoughChowlaTransfer
