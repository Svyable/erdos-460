import Mathlib

namespace ChowlaAdapter

open Finset

/-- Prefix of a correlation sequence, indexed from offset one. -/
def prefix (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, c (i + 1)

/-- Finite summation by parts, with arbitrary real weights. -/
theorem abel (c w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, c (i + 1) * w (i + 1)) =
      prefix c N * w (N + 1) +
        ∑ i ∈ range N, prefix c (i + 1) * (w (i + 1) - w (i + 2)) := by
  induction N with
  | zero => simp [prefix]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : prefix c (N + 1) = prefix c N + c (N + 1) := by
      simp only [prefix, Finset.sum_range_succ]
    rw [hp]
    ring

/-- Exact endpoint-local reciprocal transfer. No correlation conjecture is assumed. -/
theorem reciprocal_abel (c : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, c (i + 1) * ((i + 1 : ℕ) : ℝ)⁻¹) =
      prefix c N * ((N + 1 : ℕ) : ℝ)⁻¹ +
        ∑ i ∈ range N, prefix c (i + 1) *
          (((i + 1 : ℕ) : ℝ)⁻¹ - ((i + 2 : ℕ) : ℝ)⁻¹) := by
  exact abel c (fun j => (j : ℝ)⁻¹) N

/-- Uniform prefix control transfers to any nonnegative decreasing weight. -/
theorem weighted_bound (c w : ℕ → ℝ) (N : ℕ) (B : ℕ → ℝ)
    (h : ∀ j, j ≤ N → |prefix c j| ≤ B j)
    (hw : 0 ≤ w (N + 1))
    (hd : ∀ i ∈ range N, w (i + 2) ≤ w (i + 1)) :
    |∑ i ∈ range N, c (i + 1) * w (i + 1)| ≤
      B N * w (N + 1) +
        ∑ i ∈ range N, B (i + 1) * (w (i + 1) - w (i + 2)) := by
  rw [abel]
  calc
    _ ≤ |prefix c N * w (N + 1)| +
        |∑ i ∈ range N, prefix c (i + 1) * (w (i + 1) - w (i + 2))| :=
      abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right (h N le_rfl) hw
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        have hh : i + 1 ≤ N := by
          have := Finset.mem_range.mp hi
          omega
        have hn := sub_nonneg.mpr (hd i hi)
        rw [abs_mul, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_right (h _ hh) hn

/-- Specialization to arbitrary finite shifted multiplicative correlations.
The caller supplies the arithmetic function and endpoint-local estimates. -/
def correlation (f : ℕ → ℝ) (shifts : Finset ℕ) (n a : ℕ) : ℝ :=
  ∏ h ∈ shifts, f (n - a + h)

theorem correlation_abel (f : ℕ → ℝ) (shifts : Finset ℕ) (n N : ℕ) :
    (∑ i ∈ range N, correlation f shifts n (i + 1) * ((i + 1 : ℕ) : ℝ)⁻¹) =
      prefix (correlation f shifts n) N * ((N + 1 : ℕ) : ℝ)⁻¹ +
        ∑ i ∈ range N, prefix (correlation f shifts n) (i + 1) *
          (((i + 1 : ℕ) : ℝ)⁻¹ - ((i + 2 : ℕ) : ℝ)⁻¹) :=
  reciprocal_abel _ _

end ChowlaAdapter

#print axioms ChowlaAdapter.abel
#print axioms ChowlaAdapter.weighted_bound
#print axioms ChowlaAdapter.correlation_abel
