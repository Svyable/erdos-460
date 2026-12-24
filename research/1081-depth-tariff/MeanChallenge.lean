/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Actual Cesàro mean of the literal FC proper-only greedy reciprocal sum.
-/
module
public import FC460Reference
open Filter
open scoped Topology BigOperators
@[expose] public noncomputable section
namespace FCProperMeanCertificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

theorem actual_average_converges (b : Bool) :
    ∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) := by sorry

theorem anchored_average_limit_le :
    ∃ μ : ℝ, Tendsto (average true) atTop (𝓝 μ) ∧ μ ≤ 7/5 := by sorry

theorem either_average_limit_le (b : Bool) :
    ∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧ μ ≤ 19/10 := by sorry

end FCProperMeanCertificate
