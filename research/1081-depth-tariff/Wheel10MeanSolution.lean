/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Actual Cesàro mean of the literal FC proper-only greedy reciprocal sum.
-/
module
public import PrefixMask
open Filter
open scoped Topology BigOperators
@[expose] public noncomputable section
namespace FCProperMeanWheel10Certificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

/-- Existence of the actual mean, with a strictly improved bound in both conventions. -/
theorem actual_average_wheel10_strict (b : Bool) :
    ∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧
      μ < (if b then (477:ℝ)/500 else 1269/1000) :=
  FCReference.Erdos460.actualProperMean_wheel10_strict b

end FCProperMeanWheel10Certificate
#print axioms FCProperMeanWheel10Certificate.actual_average_wheel10_strict
