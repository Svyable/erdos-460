/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Actual Cesàro mean of the literal FC proper-only greedy reciprocal sum.
-/
module
public import PrefixMask
open Filter FCReference.Erdos460
open scoped Topology BigOperators
@[expose] public noncomputable section
namespace FCProperMeanWheel10Certificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

/-- Existence of the actual mean, with a strictly improved bound in both conventions. -/
theorem actual_average_wheel10_strict (b : Bool) :
    (∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧ μ < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000)) ∧
    ∀ᶠ N in atTop, average b N < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) :=
  by
    have hS : wheel10Primes ⊆ (Finset.range (_root_.Erdos460.ElementaryDyadic.bandBase (1+1))).filter Nat.Prime := by decide
    obtain ⟨μ,hμ,hbound⟩ := actualProperMean_limit_le_of_owner_tariff b wheel10Primes 1
      (by decide) hS (wheel10Majorant b) (wheel10AverageRat b:ℝ)
      (wheel10Majorant_ge b) (wheel10Majorant_tendsto b)
    rw [wheel10_removed_limit] at hbound
    have hlt : μ < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) := by
      cases b <;> rw [wheel10AverageRat_eval] at hbound <;> norm_num at hbound ⊢ <;> linarith
    exact ⟨⟨μ,hμ,hlt⟩,hμ.eventually_lt_const hlt⟩

end FCProperMeanWheel10Certificate
#print axioms FCProperMeanWheel10Certificate.actual_average_wheel10_strict
