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
namespace FCProperMeanCertificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

theorem actual_average_converges (b : Bool) :
    ∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) :=
  FCReference.Erdos460.actualProperMean_converges b

theorem anchored_average_limit_le :
    ∃ μ : ℝ, Tendsto (average true) atTop (𝓝 μ) ∧ μ ≤ 7/5 :=
  FCReference.Erdos460.actualProperMean_anchored_limit_le_14

theorem either_average_limit_le (b : Bool) :
    ∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧ μ ≤ 19/10 := by
  obtain ⟨μ,hμ⟩ := FCReference.Erdos460.actualProperMean_converges b
  refine ⟨μ,hμ,le_of_tendsto hμ ?_⟩
  filter_upwards [Erdos460.CutoffOptimizer.eventual_proper_prefix_nineteen_tenths,
    eventually_ge_atTop (1:ℕ)] with N hN hpos
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ) ≤ 19/10
  apply (div_le_iff₀ hNr).2
  simp_rw [FCReference.Erdos460.properSum_eq]
  exact hN (FCReference.Erdos460.translates b) (FCReference.Erdos460.translates_admissible b)

end FCProperMeanCertificate
#print axioms FCProperMeanCertificate.actual_average_converges
#print axioms FCProperMeanCertificate.anchored_average_limit_le
#print axioms FCProperMeanCertificate.either_average_limit_le
