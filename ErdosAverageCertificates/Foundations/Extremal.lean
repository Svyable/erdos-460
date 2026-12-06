module
public import ErdosAverageCertificates.Foundations.Definitions
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section


/-!
# Exact real interpretation of the finite extremum

The paper writes its extremal quantity as a supremum of real shifted weights.
Because `[1,n)` is finite, the supremum is attained.  This module proves that
the rational maximum used by the formalization is exactly the greatest
attainable real weight.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The paper's shifted reciprocal weight as a real number. -/
noncomputable def shiftedWeightR (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, 1 / ((n - a : ℕ) : ℝ)

theorem cast_shiftedWeightQ (n : ℕ) (A : Finset ℕ) :
    (shiftedWeightQ n A : ℝ) = shiftedWeightR n A := by
  simp [shiftedWeightQ, shiftedWeightR, Rat.cast_sum]

/-- The set of real weights attainable by admissible finite sets. -/
def attainableWeightsR (n : ℕ) : Set ℝ :=
  {x | ∃ A : Finset ℕ, Admissible n A ∧ shiftedWeightR n A = x}

theorem extremal_mem_attainableWeightsR (n : ℕ) :
    extremal n ∈ attainableWeightsR n := by
  obtain ⟨A, hA, hweight⟩ := exists_extremizer n
  refine ⟨A, hA, ?_⟩
  rw [← cast_shiftedWeightQ, hweight]
  rfl

theorem attainableWeight_le_extremal {n : ℕ} {x : ℝ}
    (hx : x ∈ attainableWeightsR n) : x ≤ extremal n := by
  obtain ⟨A, hA, rfl⟩ := hx
  rw [← cast_shiftedWeightQ, extremal]
  exact (Rat.cast_le (K := ℝ)).2 (shiftedWeightQ_le_extremalQ hA)

/-- `extremal n` is the greatest real weight attained by an admissible set;
in particular, the paper's finite supremum is a genuine maximum. -/
theorem extremal_isGreatest (n : ℕ) :
    IsGreatest (attainableWeightsR n) (extremal n) :=
  ⟨extremal_mem_attainableWeightsR n, fun _ hx ↦ attainableWeight_le_extremal hx⟩

end ErdosAverageCertificates
