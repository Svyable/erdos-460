module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# The finite shifted pairwise-coprime extremal problem

This file fixes the exact semantics of the paper's basic quantities.  The
extremal value is first defined in `ℚ`, where every finite shifted reciprocal
sum lives, and then cast to `ℝ` for asymptotic statements.

The paper uses the convention `P⁻(1) = ∞`.  Mathlib instead has
`Nat.minFac 1 = 1`, so roughness is deliberately represented by the predicate
`IsRough` and special-cases `1`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- A finite set of positive integers is pairwise coprime. -/
def PairwiseCoprime (A : Finset ℕ) : Prop :=
  (A : Set ℕ).Pairwise Nat.Coprime

/-- The admissible sets in the definition of the paper's extremal quantity. -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ PairwiseCoprime A

/-- The rational shifted reciprocal weight of a finite set. -/
def shiftedWeightQ (n : ℕ) (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, 1 / ((n - a : ℕ) : ℚ)

/-- Every admissible subset of `[1,n)`; this is an explicit finite search space. -/
noncomputable def admissibleSets (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Ico 1 n).powerset.filter (Admissible n)

@[simp]
theorem mem_admissibleSets {n : ℕ} {A : Finset ℕ} :
    A ∈ admissibleSets n ↔ Admissible n A := by
  simp [admissibleSets, Admissible]

@[simp]
theorem empty_admissible (n : ℕ) : Admissible n ∅ := by
  simp [Admissible, PairwiseCoprime]

theorem admissibleSets_nonempty (n : ℕ) : (admissibleSets n).Nonempty :=
  ⟨∅, by simp⟩

/-- The finite set of all attainable rational shifted reciprocal weights. -/
noncomputable def attainableWeights (n : ℕ) : Finset ℚ := by
  classical
  exact (admissibleSets n).image (shiftedWeightQ n)

theorem attainableWeights_nonempty (n : ℕ) : (attainableWeights n).Nonempty := by
  refine ⟨0, ?_⟩
  refine Finset.mem_image.mpr ⟨∅, ?_, ?_⟩
  · exact mem_admissibleSets.mpr (empty_admissible n)
  · simp [shiftedWeightQ]

/-- The exact finite rational maximum corresponding to `M(n)` in the paper. -/
noncomputable def extremalQ (n : ℕ) : ℚ :=
  (attainableWeights n).max' (attainableWeights_nonempty n)

/-- The paper's extremal quantity, embedded into the reals. -/
noncomputable def extremal (n : ℕ) : ℝ :=
  extremalQ n

theorem exists_extremizer (n : ℕ) :
    ∃ A : Finset ℕ, Admissible n A ∧ shiftedWeightQ n A = extremalQ n := by
  have hmax : extremalQ n ∈ attainableWeights n := by
    exact Finset.max'_mem _ _
  obtain ⟨A, hA, hw⟩ := Finset.mem_image.mp hmax
  exact ⟨A, mem_admissibleSets.mp hA, hw⟩

theorem shiftedWeightQ_le_extremalQ {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : shiftedWeightQ n A ≤ extremalQ n := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨A, mem_admissibleSets.mpr hA, rfl⟩

/-- `m` has no prime divisor at most `y`, with the paper's convention that
`1` is rough for every cutoff. -/
def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl

theorem isRough_of_minFac_lt {m y : ℕ} (h : y < m.minFac) :
    IsRough m y := by
  right
  intro p hp hpm
  exact h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpm)

theorem minFac_lt_of_isRough {m y : ℕ} (hm : m ≠ 1) (h : IsRough m y) :
    y < m.minFac := by
  rcases h with h_one | h_divisors
  · exact (hm h_one).elim
  exact h_divisors m.minFac (Nat.minFac_prime hm) (Nat.minFac_dvd m)

theorem isRough_iff_minFac {m y : ℕ} (hm : m ≠ 1) :
    IsRough m y ↔ y < m.minFac :=
  ⟨minFac_lt_of_isRough hm, isRough_of_minFac_lt⟩

/-- The finite rough-number counting function `R(x,y)`. -/
noncomputable def roughCount (x y : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun m ↦ IsRough m y).card

/-- The set underlying the self-rough construction in the paper. -/
noncomputable def selfRoughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun a ↦ IsRough a (n - a)

/-- The paper's finite self-rough lower sum, in rational form. -/
noncomputable def selfRoughSumQ (n : ℕ) : ℚ :=
  shiftedWeightQ n (selfRoughSet n)

end ErdosAverageCertificates
