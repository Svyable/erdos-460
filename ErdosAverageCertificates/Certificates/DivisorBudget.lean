module
public import ErdosAverageCertificates.Foundations.Definitions
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section


/-!
# The divisor-budget certificate

This file formalizes Proposition `prop:divisor-budget` from the paper.  All
quantities are rational: the proposition only involves finite sums of rational
reciprocals, so no analytic completion or asymptotic input is needed.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The paper's prime-divisor weight
`rho(a) = sum_{p ∣ a} 1 / p`, represented exactly in `ℚ`. -/
def rhoQ (a : ℕ) : ℚ :=
  ∑ p ∈ a.primeFactors, 1 / (p : ℚ)

/-- The positive part of a rational number. -/
def positivePartQ (x : ℚ) : ℚ :=
  max x 0

/-- The prime-reciprocal budget appearing in the divisor-budget inequality. -/
def primeReciprocalSumQ (n : ℕ) : ℚ :=
  ∑ p ∈ n.primesBelow, 1 / (p : ℚ)

/-- The total positive premium, restricted exactly as in the paper to `a > 1`. -/
def divisorBudgetPremiumQ (n : ℕ) (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, if 1 < a then
    positivePartQ (1 / ((n - a : ℕ) : ℚ) - rhoQ a)
  else 0

theorem rhoQ_nonneg (a : ℕ) : 0 ≤ rhoQ a := by
  apply Finset.sum_nonneg
  intro p hp
  exact div_nonneg zero_le_one (Nat.cast_nonneg p)

/-- Distinct members of an admissible set have disjoint prime-factor finsets. -/
theorem primeFactors_pairwiseDisjoint {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    Set.PairwiseDisjoint (A : Set ℕ) Nat.primeFactors := by
  intro a ha b hb hab
  exact (hA.2 ha hb hab).disjoint_primeFactors

/-- Every prime used by an admissible member is strictly below `n`. -/
theorem biUnion_primeFactors_subset_primesBelow {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    A.biUnion Nat.primeFactors ⊆ n.primesBelow := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
  have ha_lt : a < n := (Finset.mem_Ico.mp (hA.1 ha)).2
  exact Nat.mem_primesBelow.mpr
    ⟨(Nat.le_of_mem_primeFactors hpa).trans_lt ha_lt,
      Nat.prime_of_mem_primeFactors hpa⟩

/-- Pairwise coprimality lets each prime reciprocal be spent at most once. -/
theorem sum_rhoQ_le_primeReciprocalSumQ {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    (∑ a ∈ A, rhoQ a) ≤ primeReciprocalSumQ n := by
  calc
    (∑ a ∈ A, rhoQ a) =
        ∑ p ∈ A.biUnion Nat.primeFactors, 1 / (p : ℚ) := by
      simpa [rhoQ] using
        (Finset.sum_biUnion (f := fun p : ℕ ↦ 1 / (p : ℚ))
          (primeFactors_pairwiseDisjoint hA)).symm
    _ ≤ ∑ p ∈ n.primesBelow, 1 / (p : ℚ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (biUnion_primeFactors_subset_primesBelow hA) (by
          intro p hp hnot
          exact div_nonneg zero_le_one (Nat.cast_nonneg p))
    _ = primeReciprocalSumQ n := rfl

/-- The elementary positive-part inequality used for every `a > 1`. -/
theorem shiftedReciprocal_le_rhoQ_add_positivePartQ (n a : ℕ) :
    1 / ((n - a : ℕ) : ℚ) ≤
      rhoQ a + positivePartQ (1 / ((n - a : ℕ) : ℚ) - rhoQ a) := by
  simpa [positivePartQ, add_comm] using
    ((sub_le_iff_le_add).mp
      (le_max_left (1 / ((n - a : ℕ) : ℚ) - rhoQ a) 0))

/-- The contribution of the possible member `1` is at most one. -/
theorem shiftedReciprocal_one_le_one {n : ℕ} (hn : 1 < n) :
    1 / ((n - 1 : ℕ) : ℚ) ≤ 1 := by
  have hdenNat : 1 ≤ n - 1 := by omega
  have hdenRat : (1 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast hdenNat
  simpa using (one_div_le_one_div_of_le (show (0 : ℚ) < 1 by norm_num) hdenRat)

/-- **Divisor-budget inequality** (`prop:divisor-budget`).

For every pairwise-coprime `A ⊆ [1,n)`, its shifted reciprocal weight is at
most the possible contribution of `1`, plus the sum of reciprocal primes below
`n`, plus the positive premiums of the members `a > 1`.
-/
theorem divisorBudgetQ {n : ℕ} {A : Finset ℕ} (hA : Admissible n A) :
    shiftedWeightQ n A ≤
      1 + primeReciprocalSumQ n + divisorBudgetPremiumQ n A := by
  have hterm : ∀ a ∈ A,
      1 / ((n - a : ℕ) : ℚ) ≤
        (if a = 1 then 1 else 0) + rhoQ a +
          (if 1 < a then
            positivePartQ (1 / ((n - a : ℕ) : ℚ) - rhoQ a)
          else 0) := by
    intro a ha
    by_cases ha_one : a = 1
    · subst a
      have hn : 1 < n := (Finset.mem_Ico.mp (hA.1 ha)).2
      simpa [rhoQ] using shiftedReciprocal_one_le_one hn
    · have ha_pos : 1 ≤ a := (Finset.mem_Ico.mp (hA.1 ha)).1
      have ha_gt_one : 1 < a := lt_of_le_of_ne ha_pos (Ne.symm ha_one)
      simpa [ha_one, ha_gt_one] using
        shiftedReciprocal_le_rhoQ_add_positivePartQ n a
  have hone : (∑ a ∈ A, if a = 1 then (1 : ℚ) else 0) ≤ 1 := by
    classical
    by_cases h : 1 ∈ A <;> simp [h]
  have hrho := sum_rhoQ_le_primeReciprocalSumQ hA
  calc
    shiftedWeightQ n A ≤
        ∑ a ∈ A, ((if a = 1 then 1 else 0) + rhoQ a +
          (if 1 < a then
            positivePartQ (1 / ((n - a : ℕ) : ℚ) - rhoQ a)
          else 0)) := by
      exact Finset.sum_le_sum hterm
    _ = (∑ a ∈ A, if a = 1 then (1 : ℚ) else 0) +
          (∑ a ∈ A, rhoQ a) + divisorBudgetPremiumQ n A := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rfl
    _ ≤ 1 + primeReciprocalSumQ n + divisorBudgetPremiumQ n A :=
      add_le_add (add_le_add hone hrho) le_rfl

/-- The divisor-budget inequality with the paper's restricted-sum notation exposed. -/
theorem divisorBudgetQ_explicit {n : ℕ} {A : Finset ℕ} (hA : Admissible n A) :
    shiftedWeightQ n A ≤
      1 + (∑ p ∈ n.primesBelow, 1 / (p : ℚ)) +
        ∑ a ∈ A with 1 < a,
          positivePartQ (1 / ((n - a : ℕ) : ℚ) - rhoQ a) := by
  rw [Finset.sum_filter]
  simpa [primeReciprocalSumQ, divisorBudgetPremiumQ] using divisorBudgetQ hA

end ErdosAverageCertificates
