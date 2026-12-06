module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Finite Markov and Chebyshev inequalities

The paper's quantitative almost-all statements use counting measure on finite
integer intervals.  These lemmas keep that argument finite and explicit.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- Indices on which `f` deviates from `μ` by more than `t`. -/
noncomputable def exceptionalSet {α : Type*} (s : Finset α)
    (f : α → ℝ) (μ t : ℝ) : Finset α := by
  classical
  exact s.filter fun i ↦ t < |f i - μ|

theorem exceptionalSet_subset {α : Type*} {s : Finset α}
    {f : α → ℝ} {μ t : ℝ} : exceptionalSet s f μ t ⊆ s :=
  Finset.filter_subset _ _

theorem sq_threshold_lt_sq_deviation {x μ t : ℝ} (ht : 0 ≤ t)
    (h : t < |x - μ|) : t ^ 2 < (x - μ) ^ 2 := by
  have habs_nonneg : 0 ≤ |x - μ| := abs_nonneg _
  nlinarith [sq_abs (x - μ)]

/-- Finite counting-measure Chebyshev inequality, before division by the
threshold.  This form avoids all positivity side conditions on division. -/
theorem threshold_sq_mul_exceptionalCard_le_sum_sq {α : Type*}
    (s : Finset α) (f : α → ℝ) (μ t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * (exceptionalSet s f μ t).card ≤
      ∑ i ∈ s, (f i - μ) ^ 2 := by
  classical
  let bad := exceptionalSet s f μ t
  have hpoint : ∀ i ∈ bad, t ^ 2 ≤ (f i - μ) ^ 2 := by
    intro i hi
    have hdev : t < |f i - μ| := (Finset.mem_filter.mp hi).2
    exact (sq_threshold_lt_sq_deviation ht hdev).le
  calc
    t ^ 2 * (bad.card : ℝ) = bad.card • (t ^ 2) := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ bad, (f i - μ) ^ 2 :=
      Finset.card_nsmul_le_sum bad (fun i ↦ (f i - μ) ^ 2) (t ^ 2) hpoint
    _ ≤ ∑ i ∈ s, (f i - μ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact exceptionalSet_subset
      · intro i _ _
        positivity

/-- Divided form of finite Chebyshev's inequality. -/
theorem exceptionalCard_le_sum_sq_div {α : Type*}
    (s : Finset α) (f : α → ℝ) (μ t : ℝ) (ht : 0 < t) :
    ((exceptionalSet s f μ t).card : ℝ) ≤
      (∑ i ∈ s, (f i - μ) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  simpa [mul_comm] using
    threshold_sq_mul_exceptionalCard_le_sum_sq s f μ t ht.le

/-- A finite Markov inequality for nonnegative functions. -/
theorem threshold_mul_filterCard_le_sum {α : Type*}
    (s : Finset α) (f : α → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    t * ((s.filter fun i ↦ t < f i).card : ℝ) ≤ ∑ i ∈ s, f i := by
  classical
  let bad := s.filter fun i ↦ t < f i
  have hpoint : ∀ i ∈ bad, t ≤ f i := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2.le
  calc
    t * (bad.card : ℝ) = bad.card • t := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ bad, f i := Finset.card_nsmul_le_sum bad f t hpoint
    _ ≤ ∑ i ∈ s, f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro i hi _
        exact hf i hi

end ErdosAverageCertificates
