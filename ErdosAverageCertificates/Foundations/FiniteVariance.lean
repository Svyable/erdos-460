module
public import ErdosAverageCertificates.Foundations.FiniteMoments
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# Finite variance on dyadic integer intervals

The paper repeatedly works on `(N,2N]` with normalized counting measure.
This module supplies exact algebraic identities and the finite three-piece
variance bound used by its conditional full-variance criterion.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The finite dyadic interval `(N,2N]`. -/
def dyadicInterval (N : ℕ) : Finset ℕ :=
  Finset.Ioc N (2 * N)

@[simp]
theorem card_dyadicInterval (N : ℕ) : (dyadicInterval N).card = N := by
  simp [dyadicInterval]
  omega

/-- Counting mean of a real-valued function on `(N,2N]`. -/
noncomputable def dyadicMean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ dyadicInterval N, f n) / N

/-- Centered finite second moment on `(N,2N]`. -/
noncomputable def dyadicVariance (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ dyadicInterval N, (f n - dyadicMean N f) ^ 2

theorem dyadicMean_add (N : ℕ) (f g : ℕ → ℝ) :
    dyadicMean N (fun n ↦ f n + g n) = dyadicMean N f + dyadicMean N g := by
  simp only [dyadicMean, Finset.sum_add_distrib]
  ring

theorem dyadicMean_add_three (N : ℕ) (f g h : ℕ → ℝ) :
    dyadicMean N (fun n ↦ f n + g n + h n) =
      dyadicMean N f + dyadicMean N g + dyadicMean N h := by
  rw [show (fun n ↦ f n + g n + h n) =
      (fun n ↦ (f n + g n) + h n) by rfl,
    dyadicMean_add, dyadicMean_add]

theorem sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-- The variance of a three-piece decomposition is at most three times the
sum of the component variances. -/
theorem dyadicVariance_add_three_le (N : ℕ) (f g h : ℕ → ℝ) :
    dyadicVariance N (fun n ↦ f n + g n + h n) ≤
      3 * (dyadicVariance N f + dyadicVariance N g + dyadicVariance N h) := by
  rw [dyadicVariance, dyadicVariance, dyadicVariance, dyadicVariance,
    dyadicMean_add_three]
  calc
    (∑ n ∈ dyadicInterval N,
        (f n + g n + h n -
          (dyadicMean N f + dyadicMean N g + dyadicMean N h)) ^ 2) ≤
        ∑ n ∈ dyadicInterval N,
          3 * ((f n - dyadicMean N f) ^ 2 +
            (g n - dyadicMean N g) ^ 2 +
            (h n - dyadicMean N h) ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      have hid : f n + g n + h n -
          (dyadicMean N f + dyadicMean N g + dyadicMean N h) =
          (f n - dyadicMean N f) + (g n - dyadicMean N g) +
            (h n - dyadicMean N h) := by ring
      rw [hid]
      exact sq_add_three_le _ _ _
    _ = 3 * ((∑ n ∈ dyadicInterval N, (f n - dyadicMean N f) ^ 2) +
          (∑ n ∈ dyadicInterval N, (g n - dyadicMean N g) ^ 2) +
          ∑ n ∈ dyadicInterval N, (h n - dyadicMean N h) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem sq_add_four_le (w x y z : ℝ) :
    (w + x + y + z) ^ 2 ≤ 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (w - x), sq_nonneg (w - y), sq_nonneg (w - z),
    sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- Four-piece form, useful when a deterministic endpoint term is kept
separate from the shifted-prime tail. -/
theorem dyadicVariance_add_four_le (N : ℕ) (f g h k : ℕ → ℝ) :
    dyadicVariance N (fun n ↦ f n + g n + h n + k n) ≤
      4 * (dyadicVariance N f + dyadicVariance N g +
        dyadicVariance N h + dyadicVariance N k) := by
  rw [dyadicVariance, dyadicVariance, dyadicVariance, dyadicVariance,
    dyadicVariance]
  have hmean : dyadicMean N (fun n ↦ f n + g n + h n + k n) =
      dyadicMean N f + dyadicMean N g + dyadicMean N h + dyadicMean N k := by
    simp only [dyadicMean, Finset.sum_add_distrib]
    ring
  rw [hmean]
  calc
    (∑ n ∈ dyadicInterval N,
        (f n + g n + h n + k n -
          (dyadicMean N f + dyadicMean N g + dyadicMean N h +
            dyadicMean N k)) ^ 2) ≤
        ∑ n ∈ dyadicInterval N,
          4 * ((f n - dyadicMean N f) ^ 2 +
            (g n - dyadicMean N g) ^ 2 +
            (h n - dyadicMean N h) ^ 2 +
            (k n - dyadicMean N k) ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      have hid : f n + g n + h n + k n -
          (dyadicMean N f + dyadicMean N g + dyadicMean N h +
            dyadicMean N k) =
          (f n - dyadicMean N f) + (g n - dyadicMean N g) +
            (h n - dyadicMean N h) + (k n - dyadicMean N k) := by ring
      rw [hid]
      exact sq_add_four_le _ _ _ _
    _ = 4 * ((∑ n ∈ dyadicInterval N, (f n - dyadicMean N f) ^ 2) +
          (∑ n ∈ dyadicInterval N, (g n - dyadicMean N g) ^ 2) +
          (∑ n ∈ dyadicInterval N, (h n - dyadicMean N h) ^ 2) +
          ∑ n ∈ dyadicInterval N, (k n - dyadicMean N k) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

end ErdosAverageCertificates
