import PeriodVariance

/-!
# A quantitative L² tail bound for the self-rough process

The centered rough-offset sum restricted to a late interval has variance at most
the reciprocal of its left endpoint, uniformly in the right endpoint and over
the exact complete primorial period.

This is a *finite unconditional* theorem. It does not assert pointwise divergence
of the anchored greedy sum; it controls fluctuations of the forced rough part.
-/

open Finset
open Erdos460.DensityOne

namespace Erdos460.PeriodVariance

/-- Rough-offset contribution from the interval `L < a ≤ D`. -/
noncomputable def roughTail (L D r : ℕ) : ℝ :=
  ∑ a ∈ Ioc L D, ind a r / a

/-- In a complete tail, each retained row still contains *all* its later partners. -/
theorem row_tail_nonpos {L D a : ℕ} (ha : a ∈ Ioc L D) :
    ∑ b ∈ Ioc L D with a < b, Cv D a b ≤ 0 := by
  have haL : L < a := (mem_Ioc.mp ha).1
  have heq : (Ioc L D).filter (a < ·) = (Icc 1 D).filter (a < ·) := by
    ext b
    simp only [mem_filter, mem_Ioc, mem_Icc]
    omega
  rw [heq]
  exact row_nonpos (by have := (mem_Ioc.mp ha).1; omega) (mem_Ioc.mp ha).2

/-- Off-diagonal covariance is nonpositive for every complete terminal interval. -/
theorem periodVar_tail_le_diagonal (L D : ℕ) :
    periodVar (roughTail L D) (primorial D) ≤
      ∑ a ∈ Ioc L D, ((a : ℝ) ^ 2)⁻¹ := by
  unfold roughTail
  rw [periodVar_sum_eq (primorial_pos D)]
  change (∑ a ∈ Ioc L D, ∑ b ∈ Ioc L D, Cv D a b) ≤
    ∑ a ∈ Ioc L D, ((a : ℝ) ^ 2)⁻¹
  rw [sum_sum_symm (Ioc L D) (Cv D) (Cv_symm D)]
  have hdiag : (∑ a ∈ Ioc L D, Cv D a a) ≤
      ∑ a ∈ Ioc L D, ((a : ℝ) ^ 2)⁻¹ :=
    sum_le_sum (fun a _ ↦ Cv_diag_le D a)
  have hrow : (∑ a ∈ Ioc L D, ∑ b ∈ Ioc L D with a < b, Cv D a b) ≤ 0 :=
    sum_nonpos (fun a ha ↦ row_tail_nonpos ha)
  linarith

/-- Quantitative terminal-interval variance bound, independent of the large endpoint. -/
theorem periodVar_tail_le_inv {L D : ℕ} (hL : 0 < L) (hLD : L ≤ D) :
    periodVar (roughTail L D) (primorial D) ≤ (L : ℝ)⁻¹ := by
  calc
    periodVar (roughTail L D) (primorial D)
        ≤ ∑ a ∈ Ioc L D, ((a : ℝ) ^ 2)⁻¹ := periodVar_tail_le_diagonal L D
    _ ≤ (L : ℝ)⁻¹ - (D : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub (by omega : L ≠ 0) hLD
    _ ≤ (L : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg D))

#print axioms row_tail_nonpos
#print axioms periodVar_tail_le_diagonal
#print axioms periodVar_tail_le_inv

end Erdos460.PeriodVariance
