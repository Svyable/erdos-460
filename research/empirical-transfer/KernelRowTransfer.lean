import EmpiricalMomentTransfer
import SignedKernelRat

/-!
# From contiguous divisor-kernel rows to the empirical covariance budget

All quantities are rational and both imported modules use Lean 4.36.0.
The joint-table factorization is an explicit hypothesis. In particular, this
file does not assume or establish the identification with actual CRT densities.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Erdos460.KernelRowTransfer

open Erdos460.EmpiricalMomentTransfer Erdos460.SignedKernelRat

/-- The increasing list a+1, ..., a+H, defined by adjoining its right endpoint. -/
def forwardTail (a : Nat) : Nat → List Nat
  | 0 => []
  | H + 1 => forwardTail a H ++ [a + H + 1]

theorem sumOn_append {ι : Type} (xs ys : List ι) (f : ι → Rat) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp only [List.nil_append, sumOn, Rat.zero_add]
  | cons a xs ih =>
    simp only [List.cons_append, sumOn, ih]
    grind

/-- Exact compatibility of the two finite-sum interfaces. -/
theorem sumOn_forwardTail_eq_positiveSum (a H : Nat) (f : Nat → Rat) :
    sumOn (forwardTail a H) f = positiveSum (fun h => f (a + h)) H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    simp only [forwardTail, sumOn_append, sumOn, ih, Rat.add_zero, positiveSum_succ]

theorem forwardTail_cons (a H : Nat) :
    forwardTail a (H + 1) = (a + 1) :: forwardTail (a + 1) H := by
  induction H generalizing a with
  | zero => rfl
  | succ H ih =>
    calc
      forwardTail a ((H + 1) + 1) =
        forwardTail a (H + 1) ++ [a + (H + 1) + 1] := rfl
      _ = ((a + 1) :: forwardTail (a + 1) H) ++ [a + (H + 1) + 1] := by rw [ih]
      _ = (a + 1) :: (forwardTail (a + 1) H ++ [(a + 1) + H + 1]) := by
        have heq : a + (H + 1) + 1 = (a + 1) + H + 1 := by omega
        rw [heq]
        rfl
      _ = (a + 1) :: forwardTail (a + 1) (H + 1) := rfl

/-- Factorization of the joint table identifies the actual signed tail row
with the kernel-weighted sum. No sign estimate is used in this identity. -/
theorem tailRow_eq_kernel_weightedSum
    (a H : Nat) (w q : Nat → Rat) (Q : Nat → Nat → Rat) (D : List (Nat × Rat))
    (hfactor : ∀ h, 0 < h → h ≤ H →
      Q a (a + h) = q a * q (a + h) * divisorKernel D h) :
    tailRow a (forwardTail a H) w q Q =
      q a * positiveSum
        (fun h => (divisorKernel D h - 1) * (w (a + h) * q (a + h))) H := by
  unfold tailRow
  rw [sumOn_forwardTail_eq_positiveSum]
  calc
    positiveSum (fun h => w (a + h) * (Q a (a + h) - q a * q (a + h))) H =
      positiveSum (fun h =>
        ((divisorKernel D h - 1) * (w (a + h) * q (a + h))) * q a) H := by
          apply positiveSum_congr
          intro h hp hH
          rw [hfactor h hp hH]
          grind
    _ = positiveSum
      (fun h => (divisorKernel D h - 1) * (w (a + h) * q (a + h))) H * q a :=
        positiveSum_mul_const _ _ _
    _ = _ := by grind

/-- A genuine divisor-kernel row theorem supplies one empirical tail certificate.
The row is the complete interval a+1,...,a+H; sparse deletion is not permitted. -/
theorem tailRow_nonpos_of_divisorKernel
    (a H : Nat) (w q : Nat → Rat) (Q : Nat → Nat → Rat) (D : List (Nat × Rat))
    (hqa : 0 ≤ q a) (hD : Admissible D) (hmean : divisorDensity D ≤ 1)
    (hfactor : ∀ h, 0 < h → h ≤ H →
      Q a (a + h) = q a * q (a + h) * divisorKernel D h)
    (hw : ∀ i, 0 < i → i ≤ H → 0 ≤ w (a + i) * q (a + i))
    (ha : ∀ i j, 0 < i → i ≤ j → j ≤ H →
      w (a + j) * q (a + j) ≤ w (a + i) * q (a + i)) :
    tailRow a (forwardTail a H) w q Q ≤ 0 := by
  rw [tailRow_eq_kernel_weightedSum a H w q Q D hfactor]
  have h := weighted_divisor_prefix_nonpos D
    (fun h => w (a + h) * q (a + h)) H hD hmean hw ha
  have hm := Rat.mul_le_mul_of_nonneg_left h hqa
  simpa only [Rat.mul_zero] using hm

/-- The increasing interval's list tails are exactly its remaining prefixes. -/
theorem tailRowsNonpos_forwardTail (A H : Nat) (w q : Nat → Rat)
    (Q : Nat → Nat → Rat)
    (hrow : ∀ a, A < a → a ≤ A + H →
      tailRow a (forwardTail a (A + H - a)) w q Q ≤ 0) :
    TailRowsNonpos w q Q (forwardTail A H) := by
  induction H generalizing A with
  | zero => trivial
  | succ H ih =>
    rw [forwardTail_cons]
    change tailRow (A + 1) (forwardTail (A + 1) H) w q Q ≤ 0 ∧
      TailRowsNonpos w q Q (forwardTail (A + 1) H)
    constructor
    · have hh := hrow (A + 1) (by omega) (by omega)
      have hd : A + (H + 1) - (A + 1) = H := by omega
      simpa only [hd] using hh
    · apply ih (A + 1)
      intro a ha hb
      have heq : (A + 1) + H = A + (H + 1) := by omega
      have hh := hrow a (by omega) (by omega)
      simpa only [heq] using hh

/-- All divisor-kernel row hypotheses now assemble the recursive certificate
consumed by empirical_centered_second_moment_le_of_tail_rows. -/
theorem tailRowsNonpos_of_divisorKernels
    (A H : Nat) (w q : Nat → Rat) (Q : Nat → Nat → Rat)
    (D : Nat → List (Nat × Rat))
    (hq : ∀ a, A < a → a ≤ A + H → 0 ≤ q a)
    (hD : ∀ a, A < a → a ≤ A + H → Admissible (D a))
    (hmean : ∀ a, A < a → a ≤ A + H → divisorDensity (D a) ≤ 1)
    (hfactor : ∀ a, A < a → a ≤ A + H → ∀ h, 0 < h → h ≤ A + H - a →
      Q a (a + h) = q a * q (a + h) * divisorKernel (D a) h)
    (hw : ∀ a, A < a → a ≤ A + H → ∀ i, 0 < i → i ≤ A + H - a →
      0 ≤ w (a + i) * q (a + i))
    (ha : ∀ a, A < a → a ≤ A + H → ∀ i j,
      0 < i → i ≤ j → j ≤ A + H - a →
      w (a + j) * q (a + j) ≤ w (a + i) * q (a + i)) :
    TailRowsNonpos w q Q (forwardTail A H) := by
  apply tailRowsNonpos_forwardTail
  intro a ha0 haH
  exact tailRow_nonpos_of_divisorKernel a (A + H - a) w q Q (D a)
    (hq a ha0 haH) (hD a ha0 haH) (hmean a ha0 haH)
    (hfactor a ha0 haH) (hw a ha0 haH) (ha a ha0 haH)

#print axioms sumOn_forwardTail_eq_positiveSum
#print axioms forwardTail_cons
#print axioms tailRow_eq_kernel_weightedSum
#print axioms tailRow_nonpos_of_divisorKernel
#print axioms tailRowsNonpos_forwardTail
#print axioms tailRowsNonpos_of_divisorKernels

end Erdos460.KernelRowTransfer
