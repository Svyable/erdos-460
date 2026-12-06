module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section


/-!
# Elementary eventual growth bounds

Small reusable consequences of the fact that logarithms grow more slowly
than every positive real power.
-/

open Filter

namespace ErdosAverageCertificates

/-- A square logarithmic factor is eventually absorbed by the other half of
an ambient square root.  This concrete form is useful for accumulated
square-root sieve remainders. -/
theorem eventually_sqrt_mul_one_add_log_sq_le_nat :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsmallNat : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤
        (1 / 2 : ℝ) * ‖(N : ℝ) ^ (1 / 4 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hsmall
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hsmallNat
  refine ⟨max 4 N₁, fun N hN ↦ ?_⟩
  have hN4 : 4 ≤ N := (le_max_left 4 N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right 4 N₁).trans hN
  have hNR : (0 : ℝ) < N := by positivity
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog : 1 < Real.log (N : ℝ) :=
    hlogFour.trans_le <| Real.log_le_log (by norm_num)
      (by exact_mod_cast hN4)
  have hpow0 : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg hNR.le _
  have hbound := hN₁ N hNN₁
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)),
    Real.norm_of_nonneg hpow0] at hbound
  have hsum : 1 + Real.log (N : ℝ) ≤
      (N : ℝ) ^ (1 / 4 : ℝ) := by
    linarith
  have hsq : (1 + Real.log (N : ℝ)) ^ 2 ≤
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (1 + Real.log (N : ℝ)) ^ 2 ≤
          ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsum 2
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNR.le]
        congr 1
        norm_num
  rw [Real.sqrt_eq_rpow]
  calc
    (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤
        (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hNR.le _)
    _ = (N : ℝ) := by
      rw [← Real.rpow_add hNR, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one]

end ErdosAverageCertificates
