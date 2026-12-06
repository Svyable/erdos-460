module
public import ErdosAverageCertificates.Analytic.BuchstabFunction
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic

@[expose] public section


/-!
# Finite Buchstab summation

This module begins the discrete layer of the paper's
`lem:buchstab-summation`.  Its basic estimate is deliberately stated for an
arbitrary finite window: once every Buchstab argument in the window exceeds
`3`, the explicit convergence estimate from `BuchstabFunction` can be summed
without any asymptotic or uniformity convention.
-/

open scoped BigOperators
open MeasureTheory

namespace ErdosAverageCertificates

noncomputable section

/-- The coefficient `(N-d)/(d log d)` in the first Buchstab sum.  Natural
subtraction records the literal finite endpoint used by the rough count. -/
noncomputable def buchstabDistanceWeight (N d : ℕ) : ℝ :=
  (N - d : ℕ) / ((d : ℝ) * Real.log d)

/-- The logarithmic Buchstab argument attached to a distance `d`. -/
noncomputable def buchstabDistanceArgument (N d : ℕ) : ℝ :=
  Real.log (N - d : ℕ) / Real.log d

/-- A single summand in the first display of `lem:buchstab-summation`. -/
noncomputable def buchstabDistanceTerm (N d : ℕ) : ℝ :=
  buchstabDistanceWeight N d *
    buchstabFunction (buchstabDistanceArgument N d)

/-- The limiting-density model for `buchstabDistanceTerm`. -/
noncomputable def buchstabDistanceModelTerm (N d : ℕ) : ℝ :=
  buchstabDistanceWeight N d *
    Real.exp (-Real.eulerMascheroniConstant)

/-- Exact real-power cutoff `3 ≤ d ≤ N^δ`, with no floor convention hidden
in the notation. -/
noncomputable def buchstabSmallDistanceWindow (δ : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 N).filter (fun d ↦ (d : ℝ) ≤ (N : ℝ) ^ δ)

/-- The first finite Buchstab sum in the paper, with its literal endpoints. -/
noncomputable def buchstabSmallDistanceSum (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabSmallDistanceWindow δ N, buchstabDistanceTerm N d

/-- The corresponding finite limiting-density model. -/
noncomputable def buchstabSmallDistanceModel (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabSmallDistanceWindow δ N,
    buchstabDistanceModelTerm N d

lemma buchstabDistanceWeight_nonneg {N d : ℕ} (hd : 2 ≤ d) :
    0 ≤ buchstabDistanceWeight N d := by
  unfold buchstabDistanceWeight
  positivity

/-- A purely integral condition which guarantees that the quantitative
Buchstab limit applies to the distance summand. -/
lemma buchstabDistanceArgument_gt_three_of_cube_lt {N d : ℕ}
    (hd : 2 ≤ d) (hcube : d ^ 3 < N - d) :
    3 < buchstabDistanceArgument N d := by
  have hdR : (0 : ℝ) < d := by positivity
  have hlogd : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hcubeR : (d : ℝ) ^ 3 < (N - d : ℕ) := by exact_mod_cast hcube
  have hlog : Real.log ((d : ℝ) ^ 3) < Real.log (N - d : ℕ) :=
    Real.log_lt_log (pow_pos hdR 3) hcubeR
  rw [Real.log_pow] at hlog
  unfold buchstabDistanceArgument
  rw [lt_div_iff₀ hlogd]
  norm_num at hlog ⊢
  exact hlog

/-- The real-power cutoff is strictly below the fourth root when
`δ < 1/4`. -/
lemma fourth_power_lt_of_mem_buchstabSmallDistanceWindow
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hd : d ∈ buchstabSmallDistanceWindow δ N) :
    d ^ 4 < N := by
  have hdPow : (d : ℝ) ≤ (N : ℝ) ^ δ := (Finset.mem_filter.mp hd).2
  have hNbase : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hquarter : (N : ℝ) ^ δ < (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hNbase hδ
  have hdRoot : (d : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) :=
    hdPow.trans_lt hquarter
  have hpowR : (d : ℝ) ^ 4 < ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ hdRoot (by positivity) (by norm_num)
  have hrootPow : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (N : ℝ))
        (n := 4) (by positivity) (by norm_num)
  rw [hrootPow] at hpowR
  exact_mod_cast hpowR

/-- Membership in the paper's cutoff with `δ < 1/4` forces the elementary
cube separation needed by the Buchstab convergence rate. -/
lemma cube_lt_sub_of_mem_buchstabSmallDistanceWindow
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hd : d ∈ buchstabSmallDistanceWindow δ N) :
    d ^ 3 < N - d := by
  have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hpowNat : d ^ 4 < N :=
    fourth_power_lt_of_mem_buchstabSmallDistanceWindow hδ hN hd
  have hcubeAdd : d ^ 3 + d ≤ d ^ 4 := by
    calc
      d ^ 3 + d ≤ d ^ 3 + d ^ 3 :=
        Nat.add_le_add_left (Nat.le_pow (by norm_num : 0 < 3)) _
      _ = 2 * d ^ 3 := by ring
      _ ≤ d * d ^ 3 := Nat.mul_le_mul_right (d ^ 3) (by omega)
      _ = d ^ 4 := by ring
  omega

/-- A uniform logarithmic gap on the paper's small-distance range.  The
constant `1/2` is intentionally coarse and independent of `δ`. -/
lemma half_log_le_buchstabDistance_log_gap
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 16 ≤ N) (hd : d ∈ buchstabSmallDistanceWindow δ N) :
    Real.log (N : ℝ) / 2 ≤
      Real.log (N - d : ℕ) - Real.log (d : ℝ) := by
  have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hpowNat : d ^ 4 < N :=
    fourth_power_lt_of_mem_buchstabSmallDistanceWindow hδ (by omega) hd
  have hdleCube : d ≤ d ^ 3 := Nat.le_pow (by norm_num)
  have htwoDle : 2 * d ≤ d ^ 4 := by
    calc
      2 * d ≤ d ^ 3 + d := by omega
      _ ≤ d ^ 4 := by
        calc
          d ^ 3 + d ≤ d ^ 3 + d ^ 3 := Nat.add_le_add_left hdleCube _
          _ = 2 * d ^ 3 := by ring
          _ ≤ d * d ^ 3 := Nat.mul_le_mul_right (d ^ 3) (by omega)
          _ = d ^ 4 := by ring
  have hNsub : N ≤ 2 * (N - d) := by omega
  have hNsubR : (N : ℝ) / 2 ≤ (N - d : ℕ) := by
    have : (N : ℝ) ≤ 2 * (N - d : ℕ) := by exact_mod_cast hNsub
    linarith
  have hlogSub : Real.log (N : ℝ) - Real.log 2 ≤
      Real.log (N - d : ℕ) := by
    have := Real.log_le_log (by positivity : 0 < (N : ℝ) / 2) hNsubR
    rwa [Real.log_div (by positivity) (by norm_num)] at this
  have hpowR : (d : ℝ) ^ 4 < (N : ℝ) := by exact_mod_cast hpowNat
  have hlogD : 4 * Real.log (d : ℝ) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (pow_pos (by positivity : (0 : ℝ) < d) 4) hpowR
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogTwo : 4 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16R
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
      Nat.cast_ofNat] at this
    exact this
  linarith

/-- On the exact small-distance window the Buchstab argument is uniformly
larger than `3`; no eventual qualifier is needed beyond `N ≥ 2`. -/
lemma buchstabDistanceArgument_gt_three_of_mem_smallWindow
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hd : d ∈ buchstabSmallDistanceWindow δ N) :
    3 < buchstabDistanceArgument N d := by
  have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  exact buchstabDistanceArgument_gt_three_of_cube_lt
    (by omega : 2 ≤ d)
    (cube_lt_sub_of_mem_buchstabSmallDistanceWindow hδ hN hd)

/-- Pointwise conversion of the quantitative Buchstab limit into a weighted
summand bound. -/
theorem abs_buchstabDistanceTerm_sub_model_le {N d : ℕ} (hd : 2 ≤ d)
    (harg : 3 < buchstabDistanceArgument N d) :
    |buchstabDistanceTerm N d - buchstabDistanceModelTerm N d| ≤
      buchstabDistanceWeight N d *
        (2 / (buchstabDistanceArgument N d - 1)) := by
  have hw : 0 ≤ buchstabDistanceWeight N d :=
    buchstabDistanceWeight_nonneg hd
  rw [buchstabDistanceTerm, buchstabDistanceModelTerm]
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left
    (abs_buchstabFunction_sub_exp_neg_eulerMascheroni_le harg) hw

/-- Cancellation of the inner `log d` in the quantitative Buchstab error. -/
lemma buchstabDistance_weighted_rate_eq {N d : ℕ} (hd : 2 ≤ d)
    (hgap : Real.log (d : ℝ) < Real.log (N - d : ℕ)) :
    buchstabDistanceWeight N d *
        (2 / (buchstabDistanceArgument N d - 1)) =
      2 * (N - d : ℕ) /
        ((d : ℝ) *
          (Real.log (N - d : ℕ) - Real.log (d : ℝ))) := by
  have hlogd : Real.log (d : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
  have hgapNe : Real.log (N - d : ℕ) - Real.log (d : ℝ) ≠ 0 :=
    (sub_pos.mpr hgap).ne'
  unfold buchstabDistanceWeight buchstabDistanceArgument
  field_simp [hlogd, hgapNe]

/-- Uniform pointwise `N/(d log N)` majorant for the Buchstab replacement
error on the exact small-distance window. -/
theorem buchstabDistance_weighted_rate_le
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 16 ≤ N) (hd : d ∈ buchstabSmallDistanceWindow δ N) :
    buchstabDistanceWeight N d *
        (2 / (buchstabDistanceArgument N d - 1)) ≤
      4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
  have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hgap := half_log_le_buchstabDistance_log_gap hδ hN hd
  have hgapPos : 0 < Real.log (N - d : ℕ) - Real.log (d : ℝ) := by
    linarith
  have hgapLog : Real.log (d : ℝ) < Real.log (N - d : ℕ) :=
    sub_pos.mp hgapPos
  rw [buchstabDistance_weighted_rate_eq (by omega) hgapLog]
  calc
    2 * (N - d : ℕ) /
          ((d : ℝ) *
            (Real.log (N - d : ℕ) - Real.log (d : ℝ))) ≤
        2 * (N : ℝ) /
          ((d : ℝ) * (Real.log (N : ℝ) / 2)) := by
      gcongr
      · exact_mod_cast Nat.sub_le N d
    _ = 4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
      field_simp
      ring

/-- Fully finite form of the Buchstab-to-density replacement on an arbitrary
distance window.  All endpoint and uniformity conditions are explicit. -/
theorem abs_sum_buchstabDistanceTerm_sub_model_le
    (S : Finset ℕ) (N : ℕ)
    (hd : ∀ d ∈ S, 2 ≤ d)
    (harg : ∀ d ∈ S, 3 < buchstabDistanceArgument N d) :
    |(∑ d ∈ S, buchstabDistanceTerm N d) -
        ∑ d ∈ S, buchstabDistanceModelTerm N d| ≤
      ∑ d ∈ S, buchstabDistanceWeight N d *
        (2 / (buchstabDistanceArgument N d - 1)) := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ S, (buchstabDistanceTerm N d -
        buchstabDistanceModelTerm N d)| ≤
        ∑ d ∈ S, |buchstabDistanceTerm N d -
          buchstabDistanceModelTerm N d| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, buchstabDistanceWeight N d *
        (2 / (buchstabDistanceArgument N d - 1)) := by
      exact Finset.sum_le_sum fun d hdS ↦
        abs_buchstabDistanceTerm_sub_model_le (hd d hdS) (harg d hdS)

/-- Specialization of the finite replacement bound to the paper's exact
real-power distance window. -/
theorem abs_buchstabSmallDistanceSum_sub_model_le
    {δ : ℝ} {N : ℕ}
    (harg : ∀ d ∈ buchstabSmallDistanceWindow δ N,
      3 < buchstabDistanceArgument N d) :
    |buchstabSmallDistanceSum δ N - buchstabSmallDistanceModel δ N| ≤
      ∑ d ∈ buchstabSmallDistanceWindow δ N,
        buchstabDistanceWeight N d *
          (2 / (buchstabDistanceArgument N d - 1)) := by
  apply abs_sum_buchstabDistanceTerm_sub_model_le
  · intro d hd
    have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
    exact (Finset.mem_Icc.mp hdIcc).1.trans' (by norm_num)
  · exact harg

/-- Unconditional Buchstab-to-density replacement on the first distance
window of the paper for every fixed `δ < 1/4`. -/
theorem abs_buchstabSmallDistanceSum_sub_model_le_of_delta
    {δ : ℝ} {N : ℕ} (hδ : δ < 1 / 4) (hN : 2 ≤ N) :
    |buchstabSmallDistanceSum δ N - buchstabSmallDistanceModel δ N| ≤
      ∑ d ∈ buchstabSmallDistanceWindow δ N,
        buchstabDistanceWeight N d *
          (2 / (buchstabDistanceArgument N d - 1)) := by
  exact abs_buchstabSmallDistanceSum_sub_model_le
    (fun d hd ↦
      buchstabDistanceArgument_gt_three_of_mem_smallWindow hδ hN hd)

/-- The reciprocal mass of the exact real-power window is bounded by the
ordinary harmonic sum; the filter introduces no floor convention. -/
lemma sum_inv_buchstabSmallDistanceWindow_le
    (δ : ℝ) (N : ℕ) :
    (∑ d ∈ buchstabSmallDistanceWindow δ N, ((d : ℝ)⁻¹)) ≤
      1 + Real.log N := by
  calc
    (∑ d ∈ buchstabSmallDistanceWindow δ N, ((d : ℝ)⁻¹)) ≤
        ∑ d ∈ Finset.Icc 1 N, ((d : ℝ)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
        have hdBounds := Finset.mem_Icc.mp hdIcc
        exact Finset.mem_Icc.mpr ⟨by omega, hdBounds.2⟩
      · intro d _hd _hnot
        positivity
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

/-- The logarithm is already at least one at the explicit threshold used in
the finite Buchstab summation bounds. -/
lemma one_le_log_nat_of_sixteen_le {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ Real.log (N : ℝ) := by
  have hbase : (1 : ℝ) ≤ Real.log 16 := by
    calc
      (1 : ℝ) ≤ 2 * 15 / (15 + 2) := by norm_num
      _ ≤ Real.log (1 + 15) :=
        Real.le_log_one_add_of_nonneg (by norm_num)
      _ = Real.log 16 := by norm_num
  have h16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact hbase.trans (Real.log_le_log (by norm_num) h16R)

/-! ## The logarithmic-density model -/

/-- The reciprocal logarithmic density `1 / (x * log x)` used in the finite
Buchstab summation models. -/
noncomputable def buchstabInvMulLog (x : ℝ) : ℝ :=
  1 / (x * Real.log x)

/-- The logarithmic-density sum over the paper's first cutoff window. -/
noncomputable def buchstabLogDensitySum (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabSmallDistanceWindow δ N, buchstabInvMulLog d

private lemma buchstabInvMulLog_antitone :
    AntitoneOn buchstabInvMulLog (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  apply one_div_le_one_div_of_le (mul_pos ha0 hla)
  exact mul_le_mul hab hlab hla.le hb0.le

private lemma integral_buchstabInvMulLog {x : ℝ} (hx : 3 ≤ x) :
    ∫ t in 3..x, buchstabInvMulLog t =
      Real.log (Real.log x) - Real.log (Real.log 3) := by
  simpa only [buchstabInvMulLog, one_div, div_eq_mul_inv, mul_inv_rev,
    mul_comm, one_mul] using
    integral_inv_div_log (a := (3 : ℝ)) (b := x)
      (by norm_num) (by linarith)

/-- Uniform sum-integral comparison for `1/(d log d)`, beginning at the
literal lower endpoint `3` of the first Buchstab sum. -/
lemma invMulLog_sum_Icc_three_sub_loglog_abs_le {D : ℕ} (hD : 3 ≤ D) :
    |(∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d) -
        (Real.log (Real.log D) - Real.log (Real.log 3))| ≤
      buchstabInvMulLog 3 := by
  let S : ℝ := ∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d
  let L : ℝ := Real.log (Real.log D) - Real.log (Real.log 3)
  have hanti : AntitoneOn buchstabInvMulLog
      (Set.Icc (3 : ℝ) (D : ℝ)) :=
    buchstabInvMulLog_antitone.mono (by
      intro x hx
      exact Set.mem_Ici.mpr (by linarith [hx.1]))
  have hnonneg (d : ℕ) (hd : d ∈ Finset.Icc 3 D) :
      0 ≤ buchstabInvMulLog d := by
    have hd3 := (Finset.mem_Icc.mp hd).1
    unfold buchstabInvMulLog
    positivity
  have hlower : L ≤ S := by
    have hint := hanti.integral_le_sum_Ico hD
    norm_num only [Nat.cast_ofNat] at hint
    rw [integral_buchstabInvMulLog (x := (D : ℝ))
      (by exact_mod_cast hD)] at hint
    change L ≤ S
    exact hint.trans <| Finset.sum_le_sum_of_subset_of_nonneg
      Finset.Ico_subset_Icc_self (fun d hd _ ↦ hnonneg d hd)
  have hdecomp : Finset.Icc 3 D =
      insert 3 ((Finset.Ico 3 D).image (fun d ↦ d + 1)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · intro hd
      by_cases hd3 : d = 3
      · exact Or.inl hd3
      · exact Or.inr ⟨d - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨le_rfl, hD⟩
      · omega
  have hupper : S ≤ buchstabInvMulLog 3 + L := by
    have hsum := hanti.sum_le_integral_Ico hD
    norm_num only [Nat.cast_ofNat] at hsum
    rw [integral_buchstabInvMulLog (x := (D : ℝ))
      (by exact_mod_cast hD)] at hsum
    dsimp [S, L]
    rw [hdecomp, Finset.sum_insert]
    · rw [Finset.sum_image]
      · norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hsum ⊢
        linarith
      · intro a _ b _ hab
        exact Nat.add_right_cancel hab
    · simp
  rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

/-- The filtered real-power cutoff is exactly an integer interval ending at
the natural floor. -/
lemma buchstabSmallDistanceWindow_eq_Icc_floor
    {δ : ℝ} {N : ℕ} (hδ : δ < 1 / 4)
    (hN : 1 ≤ N) :
    buchstabSmallDistanceWindow δ N =
      Finset.Icc 3 ⌊(N : ℝ) ^ δ⌋₊ := by
  have hbase : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpowNonneg : 0 ≤ (N : ℝ) ^ δ :=
    Real.rpow_nonneg (by positivity) _
  have hpowLeN : (N : ℝ) ^ δ ≤ (N : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hbase (show δ ≤ 1 by linarith)
    simpa using this
  have hfloorLeN : ⌊(N : ℝ) ^ δ⌋₊ ≤ N := by
    exact_mod_cast (Nat.floor_le hpowNonneg).trans hpowLeN
  ext d
  simp only [buchstabSmallDistanceWindow, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd3, _hdN⟩, hdPow⟩
    exact ⟨hd3, Nat.le_floor hdPow⟩
  · rintro ⟨hd3, hdFloor⟩
    have hdPow : (d : ℝ) ≤ (N : ℝ) ^ δ :=
      (Nat.le_floor_iff hpowNonneg).mp hdFloor
    exact ⟨⟨hd3, hdFloor.trans hfloorLeN⟩, hdPow⟩

/-- Passing from a real cutoff `y ≥ 3` to its natural floor changes
`log log` by at most one. -/
lemma abs_log_log_floor_sub_log_log_le_one {y : ℝ} (hy : 3 ≤ y) :
    |Real.log (Real.log (⌊y⌋₊ : ℝ)) - Real.log (Real.log y)| ≤ 1 := by
  let D := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hD3 : 3 ≤ D := by
    exact Nat.le_floor (by exact_mod_cast hy)
  have hDpos : (0 : ℝ) < D := by positivity
  have hyPos : 0 < y := by linarith
  have hfloorLe : (D : ℝ) ≤ y := Nat.floor_le hy0
  have hyFloor : y < (D : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one y
  have hDplus : (D : ℝ) + 1 ≤ 2 * D := by
    exact_mod_cast (show D + 1 ≤ 2 * D by omega)
  have hyTwoD : y < 2 * (D : ℝ) := hyFloor.trans_le hDplus
  have hlogDpos : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlogYpos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogDleY : Real.log (D : ℝ) ≤ Real.log y :=
    Real.log_le_log hDpos hfloorLe
  have hloglogDleY :
      Real.log (Real.log (D : ℝ)) ≤ Real.log (Real.log y) :=
    Real.log_le_log hlogDpos hlogDleY
  have hlogTwoLeD : Real.log 2 ≤ Real.log (D : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 2 ≤ D by omega)
  have hlogYle : Real.log y ≤ 2 * Real.log (D : ℝ) := by
    have h := Real.log_le_log hyPos hyTwoD.le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : (D : ℝ) ≠ 0)] at h
    linarith
  have hloglogYle :
      Real.log (Real.log y) ≤
        Real.log 2 + Real.log (Real.log (D : ℝ)) := by
    have h := Real.log_le_log hlogYpos hlogYle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogDpos.ne'] at h
    exact h
  have hlogTwoLeOne : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  rw [abs_of_nonpos (sub_nonpos.mpr hloglogDleY)]
  linarith

/-- Explicit fixed-cutoff comparison of the logarithmic-density sum with
`log log N`.  The dependence on `δ` is displayed exactly through `log δ`. -/
theorem abs_buchstabLogDensitySum_sub_main_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabLogDensitySum δ N -
        (Real.log (Real.log N) + Real.log δ -
          Real.log (Real.log 3))| ≤
      buchstabInvMulLog 3 + 1 := by
  let y : ℝ := (N : ℝ) ^ δ
  let D : ℕ := ⌊y⌋₊
  have hy : 3 ≤ y := hpow
  have hy0 : 0 ≤ y := by linarith
  have hD : 3 ≤ D := Nat.le_floor (by exact_mod_cast hy)
  have hsum := invMulLog_sum_Icc_three_sub_loglog_abs_le hD
  have hfloor := abs_log_log_floor_sub_log_log_le_one hy
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogPow : Real.log y = δ * Real.log (N : ℝ) := by
    dsimp [y]
    exact Real.log_rpow (by positivity) δ
  have hloglogPow :
      Real.log (Real.log y) =
        Real.log δ + Real.log (Real.log (N : ℝ)) := by
    rw [hlogPow, Real.log_mul hδ0.ne' hlogN.ne']
  rw [buchstabLogDensitySum,
    buchstabSmallDistanceWindow_eq_Icc_floor hδ (by omega)]
  change |(∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d) -
    (Real.log (Real.log N) + Real.log δ - Real.log (Real.log 3))| ≤ _
  calc
    |(∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d) -
        (Real.log (Real.log N) + Real.log δ - Real.log (Real.log 3))| =
      |((∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d) -
          (Real.log (Real.log D) - Real.log (Real.log 3))) +
        (Real.log (Real.log D) - Real.log (Real.log y))| := by
      rw [hloglogPow]
      ring_nf
    _ ≤ |(∑ d ∈ Finset.Icc 3 D, buchstabInvMulLog d) -
          (Real.log (Real.log D) - Real.log (Real.log 3))| +
        |Real.log (Real.log D) - Real.log (Real.log y)| :=
      abs_add_le _ _
    _ ≤ buchstabInvMulLog 3 + 1 := add_le_add hsum hfloor

/-- The same comparison centered at the paper's `log log N` main term. -/
theorem abs_buchstabLogDensitySum_sub_loglog_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabLogDensitySum δ N - Real.log (Real.log N)| ≤
      buchstabInvMulLog 3 + 1 +
        |Real.log δ - Real.log (Real.log 3)| := by
  have h := abs_buchstabLogDensitySum_sub_main_le hδ0 hδ hN hpow
  calc
    |buchstabLogDensitySum δ N - Real.log (Real.log N)| =
        |(buchstabLogDensitySum δ N -
            (Real.log (Real.log N) + Real.log δ -
              Real.log (Real.log 3))) +
          (Real.log δ - Real.log (Real.log 3))| := by ring_nf
    _ ≤ |buchstabLogDensitySum δ N -
            (Real.log (Real.log N) + Real.log δ -
              Real.log (Real.log 3))| +
          |Real.log δ - Real.log (Real.log 3)| := abs_add_le _ _
    _ ≤ buchstabInvMulLog 3 + 1 +
          |Real.log δ - Real.log (Real.log 3)| := by gcongr

/-- The lower-order piece produced by expanding `(N-d)/(d log d)`. -/
noncomputable def buchstabLogRemainder (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabSmallDistanceWindow δ N, 1 / Real.log d

lemma buchstabLogRemainder_nonneg (δ : ℝ) (N : ℕ) :
    0 ≤ buchstabLogRemainder δ N := by
  unfold buchstabLogRemainder
  positivity

/-- A coarse but uniform linear bound for the lower-order expansion term. -/
theorem buchstabLogRemainder_le (δ : ℝ) {N : ℕ} :
    buchstabLogRemainder δ N ≤ (N : ℝ) / Real.log 3 := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hsubset : buchstabSmallDistanceWindow δ N ⊆ Finset.Icc 1 N := by
    intro d hd
    have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
    have hdBounds := Finset.mem_Icc.mp hdIcc
    exact Finset.mem_Icc.mpr ⟨by omega, hdBounds.2⟩
  have hcard : (buchstabSmallDistanceWindow δ N).card ≤ N := by
    calc
      (buchstabSmallDistanceWindow δ N).card ≤ (Finset.Icc 1 N).card :=
        Finset.card_le_card hsubset
      _ ≤ N := by simp
  calc
    buchstabLogRemainder δ N ≤
        ∑ _d ∈ buchstabSmallDistanceWindow δ N,
          1 / Real.log 3 := by
      unfold buchstabLogRemainder
      apply Finset.sum_le_sum
      intro d hd
      have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
      have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hlogLe : Real.log (3 : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd3)
      exact one_div_le_one_div_of_le hlog3 hlogLe
    _ = ((buchstabSmallDistanceWindow δ N).card : ℝ) /
        Real.log 3 := by simp [div_eq_mul_inv]
    _ ≤ (N : ℝ) / Real.log 3 := by
      apply div_le_div_of_nonneg_right _ hlog3.le
      exact_mod_cast hcard

private lemma buchstabDistanceModelTerm_eq_expansion
    {N d : ℕ} (hd3 : 3 ≤ d) (hdN : d ≤ N) :
    buchstabDistanceModelTerm N d =
      Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) * buchstabInvMulLog d - 1 / Real.log d) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hlogd : Real.log (d : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
  unfold buchstabDistanceModelTerm buchstabDistanceWeight
  unfold buchstabInvMulLog
  rw [Nat.cast_sub hdN]
  field_simp [hd0, hlogd]

/-- Exact expansion of the limiting-density model into its main logarithmic
sum and a lower-order remainder. -/
theorem buchstabSmallDistanceModel_eq_expansion (δ : ℝ) (N : ℕ) :
    buchstabSmallDistanceModel δ N =
      Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) * buchstabLogDensitySum δ N -
          buchstabLogRemainder δ N) := by
  unfold buchstabSmallDistanceModel buchstabLogDensitySum
  unfold buchstabLogRemainder
  calc
    (∑ d ∈ buchstabSmallDistanceWindow δ N,
        buchstabDistanceModelTerm N d) =
      ∑ d ∈ buchstabSmallDistanceWindow δ N,
        Real.exp (-Real.eulerMascheroniConstant) *
          ((N : ℝ) * buchstabInvMulLog d - 1 / Real.log d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
      have hdBounds := Finset.mem_Icc.mp hdIcc
      exact buchstabDistanceModelTerm_eq_expansion hdBounds.1 hdBounds.2
    _ = Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) *
            (∑ d ∈ buchstabSmallDistanceWindow δ N,
              buchstabInvMulLog d) -
          ∑ d ∈ buchstabSmallDistanceWindow δ N,
            1 / Real.log d) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Concrete linear-error bound for the limiting-density model. -/
theorem abs_buchstabSmallDistanceModel_sub_main_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabSmallDistanceModel δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      Real.exp (-Real.eulerMascheroniConstant) *
        (buchstabInvMulLog 3 + 1 +
          |Real.log δ - Real.log (Real.log 3)| +
          1 / Real.log 3) * (N : ℝ) := by
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  let B : ℝ := buchstabInvMulLog 3 + 1 +
    |Real.log δ - Real.log (Real.log 3)|
  have hc : 0 < c := Real.exp_pos _
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hS : |buchstabLogDensitySum δ N - Real.log (Real.log N)| ≤ B :=
    abs_buchstabLogDensitySum_sub_loglog_le hδ0 hδ hN hpow
  have hR0 : 0 ≤ buchstabLogRemainder δ N :=
    buchstabLogRemainder_nonneg δ N
  have hR : buchstabLogRemainder δ N ≤ (N : ℝ) / Real.log 3 :=
    buchstabLogRemainder_le δ
  rw [buchstabSmallDistanceModel_eq_expansion]
  change |c * ((N : ℝ) * buchstabLogDensitySum δ N -
      buchstabLogRemainder δ N) -
    c * (N : ℝ) * Real.log (Real.log N)| ≤ _
  rw [show c * ((N : ℝ) * buchstabLogDensitySum δ N -
        buchstabLogRemainder δ N) -
      c * (N : ℝ) * Real.log (Real.log N) =
      c * ((N : ℝ) *
          (buchstabLogDensitySum δ N - Real.log (Real.log N)) -
        buchstabLogRemainder δ N) by ring,
    abs_mul, abs_of_pos hc]
  calc
    c * |(N : ℝ) *
          (buchstabLogDensitySum δ N - Real.log (Real.log N)) -
        buchstabLogRemainder δ N| ≤
      c * (|(N : ℝ) *
          (buchstabLogDensitySum δ N - Real.log (Real.log N))| +
        |buchstabLogRemainder δ N|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hc.le
    _ = c * ((N : ℝ) *
          |buchstabLogDensitySum δ N - Real.log (Real.log N)| +
        buchstabLogRemainder δ N) := by
      rw [abs_mul, abs_of_nonneg hN0, abs_of_nonneg hR0]
    _ ≤ c * ((N : ℝ) * B + (N : ℝ) / Real.log 3) := by
      gcongr
    _ = Real.exp (-Real.eulerMascheroniConstant) *
        (buchstabInvMulLog 3 + 1 +
          |Real.log δ - Real.log (Real.log 3)| +
          1 / Real.log 3) * (N : ℝ) := by
      dsimp [c, B]
      ring

/-- Concrete `O(N)` replacement estimate for the first sum in
`lem:buchstab-summation`.  The constant `8` is uniform in every
`δ < 1/4`. -/
theorem abs_buchstabSmallDistanceSum_sub_model_le_eight_mul
    {δ : ℝ} {N : ℕ} (hδ : δ < 1 / 4) (hN : 16 ≤ N) :
    |buchstabSmallDistanceSum δ N - buchstabSmallDistanceModel δ N| ≤
      8 * (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsumInv := sum_inv_buchstabSmallDistanceWindow_le δ N
  calc
    |buchstabSmallDistanceSum δ N - buchstabSmallDistanceModel δ N| ≤
        ∑ d ∈ buchstabSmallDistanceWindow δ N,
          buchstabDistanceWeight N d *
            (2 / (buchstabDistanceArgument N d - 1)) :=
      abs_buchstabSmallDistanceSum_sub_model_le_of_delta hδ (by omega)
    _ ≤ ∑ d ∈ buchstabSmallDistanceWindow δ N,
        4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
      exact Finset.sum_le_sum fun d hd ↦
        buchstabDistance_weighted_rate_le hδ hN hd
    _ = (4 * (N : ℝ) / Real.log N) *
        ∑ d ∈ buchstabSmallDistanceWindow δ N, ((d : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdIcc : d ∈ Finset.Icc 3 N := (Finset.mem_filter.mp hd).1
      have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hd0 : (d : ℝ) ≠ 0 := by
        exact_mod_cast (show d ≠ 0 by omega)
      field_simp [hd0, hlogN.ne']
    _ ≤ (4 * (N : ℝ) / Real.log N) *
        (1 + Real.log N) := by
      exact mul_le_mul_of_nonneg_left hsumInv (by positivity)
    _ ≤ 8 * (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogN]
      have hlogOne := one_le_log_nat_of_sixteen_le hN
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith

/-- Explicit fixed-`δ` linear-error constant for the first Buchstab sum. -/
noncomputable def buchstabFirstErrorConstant (δ : ℝ) : ℝ :=
  8 + Real.exp (-Real.eulerMascheroniConstant) *
    (buchstabInvMulLog 3 + 1 +
      |Real.log δ - Real.log (Real.log 3)| + 1 / Real.log 3)

theorem buchstabFirstErrorConstant_nonneg (δ : ℝ) :
    0 ≤ buchstabFirstErrorConstant δ := by
  unfold buchstabFirstErrorConstant buchstabInvMulLog
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  positivity

/-- Finite, constant-explicit version of the first display in
`lem:buchstab-summation`. -/
theorem abs_buchstabSmallDistanceSum_sub_main_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 16 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabSmallDistanceSum δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      buchstabFirstErrorConstant δ * (N : ℝ) := by
  calc
    |buchstabSmallDistanceSum δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      |buchstabSmallDistanceSum δ N - buchstabSmallDistanceModel δ N| +
      |buchstabSmallDistanceModel δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| :=
      abs_sub_le _ _ _
    _ ≤ 8 * (N : ℝ) +
        Real.exp (-Real.eulerMascheroniConstant) *
          (buchstabInvMulLog 3 + 1 +
            |Real.log δ - Real.log (Real.log 3)| +
            1 / Real.log 3) * (N : ℝ) :=
      add_le_add
        (abs_buchstabSmallDistanceSum_sub_model_le_eight_mul hδ hN)
        (abs_buchstabSmallDistanceModel_sub_main_le hδ0 hδ
          (by omega) hpow)
    _ = buchstabFirstErrorConstant δ * (N : ℝ) := by
      unfold buchstabFirstErrorConstant
      ring

/-- Paper-facing `O_δ(N)` semantics for the first Buchstab summation
estimate, with a displayed witness constant and an existential threshold. -/
theorem buchstabSmallDistanceSum_eventually_linearError
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |buchstabSmallDistanceSum δ N -
          Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
            Real.log (Real.log N)| ≤
        buchstabFirstErrorConstant δ * (N : ℝ) := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ (N : ℝ) ^ δ :=
    htend.eventually (Filter.eventually_ge_atTop 3)
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ N :=
    Filter.eventually_ge_atTop 16
  have hresult : ∀ᶠ N : ℕ in Filter.atTop,
      |buchstabSmallDistanceSum δ N -
          Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
            Real.log (Real.log N)| ≤
        buchstabFirstErrorConstant δ * (N : ℝ) := by
    filter_upwards [hpow, hlarge] with N hpowN hN
    exact abs_buchstabSmallDistanceSum_sub_main_le hδ0 hδ hN hpowN
  exact Filter.eventually_atTop.mp hresult

/-! ## The perturbed cutoff `z_d = d/(2 log d)` -/

/-- The paper's perturbed roughness cutoff `z_d=d/(2 log d)`. -/
noncomputable def buchstabZ (d : ℕ) : ℝ :=
  (d : ℝ) / (2 * Real.log d)

/-- The coefficient `(N-d)/(d log z_d)` in the second Buchstab sum. -/
noncomputable def buchstabZDistanceWeight (N d : ℕ) : ℝ :=
  (N - d : ℕ) / ((d : ℝ) * Real.log (buchstabZ d))

/-- The Buchstab argument with perturbed cutoff `z_d`. -/
noncomputable def buchstabZDistanceArgument (N d : ℕ) : ℝ :=
  Real.log (N - d : ℕ) / Real.log (buchstabZ d)

/-- A single summand in the second display of `lem:buchstab-summation`. -/
noncomputable def buchstabZDistanceTerm (N d : ℕ) : ℝ :=
  buchstabZDistanceWeight N d *
    buchstabFunction (buchstabZDistanceArgument N d)

/-- Exact real-power window `16 ≤ d ≤ N^δ` from the second display. -/
noncomputable def buchstabZSmallDistanceWindow (δ : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 16 N).filter (fun d ↦ (d : ℝ) ≤ (N : ℝ) ^ δ)

/-- The second finite Buchstab sum in the paper. -/
noncomputable def buchstabZSmallDistanceSum (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabZSmallDistanceWindow δ N, buchstabZDistanceTerm N d

/-- A convenient global logarithmic upper bound used to control `z_d`. -/
lemma log_le_two_mul_sqrt_sub_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x - 2 := by
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have h := Real.log_le_sub_one_of_pos hsqrt
  rw [Real.log_sqrt (by linarith)] at h
  linarith

/-- The perturbed cutoff stays uniformly away from `1` on its literal
paper range. -/
theorem four_thirds_le_buchstabZ {d : ℕ} (hd : 16 ≤ d) :
    (4 / 3 : ℝ) ≤ buchstabZ d := by
  have hdR : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdPos : (0 : ℝ) < d := by positivity
  have hlogPos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt d := by
    have := Real.sqrt_le_sqrt hdR
    norm_num at this
    exact this
  have hlog := log_le_two_mul_sqrt_sub_two
    (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega))
  have hsquare : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hfactor : 0 ≤
      (Real.sqrt (d : ℝ) - 4) * (3 * Real.sqrt (d : ℝ) - 4) :=
    mul_nonneg (by linarith) (by linarith)
  unfold buchstabZ
  rw [le_div_iff₀ (mul_pos (by norm_num) hlogPos)]
  nlinarith

theorem log_buchstabZ_pos {d : ℕ} (hd : 16 ≤ d) :
    0 < Real.log (buchstabZ d) := by
  exact Real.log_pos ((show (1 : ℝ) < 4 / 3 by norm_num).trans_le
    (four_thirds_le_buchstabZ hd))

theorem log_four_thirds_le_log_buchstabZ {d : ℕ} (hd : 16 ≤ d) :
    Real.log (4 / 3 : ℝ) ≤ Real.log (buchstabZ d) := by
  exact Real.log_le_log (by norm_num) (four_thirds_le_buchstabZ hd)

lemma buchstabZ_le_natCast {d : ℕ} (hd : 16 ≤ d) :
    buchstabZ d ≤ (d : ℝ) := by
  have hlogOne : 1 ≤ Real.log (d : ℝ) :=
    one_le_log_nat_of_sixteen_le hd
  unfold buchstabZ
  exact div_le_self (by positivity) (by linarith)

lemma log_buchstabZ_le_log_natCast {d : ℕ} (hd : 16 ≤ d) :
    Real.log (buchstabZ d) ≤ Real.log (d : ℝ) := by
  have hzpos : 0 < buchstabZ d :=
    (show (0 : ℝ) < 4 / 3 by norm_num).trans_le (four_thirds_le_buchstabZ hd)
  exact Real.log_le_log hzpos (buchstabZ_le_natCast hd)

lemma mem_smallWindow_of_mem_zSmallWindow
    {δ : ℝ} {N d : ℕ} (hd : d ∈ buchstabZSmallDistanceWindow δ N) :
    d ∈ buchstabSmallDistanceWindow δ N := by
  have hdFilter := Finset.mem_filter.mp hd
  have hdBounds := Finset.mem_Icc.mp hdFilter.1
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hdBounds.2⟩, hdFilter.2⟩

/-- The perturbed Buchstab argument is at least its unperturbed counterpart,
and hence also lies beyond `3` on the paper's cutoff range. -/
lemma buchstabZDistanceArgument_gt_three_of_mem_smallWindow
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4) (hN : 2 ≤ N)
    (hd : d ∈ buchstabZSmallDistanceWindow δ N) :
    3 < buchstabZDistanceArgument N d := by
  have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
  have hd16 : 16 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hdSmall := mem_smallWindow_of_mem_zSmallWindow hd
  have hbase :=
    buchstabDistanceArgument_gt_three_of_mem_smallWindow hδ hN hdSmall
  have hlogSub : 0 ≤ Real.log (N - d : ℕ) := by
    have hcube := cube_lt_sub_of_mem_buchstabSmallDistanceWindow hδ hN hdSmall
    have : 1 ≤ N - d := by omega
    exact Real.log_nonneg (by exact_mod_cast this)
  have hzlog : 0 < Real.log (buchstabZ d) := log_buchstabZ_pos hd16
  have hcompare : buchstabDistanceArgument N d ≤
      buchstabZDistanceArgument N d := by
    unfold buchstabDistanceArgument buchstabZDistanceArgument
    exact div_le_div_of_nonneg_left hlogSub hzlog
      (log_buchstabZ_le_log_natCast hd16)
  exact hbase.trans_le hcompare

/-- Limiting-density model for a perturbed-cutoff summand. -/
noncomputable def buchstabZDistanceModelTerm (N d : ℕ) : ℝ :=
  buchstabZDistanceWeight N d *
    Real.exp (-Real.eulerMascheroniConstant)

/-- Finite limiting-density model for the second Buchstab sum. -/
noncomputable def buchstabZSmallDistanceModel (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabZSmallDistanceWindow δ N,
    buchstabZDistanceModelTerm N d

lemma buchstabZDistanceWeight_nonneg {N d : ℕ} (hd : 16 ≤ d) :
    0 ≤ buchstabZDistanceWeight N d := by
  unfold buchstabZDistanceWeight
  exact div_nonneg (by positivity)
    (mul_nonneg (by positivity) (log_buchstabZ_pos hd).le)

theorem abs_buchstabZDistanceTerm_sub_model_le
    {N d : ℕ} (hd : 16 ≤ d)
    (harg : 3 < buchstabZDistanceArgument N d) :
    |buchstabZDistanceTerm N d - buchstabZDistanceModelTerm N d| ≤
      buchstabZDistanceWeight N d *
        (2 / (buchstabZDistanceArgument N d - 1)) := by
  have hw : 0 ≤ buchstabZDistanceWeight N d :=
    buchstabZDistanceWeight_nonneg hd
  rw [buchstabZDistanceTerm, buchstabZDistanceModelTerm]
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left
    (abs_buchstabFunction_sub_exp_neg_eulerMascheroni_le harg) hw

lemma buchstabZDistance_weighted_rate_eq {N d : ℕ} (hd : 16 ≤ d)
    (hgap : Real.log (buchstabZ d) < Real.log (N - d : ℕ)) :
    buchstabZDistanceWeight N d *
        (2 / (buchstabZDistanceArgument N d - 1)) =
      2 * (N - d : ℕ) /
        ((d : ℝ) *
          (Real.log (N - d : ℕ) - Real.log (buchstabZ d))) := by
  have hlogz : Real.log (buchstabZ d) ≠ 0 :=
    (log_buchstabZ_pos hd).ne'
  have hgapNe :
      Real.log (N - d : ℕ) - Real.log (buchstabZ d) ≠ 0 :=
    (sub_pos.mpr hgap).ne'
  unfold buchstabZDistanceWeight buchstabZDistanceArgument
  field_simp [hlogz, hgapNe]

theorem buchstabZDistance_weighted_rate_le
    {δ : ℝ} {N d : ℕ} (hδ : δ < 1 / 4)
    (hN : 16 ≤ N) (hd : d ∈ buchstabZSmallDistanceWindow δ N) :
    buchstabZDistanceWeight N d *
        (2 / (buchstabZDistanceArgument N d - 1)) ≤
      4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
  have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
  have hd16 : 16 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  have hdSmall := mem_smallWindow_of_mem_zSmallWindow hd
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hgapD := half_log_le_buchstabDistance_log_gap hδ hN hdSmall
  have hlogCompare := log_buchstabZ_le_log_natCast hd16
  have hgapZ : Real.log (N : ℝ) / 2 ≤
      Real.log (N - d : ℕ) - Real.log (buchstabZ d) := by linarith
  have hgapPos : 0 <
      Real.log (N - d : ℕ) - Real.log (buchstabZ d) := by linarith
  have hgapLog : Real.log (buchstabZ d) < Real.log (N - d : ℕ) :=
    sub_pos.mp hgapPos
  rw [buchstabZDistance_weighted_rate_eq hd16 hgapLog]
  calc
    2 * (N - d : ℕ) /
          ((d : ℝ) *
            (Real.log (N - d : ℕ) - Real.log (buchstabZ d))) ≤
        2 * (N : ℝ) /
          ((d : ℝ) * (Real.log (N : ℝ) / 2)) := by
      gcongr
      exact_mod_cast Nat.sub_le N d
    _ = 4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
      field_simp
      ring

lemma sum_inv_buchstabZSmallDistanceWindow_le (δ : ℝ) (N : ℕ) :
    (∑ d ∈ buchstabZSmallDistanceWindow δ N, ((d : ℝ)⁻¹)) ≤
      1 + Real.log N := by
  calc
    (∑ d ∈ buchstabZSmallDistanceWindow δ N, ((d : ℝ)⁻¹)) ≤
        ∑ d ∈ buchstabSmallDistanceWindow δ N, ((d : ℝ)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _d hd ↦ mem_smallWindow_of_mem_zSmallWindow hd
      · intro d _hd _hnot
        positivity
    _ ≤ 1 + Real.log N := sum_inv_buchstabSmallDistanceWindow_le δ N

/-- Uniform linear replacement of the perturbed Buchstab function by its
limiting density. -/
theorem abs_buchstabZSmallDistanceSum_sub_model_le_eight_mul
    {δ : ℝ} {N : ℕ} (hδ : δ < 1 / 4) (hN : 16 ≤ N) :
    |buchstabZSmallDistanceSum δ N - buchstabZSmallDistanceModel δ N| ≤
      8 * (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsumInv := sum_inv_buchstabZSmallDistanceWindow_le δ N
  unfold buchstabZSmallDistanceSum buchstabZSmallDistanceModel
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ buchstabZSmallDistanceWindow δ N,
        (buchstabZDistanceTerm N d - buchstabZDistanceModelTerm N d)| ≤
      ∑ d ∈ buchstabZSmallDistanceWindow δ N,
        |buchstabZDistanceTerm N d - buchstabZDistanceModelTerm N d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ buchstabZSmallDistanceWindow δ N,
        buchstabZDistanceWeight N d *
          (2 / (buchstabZDistanceArgument N d - 1)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
      exact abs_buchstabZDistanceTerm_sub_model_le
        (Finset.mem_Icc.mp hdIcc).1
        (buchstabZDistanceArgument_gt_three_of_mem_smallWindow
          hδ (by omega) hd)
    _ ≤ ∑ d ∈ buchstabZSmallDistanceWindow δ N,
        4 * (N : ℝ) / ((d : ℝ) * Real.log N) := by
      exact Finset.sum_le_sum fun d hd ↦
        buchstabZDistance_weighted_rate_le hδ hN hd
    _ = (4 * (N : ℝ) / Real.log N) *
        ∑ d ∈ buchstabZSmallDistanceWindow δ N, ((d : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
      have hd16 : 16 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp [hd0, hlogN.ne']
    _ ≤ (4 * (N : ℝ) / Real.log N) * (1 + Real.log N) := by
      exact mul_le_mul_of_nonneg_left hsumInv (by positivity)
    _ ≤ 8 * (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogN]
      have hlogOne := one_le_log_nat_of_sixteen_le hN
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith

/-! ### A summable majorant for the cutoff perturbation -/

/-- The integrable majorant `1/(x (log x)^(3/2))`. -/
noncomputable def invMulLogThreeHalves (x : ℝ) : ℝ :=
  1 / (x * (Real.log x) ^ (3 / 2 : ℝ))

private lemma hasDerivAt_neg_two_mul_log_rpow {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦
      -2 * (Real.log t) ^ (-1 / 2 : ℝ))
      (invMulLogThreeHalves x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have h := ((Real.hasDerivAt_log hx0).rpow_const
    (p := (-1 / 2 : ℝ)) (Or.inl hlog)).const_mul (-2)
  have heq : (-2 : ℝ) *
      (x⁻¹ * (-1 / 2 : ℝ) *
        (Real.log x) ^ ((-1 / 2 : ℝ) - 1)) =
      invMulLogThreeHalves x := by
    unfold invMulLogThreeHalves
    rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (Real.log_pos hx).le]
    field_simp
  rw [← heq]
  exact h

theorem integrableOn_invMulLogThreeHalves_Ioi :
    IntegrableOn invMulLogThreeHalves (Set.Ioi 16) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ ↦ -2 * (Real.log t) ^ (-1 / 2 : ℝ))
    (l := 0)
  · intro x hx
    exact hasDerivAt_neg_two_mul_log_rpow (by linarith [Set.mem_Ici.mp hx])
  · intro x hx
    unfold invMulLogThreeHalves
    have hx16 : 16 < x := Set.mem_Ioi.mp hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact one_div_nonneg.mpr
      (mul_nonneg (by linarith) (Real.rpow_nonneg hlog.le _))
  · have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      Real.tendsto_log_atTop
    convert h.const_mul (-2) using 1 <;> norm_num

lemma invMulLogThreeHalves_antitone :
    AntitoneOn invMulLogThreeHalves (Set.Ici 16) := by
  intro a ha b hb hab
  change 16 ≤ a at ha
  change 16 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := hla.trans_le (Real.log_le_log ha0 hab)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hrpow : (Real.log a) ^ (3 / 2 : ℝ) ≤
      (Real.log b) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hla.le hlab (by norm_num)
  apply one_div_le_one_div_of_le
    (mul_pos ha0 (Real.rpow_pos_of_pos hla _))
  exact mul_le_mul hab hrpow (Real.rpow_nonneg hla.le _) hb0.le

theorem summable_invMulLogThreeHalves_nat :
    Summable (fun d : ℕ ↦ invMulLogThreeHalves d) := by
  apply invMulLogThreeHalves_antitone.summable_of_integrableOn_Ioi
    integrableOn_invMulLogThreeHalves_Ioi
  intro x hx
  unfold invMulLogThreeHalves
  have hx16 : 16 < x := Set.mem_Ioi.mp hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  exact one_div_nonneg.mpr
    (mul_nonneg (by linarith) (Real.rpow_nonneg hlog.le _))

/-- An explicit integer threshold beyond which the elementary
`log(2 log d)` perturbation is dominated by a square root. -/
noncomputable def buchstabZLargeThreshold : ℕ :=
  ⌈Real.exp 64⌉₊

lemma log_two_mul_le_four_sqrt {a : ℝ} (ha : 0 < a) :
    Real.log (2 * a) ≤ 4 * Real.sqrt a := by
  have h2a : 0 < 2 * a := mul_pos (by norm_num) ha
  have hsqrt : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 h2a
  have h := Real.log_le_sub_one_of_pos hsqrt
  rw [Real.log_sqrt h2a.le] at h
  have hsqrtTwo : Real.sqrt (2 : ℝ) ≤ 2 := by norm_num
  have hsqrtBound : Real.sqrt (2 * a) ≤ 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right hsqrtTwo (Real.sqrt_nonneg _)
  linarith

lemma log_buchstabZ_eq {d : ℕ} (hd : 16 ≤ d) :
    Real.log (buchstabZ d) =
      Real.log (d : ℝ) - Real.log (2 * Real.log (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hlogd : Real.log (d : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
  unfold buchstabZ
  exact Real.log_div hd0 (mul_ne_zero (by norm_num) hlogd)

lemma sixty_four_le_log_of_buchstabZLargeThreshold_le {d : ℕ}
    (hd : buchstabZLargeThreshold ≤ d) :
    (64 : ℝ) ≤ Real.log (d : ℝ) := by
  have hexpLe : Real.exp 64 ≤ (d : ℝ) := Nat.ceil_le.mp hd
  have h := Real.log_le_log (Real.exp_pos 64) hexpLe
  simpa using h

lemma sqrt_le_one_eighth_mul_self {a : ℝ} (ha : 64 ≤ a) :
    Real.sqrt a ≤ a / 8 := by
  have ha0 : 0 ≤ a := by linarith
  have hs8 : (8 : ℝ) ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt ha
    norm_num at this
    exact this
  have hsquare : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0
  nlinarith

lemma half_log_le_log_buchstabZ_of_largeThreshold_le {d : ℕ}
    (hd16 : 16 ≤ d) (hd : buchstabZLargeThreshold ≤ d) :
    Real.log (d : ℝ) / 2 ≤ Real.log (buchstabZ d) := by
  have hlog64 := sixty_four_le_log_of_buchstabZLargeThreshold_le hd
  have hlogPos : 0 < Real.log (d : ℝ) := by linarith
  have hnum := log_two_mul_le_four_sqrt hlogPos
  have hsqrt := sqrt_le_one_eighth_mul_self hlog64
  rw [log_buchstabZ_eq hd16]
  linarith

/-- The reciprocal-log perturbation in the `z_d` model. -/
noncomputable def buchstabZDensityDifference (d : ℕ) : ℝ :=
  1 / Real.log (buchstabZ d) - 1 / Real.log d

lemma buchstabZDensityDifference_eq {d : ℕ} (hd : 16 ≤ d) :
    buchstabZDensityDifference d =
      Real.log (2 * Real.log (d : ℝ)) /
        (Real.log (d : ℝ) * Real.log (buchstabZ d)) := by
  have hlogd : Real.log (d : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
  have hlogz : Real.log (buchstabZ d) ≠ 0 := (log_buchstabZ_pos hd).ne'
  have hdiff : Real.log (d : ℝ) -
      Real.log (2 * Real.log (d : ℝ)) ≠ 0 := by
    rw [← log_buchstabZ_eq hd]
    exact hlogz
  have hdiff' : Real.log (d : ℝ) -
      Real.log (Real.log (d : ℝ) * 2) ≠ 0 := by
    simpa [mul_comm] using hdiff
  unfold buchstabZDensityDifference
  rw [log_buchstabZ_eq hd]
  field_simp [hlogd, hdiff']
  ring

lemma buchstabZDensityDifference_nonneg {d : ℕ} (hd : 16 ≤ d) :
    0 ≤ buchstabZDensityDifference d := by
  unfold buchstabZDensityDifference
  exact sub_nonneg.mpr (one_div_le_one_div_of_le
    (log_buchstabZ_pos hd) (log_buchstabZ_le_log_natCast hd))

lemma weighted_buchstabZDensityDifference_le_majorant {d : ℕ}
    (hd16 : 16 ≤ d) (hd : buchstabZLargeThreshold ≤ d) :
    (1 / (d : ℝ)) * buchstabZDensityDifference d ≤
      8 * invMulLogThreeHalves d := by
  have ha : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hb : 0 < Real.log (buchstabZ d) := log_buchstabZ_pos hd16
  have hL : Real.log (2 * Real.log (d : ℝ)) ≤
      4 * Real.sqrt (Real.log (d : ℝ)) := log_two_mul_le_four_sqrt ha
  have hhalf := half_log_le_log_buchstabZ_of_largeThreshold_le hd16 hd
  have hsquare : (Real.sqrt (Real.log (d : ℝ))) ^ 2 =
      Real.log (d : ℝ) := Real.sq_sqrt ha.le
  rw [buchstabZDensityDifference_eq hd16]
  have hq : Real.log (2 * Real.log (d : ℝ)) /
        (Real.log (d : ℝ) * Real.log (buchstabZ d)) ≤
      8 / ((Real.log (d : ℝ)) ^ (3 / 2 : ℝ)) := by
    calc
      Real.log (2 * Real.log (d : ℝ)) /
          (Real.log (d : ℝ) * Real.log (buchstabZ d)) ≤
        (4 * Real.sqrt (Real.log (d : ℝ))) /
          (Real.log (d : ℝ) * (Real.log (d : ℝ) / 2)) := by
        gcongr
      _ = 8 / ((Real.log (d : ℝ)) ^ (3 / 2 : ℝ)) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp
        nlinarith
  unfold invMulLogThreeHalves
  calc
    (1 / (d : ℝ)) *
        (Real.log (2 * Real.log (d : ℝ)) /
          (Real.log (d : ℝ) * Real.log (buchstabZ d))) ≤
      (1 / (d : ℝ)) *
        (8 / ((Real.log (d : ℝ)) ^ (3 / 2 : ℝ))) := by gcongr
    _ = 8 * (1 / ((d : ℝ) *
        (Real.log (d : ℝ)) ^ (3 / 2 : ℝ))) := by field_simp

/-- A nonnegative globally summable extension of the reciprocal-log
perturbation. -/
noncomputable def buchstabZWeightedDifference (d : ℕ) : ℝ :=
  if 16 ≤ d then
    (1 / (d : ℝ)) * buchstabZDensityDifference d
  else 0

lemma buchstabZWeightedDifference_nonneg (d : ℕ) :
    0 ≤ buchstabZWeightedDifference d := by
  unfold buchstabZWeightedDifference
  split_ifs with hd
  · exact mul_nonneg (by positivity) (buchstabZDensityDifference_nonneg hd)
  · exact le_rfl

theorem summable_buchstabZWeightedDifference :
    Summable buchstabZWeightedDifference := by
  apply (summable_invMulLogThreeHalves_nat.mul_left 8).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop buchstabZLargeThreshold,
    Filter.eventually_ge_atTop 16] with d hdLarge hd16
  rw [Real.norm_eq_abs, abs_of_nonneg (buchstabZWeightedDifference_nonneg d)]
  unfold buchstabZWeightedDifference
  rw [if_pos hd16]
  exact weighted_buchstabZDensityDifference_le_majorant hd16 hdLarge

/-- Explicit finite constant controlling every `z_d` density perturbation. -/
noncomputable def buchstabZPerturbationConstant : ℝ :=
  ∑' d : ℕ, buchstabZWeightedDifference d

theorem buchstabZPerturbationConstant_nonneg :
    0 ≤ buchstabZPerturbationConstant :=
  tsum_nonneg buchstabZWeightedDifference_nonneg

lemma finite_buchstabZWeightedDifference_le_constant (S : Finset ℕ)
    (hS : ∀ d ∈ S, 16 ≤ d) :
    (∑ d ∈ S, (1 / (d : ℝ)) * buchstabZDensityDifference d) ≤
      buchstabZPerturbationConstant := by
  have heq :
      (∑ d ∈ S, (1 / (d : ℝ)) * buchstabZDensityDifference d) =
        ∑ d ∈ S, buchstabZWeightedDifference d := by
    apply Finset.sum_congr rfl
    intro d hd
    simp [buchstabZWeightedDifference, hS d hd]
  rw [heq, buchstabZPerturbationConstant]
  exact summable_buchstabZWeightedDifference.sum_le_tsum S
    (fun d _hd ↦ buchstabZWeightedDifference_nonneg d)

lemma buchstabZSmallDistanceWindow_subset_smallDistanceWindow
    (δ : ℝ) (N : ℕ) :
    buchstabZSmallDistanceWindow δ N ⊆
      buchstabSmallDistanceWindow δ N := by
  exact fun _d hd ↦ mem_smallWindow_of_mem_zSmallWindow hd

lemma smallDistanceWindow_diff_zSmallDistanceWindow_eq
    (δ : ℝ) (N : ℕ) :
    buchstabSmallDistanceWindow δ N \
        buchstabZSmallDistanceWindow δ N =
      (buchstabSmallDistanceWindow δ N).filter (fun d ↦ d < 16) := by
  ext d
  simp only [Finset.mem_sdiff, Finset.mem_filter,
    buchstabSmallDistanceWindow, buchstabZSmallDistanceWindow,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd3, hdN⟩, hdPow⟩, hnot⟩
    exact ⟨⟨⟨hd3, hdN⟩, hdPow⟩, by
      by_contra h
      apply hnot
      exact ⟨⟨by omega, hdN⟩, hdPow⟩⟩
  · rintro ⟨⟨⟨hd3, hdN⟩, hdPow⟩, hd16⟩
    exact ⟨⟨⟨hd3, hdN⟩, hdPow⟩, by
      rintro ⟨⟨h16, _⟩, _⟩
      omega⟩

lemma buchstabInvMulLog_nonneg_nat (d : ℕ) :
    0 ≤ buchstabInvMulLog d := by
  unfold buchstabInvMulLog
  by_cases hd : d ≤ 1
  · interval_cases d <;> norm_num
  · have : 2 ≤ d := by omega
    positivity

lemma buchstabLogDensitySum_zWindow_sub_smallWindow_abs_le
    (δ : ℝ) (N : ℕ) :
    |(∑ d ∈ buchstabZSmallDistanceWindow δ N,
          buchstabInvMulLog d) - buchstabLogDensitySum δ N| ≤
      ∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d := by
  have hsub := buchstabZSmallDistanceWindow_subset_smallDistanceWindow δ N
  have hsplit := Finset.sum_sdiff hsub
    (f := fun d : ℕ ↦ buchstabInvMulLog d)
  rw [buchstabLogDensitySum, ← hsplit]
  rw [show (∑ d ∈ buchstabZSmallDistanceWindow δ N,
          buchstabInvMulLog d) -
        ((∑ d ∈ buchstabSmallDistanceWindow δ N \
            buchstabZSmallDistanceWindow δ N,
              buchstabInvMulLog d) +
          ∑ d ∈ buchstabZSmallDistanceWindow δ N,
            buchstabInvMulLog d) =
        -(∑ d ∈ buchstabSmallDistanceWindow δ N \
          buchstabZSmallDistanceWindow δ N,
            buchstabInvMulLog d) by ring,
      abs_neg, abs_of_nonneg]
  · rw [smallDistanceWindow_diff_zSmallDistanceWindow_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      have hdFilter := Finset.mem_filter.mp hd
      have hdIcc : d ∈ Finset.Icc 3 N :=
        (Finset.mem_filter.mp hdFilter.1).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdIcc).1, by omega⟩
    · intro d _hd _hnot
      exact buchstabInvMulLog_nonneg_nat d
  · exact Finset.sum_nonneg fun d _hd ↦ buchstabInvMulLog_nonneg_nat d

/-- The `z_d` logarithmic-density model differs from the unperturbed one by
a uniformly bounded amount. -/
theorem abs_buchstabZLogDensitySum_sub_unperturbed_le
    (δ : ℝ) (N : ℕ) :
    |(∑ d ∈ buchstabZSmallDistanceWindow δ N,
          1 / ((d : ℝ) * Real.log (buchstabZ d))) -
        buchstabLogDensitySum δ N| ≤
      buchstabZPerturbationConstant +
        ∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d := by
  let SZ : ℝ := ∑ d ∈ buchstabZSmallDistanceWindow δ N,
    1 / ((d : ℝ) * Real.log (buchstabZ d))
  let SD : ℝ := ∑ d ∈ buchstabZSmallDistanceWindow δ N,
    buchstabInvMulLog d
  have hdiffEq : SZ - SD =
      ∑ d ∈ buchstabZSmallDistanceWindow δ N,
        (1 / (d : ℝ)) * buchstabZDensityDifference d := by
    dsimp [SZ, SD]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
    have hd16 : 16 ≤ d := (Finset.mem_Icc.mp hdIcc).1
    unfold buchstabInvMulLog buchstabZDensityDifference
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hlogd : Real.log (d : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
    have hlogz : Real.log (buchstabZ d) ≠ 0 :=
      (log_buchstabZ_pos hd16).ne'
    field_simp [hd0, hlogd, hlogz]
  have hdiffNonneg : 0 ≤ SZ - SD := by
    rw [hdiffEq]
    exact Finset.sum_nonneg fun d hd ↦ by
      have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
      exact mul_nonneg (by positivity)
        (buchstabZDensityDifference_nonneg (Finset.mem_Icc.mp hdIcc).1)
  have hdiffBound : SZ - SD ≤ buchstabZPerturbationConstant := by
    rw [hdiffEq]
    apply finite_buchstabZWeightedDifference_le_constant
    intro d hd
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hwindow :=
    buchstabLogDensitySum_zWindow_sub_smallWindow_abs_le δ N
  change |SZ - buchstabLogDensitySum δ N| ≤ _
  rw [show SZ - buchstabLogDensitySum δ N =
      (SZ - SD) + (SD - buchstabLogDensitySum δ N) by ring]
  calc
    |(SZ - SD) + (SD - buchstabLogDensitySum δ N)| ≤
        |SZ - SD| + |SD - buchstabLogDensitySum δ N| := abs_add_le _ _
    _ = (SZ - SD) + |SD - buchstabLogDensitySum δ N| := by
      rw [abs_of_nonneg hdiffNonneg]
    _ ≤ buchstabZPerturbationConstant +
        ∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d :=
      add_le_add hdiffBound hwindow

/-- The lower-order `z_d` expansion term. -/
noncomputable def buchstabZLogRemainder (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabZSmallDistanceWindow δ N,
    1 / Real.log (buchstabZ d)

theorem buchstabZLogRemainder_nonneg (δ : ℝ) (N : ℕ) :
    0 ≤ buchstabZLogRemainder δ N := by
  unfold buchstabZLogRemainder
  apply Finset.sum_nonneg
  intro d hd
  have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
  exact one_div_nonneg.mpr
    (log_buchstabZ_pos (Finset.mem_Icc.mp hdIcc).1).le

theorem buchstabZLogRemainder_le (δ : ℝ) {N : ℕ} :
    buchstabZLogRemainder δ N ≤
      (N : ℝ) / Real.log (4 / 3 : ℝ) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsubset : buchstabZSmallDistanceWindow δ N ⊆ Finset.Icc 1 N := by
    intro d hd
    have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
    have hdBounds := Finset.mem_Icc.mp hdIcc
    exact Finset.mem_Icc.mpr ⟨by omega, hdBounds.2⟩
  have hcard : (buchstabZSmallDistanceWindow δ N).card ≤ N := by
    calc
      (buchstabZSmallDistanceWindow δ N).card ≤ (Finset.Icc 1 N).card :=
        Finset.card_le_card hsubset
      _ ≤ N := by simp
  calc
    buchstabZLogRemainder δ N ≤
        ∑ _d ∈ buchstabZSmallDistanceWindow δ N,
          1 / Real.log (4 / 3 : ℝ) := by
      unfold buchstabZLogRemainder
      apply Finset.sum_le_sum
      intro d hd
      have hdIcc : d ∈ Finset.Icc 16 N := (Finset.mem_filter.mp hd).1
      have hd16 : 16 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      exact one_div_le_one_div_of_le hlog43
        (log_four_thirds_le_log_buchstabZ hd16)
    _ = ((buchstabZSmallDistanceWindow δ N).card : ℝ) /
        Real.log (4 / 3 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ (N : ℝ) / Real.log (4 / 3 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlog43.le
      exact_mod_cast hcard

private lemma buchstabZDistanceModelTerm_eq_expansion
    {N d : ℕ} (hd16 : 16 ≤ d) (hdN : d ≤ N) :
    buchstabZDistanceModelTerm N d =
      Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) *
          (1 / ((d : ℝ) * Real.log (buchstabZ d))) -
          1 / Real.log (buchstabZ d)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hlogz : Real.log (buchstabZ d) ≠ 0 :=
    (log_buchstabZ_pos hd16).ne'
  unfold buchstabZDistanceModelTerm buchstabZDistanceWeight
  rw [Nat.cast_sub hdN]
  field_simp [hd0, hlogz]

theorem buchstabZSmallDistanceModel_eq_expansion (δ : ℝ) (N : ℕ) :
    buchstabZSmallDistanceModel δ N =
      Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) *
          (∑ d ∈ buchstabZSmallDistanceWindow δ N,
            1 / ((d : ℝ) * Real.log (buchstabZ d))) -
          buchstabZLogRemainder δ N) := by
  unfold buchstabZSmallDistanceModel buchstabZLogRemainder
  calc
    (∑ d ∈ buchstabZSmallDistanceWindow δ N,
        buchstabZDistanceModelTerm N d) =
      ∑ d ∈ buchstabZSmallDistanceWindow δ N,
        Real.exp (-Real.eulerMascheroniConstant) *
          ((N : ℝ) *
              (1 / ((d : ℝ) * Real.log (buchstabZ d))) -
            1 / Real.log (buchstabZ d)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdBounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      exact buchstabZDistanceModelTerm_eq_expansion hdBounds.1 hdBounds.2
    _ = Real.exp (-Real.eulerMascheroniConstant) *
        ((N : ℝ) *
            (∑ d ∈ buchstabZSmallDistanceWindow δ N,
              1 / ((d : ℝ) * Real.log (buchstabZ d))) -
          ∑ d ∈ buchstabZSmallDistanceWindow δ N,
            1 / Real.log (buchstabZ d)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

/-- A displayed constant for the `z_d` logarithmic-density comparison. -/
noncomputable def buchstabZDensityErrorConstant (δ : ℝ) : ℝ :=
  buchstabZPerturbationConstant +
    (∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d) +
    buchstabInvMulLog 3 + 1 +
    |Real.log δ - Real.log (Real.log 3)|

theorem buchstabZDensityErrorConstant_nonneg (δ : ℝ) :
    0 ≤ buchstabZDensityErrorConstant δ := by
  unfold buchstabZDensityErrorConstant
  have hpert := buchstabZPerturbationConstant_nonneg
  have hfinite : 0 ≤
      ∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d :=
    Finset.sum_nonneg fun d _ ↦ buchstabInvMulLog_nonneg_nat d
  have hinv : 0 ≤ buchstabInvMulLog 3 := buchstabInvMulLog_nonneg_nat 3
  positivity

/-- Explicit comparison of the perturbed density sum with `log log N`. -/
theorem abs_buchstabZLogDensitySum_sub_loglog_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |(∑ d ∈ buchstabZSmallDistanceWindow δ N,
          1 / ((d : ℝ) * Real.log (buchstabZ d))) -
        Real.log (Real.log N)| ≤
      buchstabZDensityErrorConstant δ := by
  calc
    |(∑ d ∈ buchstabZSmallDistanceWindow δ N,
          1 / ((d : ℝ) * Real.log (buchstabZ d))) -
        Real.log (Real.log N)| ≤
      |(∑ d ∈ buchstabZSmallDistanceWindow δ N,
          1 / ((d : ℝ) * Real.log (buchstabZ d))) -
        buchstabLogDensitySum δ N| +
      |buchstabLogDensitySum δ N - Real.log (Real.log N)| :=
      abs_sub_le _ _ _
    _ ≤ (buchstabZPerturbationConstant +
          ∑ d ∈ Finset.Icc (3 : ℕ) 15, buchstabInvMulLog d) +
        (buchstabInvMulLog 3 + 1 +
          |Real.log δ - Real.log (Real.log 3)|) :=
      add_le_add
        (abs_buchstabZLogDensitySum_sub_unperturbed_le δ N)
        (abs_buchstabLogDensitySum_sub_loglog_le hδ0 hδ hN hpow)
    _ = buchstabZDensityErrorConstant δ := by
      unfold buchstabZDensityErrorConstant
      ring

/-- Explicit linear error for the perturbed limiting-density model. -/
theorem abs_buchstabZSmallDistanceModel_sub_main_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 2 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabZSmallDistanceModel δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      Real.exp (-Real.eulerMascheroniConstant) *
        (buchstabZDensityErrorConstant δ +
          1 / Real.log (4 / 3 : ℝ)) * (N : ℝ) := by
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  let SZ : ℝ := ∑ d ∈ buchstabZSmallDistanceWindow δ N,
    1 / ((d : ℝ) * Real.log (buchstabZ d))
  have hc : 0 < c := Real.exp_pos _
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hS : |SZ - Real.log (Real.log N)| ≤
      buchstabZDensityErrorConstant δ :=
    abs_buchstabZLogDensitySum_sub_loglog_le hδ0 hδ hN hpow
  have hR0 : 0 ≤ buchstabZLogRemainder δ N :=
    buchstabZLogRemainder_nonneg δ N
  have hR : buchstabZLogRemainder δ N ≤
      (N : ℝ) / Real.log (4 / 3 : ℝ) := buchstabZLogRemainder_le δ
  rw [buchstabZSmallDistanceModel_eq_expansion]
  change |c * ((N : ℝ) * SZ - buchstabZLogRemainder δ N) -
    c * (N : ℝ) * Real.log (Real.log N)| ≤ _
  rw [show c * ((N : ℝ) * SZ - buchstabZLogRemainder δ N) -
      c * (N : ℝ) * Real.log (Real.log N) =
      c * ((N : ℝ) * (SZ - Real.log (Real.log N)) -
        buchstabZLogRemainder δ N) by ring,
    abs_mul, abs_of_pos hc]
  calc
    c * |(N : ℝ) * (SZ - Real.log (Real.log N)) -
        buchstabZLogRemainder δ N| ≤
      c * (|(N : ℝ) * (SZ - Real.log (Real.log N))| +
        |buchstabZLogRemainder δ N|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hc.le
    _ = c * ((N : ℝ) * |SZ - Real.log (Real.log N)| +
        buchstabZLogRemainder δ N) := by
      rw [abs_mul, abs_of_nonneg hN0, abs_of_nonneg hR0]
    _ ≤ c * ((N : ℝ) * buchstabZDensityErrorConstant δ +
        (N : ℝ) / Real.log (4 / 3 : ℝ)) := by gcongr
    _ = Real.exp (-Real.eulerMascheroniConstant) *
        (buchstabZDensityErrorConstant δ +
          1 / Real.log (4 / 3 : ℝ)) * (N : ℝ) := by
      dsimp [c]
      ring

/-- Explicit fixed-`δ` constant for the second Buchstab sum. -/
noncomputable def buchstabSecondErrorConstant (δ : ℝ) : ℝ :=
  8 + Real.exp (-Real.eulerMascheroniConstant) *
    (buchstabZDensityErrorConstant δ + 1 / Real.log (4 / 3 : ℝ))

theorem buchstabSecondErrorConstant_nonneg (δ : ℝ) :
    0 ≤ buchstabSecondErrorConstant δ := by
  unfold buchstabSecondErrorConstant
  have hden : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hB := buchstabZDensityErrorConstant_nonneg δ
  positivity

/-- Finite, constant-explicit version of the second display in
`lem:buchstab-summation`. -/
theorem abs_buchstabZSmallDistanceSum_sub_main_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hN : 16 ≤ N) (hpow : 3 ≤ (N : ℝ) ^ δ) :
    |buchstabZSmallDistanceSum δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      buchstabSecondErrorConstant δ * (N : ℝ) := by
  calc
    |buchstabZSmallDistanceSum δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| ≤
      |buchstabZSmallDistanceSum δ N - buchstabZSmallDistanceModel δ N| +
      |buchstabZSmallDistanceModel δ N -
        Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
          Real.log (Real.log N)| := abs_sub_le _ _ _
    _ ≤ 8 * (N : ℝ) +
        Real.exp (-Real.eulerMascheroniConstant) *
          (buchstabZDensityErrorConstant δ +
            1 / Real.log (4 / 3 : ℝ)) * (N : ℝ) :=
      add_le_add
        (abs_buchstabZSmallDistanceSum_sub_model_le_eight_mul hδ hN)
        (abs_buchstabZSmallDistanceModel_sub_main_le hδ0 hδ
          (by omega) hpow)
    _ = buchstabSecondErrorConstant δ * (N : ℝ) := by
      unfold buchstabSecondErrorConstant
      ring

/-- Paper-facing `O_δ(N)` semantics for the second Buchstab summation
estimate. -/
theorem buchstabZSmallDistanceSum_eventually_linearError
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |buchstabZSmallDistanceSum δ N -
          Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
            Real.log (Real.log N)| ≤
        buchstabSecondErrorConstant δ * (N : ℝ) := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ (N : ℝ) ^ δ :=
    htend.eventually (Filter.eventually_ge_atTop 3)
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ N :=
    Filter.eventually_ge_atTop 16
  have hresult : ∀ᶠ N : ℕ in Filter.atTop,
      |buchstabZSmallDistanceSum δ N -
          Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
            Real.log (Real.log N)| ≤
        buchstabSecondErrorConstant δ * (N : ℝ) := by
    filter_upwards [hpow, hlarge] with N hpowN hN
    exact abs_buchstabZSmallDistanceSum_sub_main_le hδ0 hδ hN hpowN
  exact Filter.eventually_atTop.mp hresult

/-! ## Transition-range estimates -/

/-- Literal transition range `N^δ < d ≤ N/2` from the final two displays of
`lem:buchstab-summation`. -/
noncomputable def buchstabTransitionWindow (δ : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (N / 2)).filter (fun d ↦ (N : ℝ) ^ δ < (d : ℝ))

/-- The third finite sum in `lem:buchstab-summation`. -/
noncomputable def buchstabTransitionSum (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabTransitionWindow δ N,
    (N : ℝ) / ((d : ℝ) * Real.log d)

/-- The fourth finite sum in `lem:buchstab-summation`. -/
noncomputable def buchstabZTransitionSum (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ buchstabTransitionWindow δ N,
    (N : ℝ) / ((d : ℝ) * Real.log (buchstabZ d))

/-- The transition interval is an ordinary integer interval beginning just
above the real-power cutoff. -/
lemma buchstabTransitionWindow_eq_Icc_floor_add_one
    {δ : ℝ} {N : ℕ} :
    buchstabTransitionWindow δ N =
      Finset.Icc (max 3 (⌊(N : ℝ) ^ δ⌋₊ + 1)) (N / 2) := by
  have hpowNonneg : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (by positivity) _
  ext d
  simp only [buchstabTransitionWindow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd3, hdHalf⟩, hdPow⟩
    have hfloor : ⌊(N : ℝ) ^ δ⌋₊ < d :=
      (Nat.floor_lt hpowNonneg).mpr hdPow
    exact ⟨max_le hd3 (by omega), hdHalf⟩
  · rintro ⟨hdLower, hdHalf⟩
    have hd3 : 3 ≤ d := (le_max_left 3 _).trans hdLower
    have hfloor : ⌊(N : ℝ) ^ δ⌋₊ < d := by
      have := (le_max_right 3 (⌊(N : ℝ) ^ δ⌋₊ + 1)).trans hdLower
      omega
    have hdPow : (N : ℝ) ^ δ < (d : ℝ) :=
      (Nat.floor_lt hpowNonneg).mp hfloor
    exact ⟨⟨hd3, hdHalf⟩, hdPow⟩

/-- `1/(x log x)` is positive on the transition range. -/
lemma buchstabInvMulLog_nonneg_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    0 ≤ buchstabInvMulLog x := by
  unfold buchstabInvMulLog
  exact one_div_nonneg.mpr (mul_nonneg (by linarith)
    (Real.log_pos (by linarith)).le)

/-- Integral-test upper bound on a finite logarithmic-harmonic interval. -/
lemma sum_buchstabInvMulLog_Icc_le_loglog_sub
    {A B : ℕ} (hA : 4 ≤ A) (hAB : A ≤ B) :
    (∑ d ∈ Finset.Icc A B, buchstabInvMulLog d) ≤
      Real.log (Real.log B) -
        Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := by
  have hA1 : 3 ≤ A - 1 := by omega
  have hA1B : A - 1 ≤ B := by omega
  have hanti : AntitoneOn buchstabInvMulLog
      (Set.Icc ((A - 1 : ℕ) : ℝ) (B : ℝ)) :=
    buchstabInvMulLog_antitone.mono (by
      intro x hx
      exact Set.mem_Ici.mpr (by
        have : (3 : ℝ) ≤ (A - 1 : ℕ) := by exact_mod_cast hA1
        linarith [hx.1]))
  have hsum := hanti.sum_le_integral_Ico hA1B
  have hint :
      ∫ x in ((A - 1 : ℕ) : ℝ)..(B : ℝ), buchstabInvMulLog x =
        Real.log (Real.log B) -
          Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := by
    simpa only [buchstabInvMulLog, one_div, div_eq_mul_inv,
      mul_inv_rev, mul_comm, one_mul] using
      integral_inv_div_log
        (a := ((A - 1 : ℕ) : ℝ)) (b := (B : ℝ))
        (by exact_mod_cast (show 1 < A - 1 by omega))
        (by exact_mod_cast (show 1 < B by omega))
  rw [hint] at hsum
  have hdecomp : Finset.Icc A B =
      (Finset.Ico (A - 1) B).image (fun d ↦ d + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro hd
      exact ⟨d - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hdecomp, Finset.sum_image]
  · simpa only [Nat.cast_add, Nat.cast_one] using hsum
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

/-- Exact integer lower endpoint of the transition range. -/
noncomputable def buchstabTransitionStart (δ : ℝ) (N : ℕ) : ℕ :=
  max 3 (⌊(N : ℝ) ^ δ⌋₊ + 1)

lemma buchstabTransitionWindow_eq_Icc_start (δ : ℝ) (N : ℕ) :
    buchstabTransitionWindow δ N =
      Finset.Icc (buchstabTransitionStart δ N) (N / 2) := by
  exact buchstabTransitionWindow_eq_Icc_floor_add_one

lemma fourth_power_le_nat_of_transitionStart
    {δ : ℝ} {N : ℕ} (hδ : δ ≤ 1 / 4)
    (hN : 16 ≤ N) :
    (buchstabTransitionStart δ N - 1) ^ 4 ≤ N := by
  let D : ℕ := ⌊(N : ℝ) ^ δ⌋₊
  have hbase : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hδle : δ ≤ (1 / 4 : ℝ) := hδ
  have hpowLeRoot : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hδle
  have hDlePow : (D : ℝ) ≤ (N : ℝ) ^ δ :=
    Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hDleRoot : (D : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hDlePow.trans hpowLeRoot
  have hpowR : (D : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hDleRoot 4
  have hrootPow : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (N : ℝ))
        (n := 4) (by positivity) (by norm_num)
  rw [hrootPow] at hpowR
  have hDNat : D ^ 4 ≤ N := by exact_mod_cast hpowR
  unfold buchstabTransitionStart
  change (max 3 (D + 1) - 1) ^ 4 ≤ N
  by_cases hD : D ≤ 1
  · have : max 3 (D + 1) = 3 := by omega
    rw [this]
    norm_num
    exact hN
  · have : max 3 (D + 1) = D + 1 := by omega
    rw [this]
    simpa using hDNat

lemma loglog_halfN_le_loglog_N {N : ℕ} (hN : 4 ≤ N) :
    Real.log (Real.log (N / 2 : ℕ)) ≤ Real.log (Real.log (N : ℝ)) := by
  have hhalf2 : 2 ≤ N / 2 := by omega
  have hhalfPos : (0 : ℝ) < (N / 2 : ℕ) := by positivity
  have hhalfLe : (N / 2 : ℕ) ≤ N := Nat.div_le_self N 2
  have hlogHalfPos : 0 < Real.log (N / 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N / 2 by omega))
  have hlogLe : Real.log (N / 2 : ℕ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hhalfPos (by exact_mod_cast hhalfLe)
  exact Real.log_le_log hlogHalfPos hlogLe

/-- The natural floor of a real number at least four is at least half of it. -/
lemma half_le_natFloor {y : ℝ} (hy : 4 ≤ y) :
    y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  have hyFloor : y < (⌊y⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one y
  linarith

/-- The logarithm of the exact transition start retains half of the expected
`δ log N` lower bound once `N^δ ≥ 4`. -/
lemma half_delta_mul_log_le_log_transitionStart_sub_one
    {δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ δ) :
    δ * Real.log (N : ℝ) / 2 ≤
      Real.log (buchstabTransitionStart δ N - 1 : ℕ) := by
  let y : ℝ := (N : ℝ) ^ δ
  let D : ℕ := ⌊y⌋₊
  have hy : 4 ≤ y := hpow
  have hD4 : 4 ≤ D := Nat.le_floor (by exact_mod_cast hy)
  have hstart : buchstabTransitionStart δ N = D + 1 := by
    unfold buchstabTransitionStart
    change max 3 (D + 1) = D + 1
    exact max_eq_right (by omega)
  have hhalf : y / 2 ≤ (D : ℝ) := half_le_natFloor hy
  have hDpos : (0 : ℝ) < D := by positivity
  have hyPos : 0 < y := by linarith
  have hlogHalf : Real.log (y / 2) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (div_pos hyPos (by norm_num)) hhalf
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogY : Real.log y = δ * Real.log (N : ℝ) := by
    dsimp [y]
    exact Real.log_rpow (by positivity) δ
  have hlogFour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlargeLog : 2 * Real.log 2 ≤ δ * Real.log (N : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hy
    rw [hlogFour, hlogY] at h
    exact h
  rw [hstart]
  norm_num only [Nat.add_sub_cancel]
  have hlogHalfEq :
      Real.log (y / 2) =
        δ * Real.log (N : ℝ) - Real.log 2 := by
    rw [Real.log_div hyPos.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogY]
  rw [hlogHalfEq] at hlogHalf
  linarith

/-- The logarithmic-harmonic mass of the transition window is bounded by
the fixed-`δ` constant `log(2/δ)`. -/
theorem transition_logDensitySum_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hN : 4 ≤ N) (hpow : 4 ≤ (N : ℝ) ^ δ) :
    (∑ d ∈ buchstabTransitionWindow δ N,
      buchstabInvMulLog d) ≤ Real.log (2 / δ) := by
  let A := buchstabTransitionStart δ N
  let B := N / 2
  rw [buchstabTransitionWindow_eq_Icc_start]
  change (∑ d ∈ Finset.Icc A B, buchstabInvMulLog d) ≤ _
  by_cases hAB : A ≤ B
  · have hA : 4 ≤ A := by
      unfold A buchstabTransitionStart
      have hfloorFour : (4 : ℕ) ≤ ⌊(N : ℝ) ^ δ⌋₊ :=
        Nat.le_floor (by exact_mod_cast hpow)
      omega
    have hsum := sum_buchstabInvMulLog_Icc_le_loglog_sub hA hAB
    have htop := loglog_halfN_le_loglog_N (show 4 ≤ N by omega)
    have hbottom := half_delta_mul_log_le_log_transitionStart_sub_one
      (show 2 ≤ N by omega) hpow
    change δ * Real.log (N : ℝ) / 2 ≤
      Real.log (A - 1 : ℕ) at hbottom
    have hlogNpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogBottomPos : 0 < Real.log (A - 1 : ℕ) := by
      have : 2 ≤ A - 1 := by omega
      exact Real.log_pos (by exact_mod_cast (show 1 < A - 1 by omega))
    have hdeltaHalfPos : 0 < δ * Real.log (N : ℝ) / 2 := by positivity
    have hloglogBottom :
        Real.log (δ * Real.log (N : ℝ) / 2) ≤
          Real.log (Real.log (A - 1 : ℕ)) :=
      Real.log_le_log hdeltaHalfPos hbottom
    have hlogDeltaHalf :
        Real.log (δ * Real.log (N : ℝ) / 2) =
          Real.log δ + Real.log (Real.log (N : ℝ)) - Real.log 2 := by
      rw [Real.log_div (mul_ne_zero hδ0.ne' hlogNpos.ne')
          (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_mul hδ0.ne' hlogNpos.ne']
    have hconstant : Real.log (2 / δ) = Real.log 2 - Real.log δ := by
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hδ0.ne']
    calc
      (∑ d ∈ Finset.Icc A B, buchstabInvMulLog d) ≤
          Real.log (Real.log B) -
            Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := hsum
      _ ≤ Real.log (Real.log N) -
          Real.log (δ * Real.log (N : ℝ) / 2) :=
        sub_le_sub htop hloglogBottom
      _ = Real.log (2 / δ) := by
        rw [hlogDeltaHalf, hconstant]
        ring
  · have hempty : Finset.Icc A B = ∅ :=
      Finset.Icc_eq_empty (by omega : ¬ A ≤ B)
    rw [hempty]
    simp only [Finset.sum_empty]
    exact Real.log_nonneg (by
      rw [one_le_div hδ0]
      linarith)

theorem buchstabTransitionSum_nonneg (δ : ℝ) (N : ℕ) :
    0 ≤ buchstabTransitionSum δ N := by
  unfold buchstabTransitionSum
  apply Finset.sum_nonneg
  intro d hd
  have hdIcc : d ∈ Finset.Icc 3 (N / 2) := (Finset.mem_filter.mp hd).1
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  exact div_nonneg (by positivity)
    (mul_nonneg (by positivity)
      (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).le)

lemma buchstabTransitionSum_eq_mul_density (δ : ℝ) (N : ℕ) :
    buchstabTransitionSum δ N =
      (N : ℝ) *
        ∑ d ∈ buchstabTransitionWindow δ N, buchstabInvMulLog d := by
  unfold buchstabTransitionSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  unfold buchstabInvMulLog
  ring

/-- Constant-explicit finite version of the third display in
`lem:buchstab-summation`. -/
theorem buchstabTransitionSum_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hN : 4 ≤ N) (hpow : 4 ≤ (N : ℝ) ^ δ) :
    buchstabTransitionSum δ N ≤
      Real.log (2 / δ) * (N : ℝ) := by
  rw [buchstabTransitionSum_eq_mul_density]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (transition_logDensitySum_le hδ0 hδ hN hpow) (by positivity)

/-- Paper-facing `O_δ(N)` semantics for the third transition display. -/
theorem buchstabTransitionSum_eventually_linearBound
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |buchstabTransitionSum δ N| ≤
        Real.log (2 / δ) * (N : ℝ) := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ (N : ℝ) ^ δ :=
    htend.eventually (Filter.eventually_ge_atTop 4)
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N :=
    Filter.eventually_ge_atTop 4
  have hresult : ∀ᶠ N : ℕ in Filter.atTop,
      |buchstabTransitionSum δ N| ≤
        Real.log (2 / δ) * (N : ℝ) := by
    filter_upwards [hpow, hlarge] with N hpowN hN
    rw [abs_of_nonneg (buchstabTransitionSum_nonneg δ N)]
    exact buchstabTransitionSum_le hδ0 hδ.le hN hpowN
  exact Filter.eventually_atTop.mp hresult

lemma buchstabZTransitionDensityTerm_eq
    {d : ℕ} (hd : 16 ≤ d) :
    1 / ((d : ℝ) * Real.log (buchstabZ d)) =
      buchstabInvMulLog d +
        (1 / (d : ℝ)) * buchstabZDensityDifference d := by
  unfold buchstabInvMulLog buchstabZDensityDifference
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hlogd : Real.log (d : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).ne'
  have hlogz : Real.log (buchstabZ d) ≠ 0 :=
    (log_buchstabZ_pos hd).ne'
  field_simp [hd0, hlogd, hlogz]
  ring

/-- The perturbed transition density has the same fixed-`δ` bounded mass,
up to the already constructed global perturbation constant. -/
theorem transition_zLogDensitySum_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hN : 4 ≤ N) (hpow : 16 ≤ (N : ℝ) ^ δ) :
    (∑ d ∈ buchstabTransitionWindow δ N,
      1 / ((d : ℝ) * Real.log (buchstabZ d))) ≤
        Real.log (2 / δ) + buchstabZPerturbationConstant := by
  have hbase :
      (∑ d ∈ buchstabTransitionWindow δ N,
        buchstabInvMulLog d) ≤ Real.log (2 / δ) :=
    transition_logDensitySum_le hδ0 hδ hN (by linarith)
  have hd16 : ∀ d ∈ buchstabTransitionWindow δ N, 16 ≤ d := by
    intro d hd
    have hdPow := (Finset.mem_filter.mp hd).2
    exact_mod_cast (hpow.trans_lt hdPow).le
  have hpert :
      (∑ d ∈ buchstabTransitionWindow δ N,
        (1 / (d : ℝ)) * buchstabZDensityDifference d) ≤
          buchstabZPerturbationConstant :=
    finite_buchstabZWeightedDifference_le_constant _ hd16
  calc
    (∑ d ∈ buchstabTransitionWindow δ N,
      1 / ((d : ℝ) * Real.log (buchstabZ d))) =
        (∑ d ∈ buchstabTransitionWindow δ N, buchstabInvMulLog d) +
        ∑ d ∈ buchstabTransitionWindow δ N,
          (1 / (d : ℝ)) * buchstabZDensityDifference d := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      exact buchstabZTransitionDensityTerm_eq (hd16 d hd)
    _ ≤ Real.log (2 / δ) + buchstabZPerturbationConstant :=
      add_le_add hbase hpert

theorem buchstabZTransitionSum_nonneg
    {δ : ℝ} {N : ℕ} (hpow : 16 ≤ (N : ℝ) ^ δ) :
    0 ≤ buchstabZTransitionSum δ N := by
  unfold buchstabZTransitionSum
  apply Finset.sum_nonneg
  intro d hd
  have hdPow := (Finset.mem_filter.mp hd).2
  have hd16 : 16 ≤ d := by exact_mod_cast (hpow.trans_lt hdPow).le
  exact div_nonneg (by positivity)
    (mul_nonneg (by positivity) (log_buchstabZ_pos hd16).le)

lemma buchstabZTransitionSum_eq_mul_density (δ : ℝ) (N : ℕ) :
    buchstabZTransitionSum δ N =
      (N : ℝ) *
        ∑ d ∈ buchstabTransitionWindow δ N,
          1 / ((d : ℝ) * Real.log (buchstabZ d)) := by
  unfold buchstabZTransitionSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Constant-explicit finite version of the fourth display in
`lem:buchstab-summation`. -/
theorem buchstabZTransitionSum_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hN : 4 ≤ N) (hpow : 16 ≤ (N : ℝ) ^ δ) :
    buchstabZTransitionSum δ N ≤
      (Real.log (2 / δ) + buchstabZPerturbationConstant) * (N : ℝ) := by
  rw [buchstabZTransitionSum_eq_mul_density, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (transition_zLogDensitySum_le hδ0 hδ hN hpow) (by positivity)

/-- Paper-facing `O_δ(N)` semantics for the fourth transition display. -/
theorem buchstabZTransitionSum_eventually_linearBound
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |buchstabZTransitionSum δ N| ≤
        (Real.log (2 / δ) + buchstabZPerturbationConstant) * (N : ℝ) := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ (N : ℝ) ^ δ :=
    htend.eventually (Filter.eventually_ge_atTop 16)
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N :=
    Filter.eventually_ge_atTop 4
  have hresult : ∀ᶠ N : ℕ in Filter.atTop,
      |buchstabZTransitionSum δ N| ≤
        (Real.log (2 / δ) + buchstabZPerturbationConstant) * (N : ℝ) := by
    filter_upwards [hpow, hlarge] with N hpowN hN
    rw [abs_of_nonneg (buchstabZTransitionSum_nonneg hpowN)]
    exact buchstabZTransitionSum_le hδ0 hδ.le hN hpowN
  exact Filter.eventually_atTop.mp hresult

end

end ErdosAverageCertificates
