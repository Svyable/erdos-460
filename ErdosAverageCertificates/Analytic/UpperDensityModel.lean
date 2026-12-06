module
public import ErdosAverageCertificates.Main.UpperMean
public import ErdosAverageCertificates.Analytic.BuchstabSummation
public import ErdosAverageCertificates.Analytic.RoughAsymptotic
public import ErdosAverageCertificates.Analytic.AggregateRoughSieve
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Tactic

@[expose] public section


/-!
# The moving upper density model

This module compares the exact prime-product density at the paper's moving
cutoff `r / (2 log r)` with its logarithmic model, proves the required
multiscale rough-count comparison, and completes `prop:upper` unconditionally.
-/

open scoped BigOperators Topology
open Filter

namespace ErdosAverageCertificates

noncomputable section

/-- The elementary reciprocal-log density at the literal moving cutoff. -/
noncomputable def upperReciprocalLogDensity (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 16 N,
    1 / ((r : ℝ) * Real.log (dualCutoff r))

/-- The part of the reciprocal-log density above `N / 2`. -/
def upperHighDistanceWindow (N : ℕ) : Finset ℕ :=
  (Finset.Ico 16 N).filter (fun r ↦ N / 2 < r)

/-- Reciprocal-logarithmic density carried by the final half of the distance
interval. -/
noncomputable def upperHighLogDensity (N : ℕ) : ℝ :=
  ∑ r ∈ upperHighDistanceWindow N,
    1 / ((r : ℝ) * Real.log (dualCutoff r))

/-- The part of the full density not contained in the small power window. -/
noncomputable def upperRemainingLogDensity (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 16 N \ buchstabZSmallDistanceWindow δ N,
    1 / ((r : ℝ) * Real.log (dualCutoff r))

lemma upperMovingDensityTerm_nonneg {r : ℕ} (hr : 16 ≤ r) :
    0 ≤ 1 / ((r : ℝ) * Real.log (dualCutoff r)) := by
  exact one_div_nonneg.mpr <| mul_nonneg (by positivity) (dualLog_pos hr).le

/-- The final half of the interval has uniformly bounded logarithmic mass. -/
theorem upperHighLogDensity_le {N : ℕ} (hN : 32 ≤ N) :
    upperHighLogDensity N ≤ 2 / Real.log (4 / 3 : ℝ) := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by positivity
  have hcardNat :
      (upperHighDistanceWindow N).card ≤ N := by
    unfold upperHighDistanceWindow
    calc
      ((Finset.Ico 16 N).filter (fun r ↦ N / 2 < r)).card ≤
          (Finset.Ico 16 N).card := Finset.card_filter_le _ _
      _ ≤ N := by simp
  have hcard :
      ((upperHighDistanceWindow N).card : ℝ) ≤ N := by
    exact_mod_cast hcardNat
  unfold upperHighLogDensity
  calc
    (∑ r ∈ upperHighDistanceWindow N,
        1 / ((r : ℝ) * Real.log (dualCutoff r))) ≤
      ∑ _r ∈ upperHighDistanceWindow N,
        2 / ((N : ℝ) * Real.log (4 / 3 : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      change r ∈ (Finset.Ico 16 N).filter (fun r ↦ N / 2 < r) at hr
      have hr' := Finset.mem_filter.mp hr
      have hr16 := (Finset.mem_Ico.mp hr'.1).1
      have hNr : N < 2 * r := by omega
      have hNrR : (N : ℝ) < 2 * (r : ℝ) := by exact_mod_cast hNr
      have hlogz : Real.log (4 / 3 : ℝ) ≤ Real.log (dualCutoff r) := by
        simpa [dualCutoff, buchstabZ] using
          log_four_thirds_le_log_buchstabZ hr16
      have hden0 : 0 < (r : ℝ) * Real.log (dualCutoff r) :=
        mul_pos (by positivity) (dualLog_pos hr16)
      have hdenN0 : 0 < (N : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_pos hNpos hlog43
      have hhalfDen :
          (N : ℝ) * Real.log (4 / 3 : ℝ) / 2 ≤
            (r : ℝ) * Real.log (dualCutoff r) := by
        have hm :
            (N : ℝ) * Real.log (4 / 3 : ℝ) ≤
              (2 * (r : ℝ)) * Real.log (dualCutoff r) :=
          (mul_le_mul_of_nonneg_right hNrR.le hlog43.le).trans
            (mul_le_mul_of_nonneg_left hlogz (by positivity))
        nlinarith
      rw [div_eq_mul_inv, show (2 : ℝ) /
          ((N : ℝ) * Real.log (4 / 3 : ℝ)) =
        2 * (((N : ℝ) * Real.log (4 / 3 : ℝ))⁻¹) by rfl]
      rw [one_mul]
      calc
        ((r : ℝ) * Real.log (dualCutoff r))⁻¹ ≤
            ((N : ℝ) * Real.log (4 / 3 : ℝ) / 2)⁻¹ :=
          (inv_le_inv₀ hden0 (by positivity)).2 hhalfDen
        _ = 2 * (((N : ℝ) * Real.log (4 / 3 : ℝ))⁻¹) := by
          field_simp
    _ = ((upperHighDistanceWindow N).card : ℝ) *
        (2 / ((N : ℝ) * Real.log (4 / 3 : ℝ))) := by simp
    _ ≤ (N : ℝ) * (2 / ((N : ℝ) * Real.log (4 / 3 : ℝ))) := by
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 / Real.log (4 / 3 : ℝ) := by field_simp

theorem buchstabZSmallDistanceWindow_subset_upperFull
    {δ : ℝ} {N : ℕ} (hδ : δ < 1) (hN : 2 ≤ N) :
    buchstabZSmallDistanceWindow δ N ⊆ Finset.Ico 16 N := by
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  have hdIcc := Finset.mem_Icc.mp hd'.1
  have hbase : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpow : (N : ℝ) ^ δ < (N : ℝ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hbase hδ
  exact Finset.mem_Ico.mpr ⟨hdIcc.1, by
    exact_mod_cast hd'.2.trans_lt hpow⟩

/-- Exact small-window/remainder decomposition of the full moving density. -/
theorem upperReciprocalLogDensity_eq_small_add_remaining
    {δ : ℝ} {N : ℕ} (hδ : δ < 1) (hN : 2 ≤ N) :
    upperReciprocalLogDensity N =
      (∑ r ∈ buchstabZSmallDistanceWindow δ N,
        1 / ((r : ℝ) * Real.log (dualCutoff r))) +
      upperRemainingLogDensity δ N := by
  have hsub := buchstabZSmallDistanceWindow_subset_upperFull hδ hN
  have hsplit := Finset.sum_sdiff hsub
    (f := fun r : ℕ ↦ 1 / ((r : ℝ) * Real.log (dualCutoff r)))
  unfold upperReciprocalLogDensity upperRemainingLogDensity
  linarith

/-- Outside the small power window, the density is covered by the transition
range and the final half-interval, both of bounded mass. -/
theorem upperRemainingLogDensity_le
    {δ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hN : 32 ≤ N) (hpow : 16 ≤ (N : ℝ) ^ δ) :
    upperRemainingLogDensity δ N ≤
      Real.log (2 / δ) + buchstabZPerturbationConstant +
        2 / Real.log (4 / 3 : ℝ) := by
  let R := Finset.Ico 16 N \ buchstabZSmallDistanceWindow δ N
  let T := buchstabTransitionWindow δ N
  let H := upperHighDistanceWindow N
  have hsubset : R ⊆ T ∪ H := by
    intro d hd
    have hd' := Finset.mem_sdiff.mp hd
    have hdIco := Finset.mem_Ico.mp hd'.1
    by_cases hdHalf : d ≤ N / 2
    · have hdPow : (N : ℝ) ^ δ < (d : ℝ) := by
        by_contra hnot
        apply hd'.2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨hdIco.1, hdIco.2.le⟩, le_of_not_gt hnot⟩
      exact Finset.mem_union_left H <| Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hdHalf⟩, hdPow⟩
    · exact Finset.mem_union_right T <| by
        unfold H upperHighDistanceWindow
        exact Finset.mem_filter.mpr ⟨hd'.1, by omega⟩
  have hdisj : Disjoint T H := by
    rw [Finset.disjoint_left]
    intro d hdT hdH
    have hdT' := Finset.mem_filter.mp hdT
    have hdH' : d ∈ (Finset.Ico 16 N).filter (fun r ↦ N / 2 < r) := by
      simpa [H, upperHighDistanceWindow] using hdH
    exact (not_lt_of_ge (Finset.mem_Icc.mp hdT'.1).2)
      (Finset.mem_filter.mp hdH').2
  have hnonneg : ∀ d ∈ T ∪ H, d ∉ R →
      0 ≤ 1 / ((d : ℝ) * Real.log (dualCutoff d)) := by
    intro d hd _
    rw [Finset.mem_union] at hd
    rcases hd with hdT | hdH
    · have hdT' := Finset.mem_filter.mp hdT
      have hdPow := hdT'.2
      have hd16 : 16 ≤ d := by
        have hdPow16 : (16 : ℝ) ≤ d := hpow.trans hdPow.le
        exact_mod_cast hdPow16
      exact upperMovingDensityTerm_nonneg hd16
    · have hdH' : d ∈ (Finset.Ico 16 N).filter (fun r ↦ N / 2 < r) := by
        simpa [H, upperHighDistanceWindow] using hdH
      exact upperMovingDensityTerm_nonneg (Finset.mem_Ico.mp
        (Finset.mem_filter.mp hdH').1).1
  have htransition :
      (∑ d ∈ T, 1 / ((d : ℝ) * Real.log (dualCutoff d))) ≤
        Real.log (2 / δ) + buchstabZPerturbationConstant := by
    simpa [T, dualCutoff, buchstabZ] using
      transition_zLogDensitySum_le hδ0 hδ (by omega) hpow
  have hhigh :
      (∑ d ∈ H, 1 / ((d : ℝ) * Real.log (dualCutoff d))) ≤
        2 / Real.log (4 / 3 : ℝ) := by
    simpa [H, upperHighLogDensity] using upperHighLogDensity_le hN
  unfold upperRemainingLogDensity
  change (∑ d ∈ R, 1 / ((d : ℝ) * Real.log (dualCutoff d))) ≤ _
  calc
    (∑ d ∈ R, 1 / ((d : ℝ) * Real.log (dualCutoff d))) ≤
        ∑ d ∈ T ∪ H, 1 / ((d : ℝ) * Real.log (dualCutoff d)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
    _ = (∑ d ∈ T, 1 / ((d : ℝ) * Real.log (dualCutoff d))) +
        ∑ d ∈ H, 1 / ((d : ℝ) * Real.log (dualCutoff d)) := by
      rw [Finset.sum_union hdisj]
    _ ≤ (Real.log (2 / δ) + buchstabZPerturbationConstant) +
        2 / Real.log (4 / 3 : ℝ) := add_le_add htransition hhigh
    _ = _ := by ring

theorem upperRemainingLogDensity_nonneg
    {δ : ℝ} {N : ℕ} :
    0 ≤ upperRemainingLogDensity δ N := by
  unfold upperRemainingLogDensity
  apply Finset.sum_nonneg
  intro r hr
  exact upperMovingDensityTerm_nonneg
    (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hr).1).1

/-- A concrete bound for the full reciprocal-log density. -/
noncomputable def upperReciprocalLogErrorConstant : ℝ :=
  buchstabZDensityErrorConstant (1 / 8) +
    Real.log 16 + buchstabZPerturbationConstant +
      2 / Real.log (4 / 3 : ℝ)

theorem upperReciprocalLogErrorConstant_nonneg :
    0 ≤ upperReciprocalLogErrorConstant := by
  unfold upperReciprocalLogErrorConstant
  have hlog16 : 0 ≤ Real.log (16 : ℝ) := Real.log_nonneg (by norm_num)
  have hdiv : 0 ≤ 2 / Real.log (4 / 3 : ℝ) := by positivity
  exact add_nonneg
    (add_nonneg
      (add_nonneg (buchstabZDensityErrorConstant_nonneg _) hlog16)
      buchstabZPerturbationConstant_nonneg)
    hdiv

/-- The literal moving reciprocal-log density equals `log log N` up to an
explicit absolute constant. -/
theorem abs_upperReciprocalLogDensity_sub_loglog_le
    {N : ℕ} (hN : 32 ≤ N)
    (hpow : 16 ≤ (N : ℝ) ^ (1 / 8 : ℝ)) :
    |upperReciprocalLogDensity N - Real.log (Real.log (N : ℝ))| ≤
      upperReciprocalLogErrorConstant := by
  let S : ℝ :=
    ∑ r ∈ buchstabZSmallDistanceWindow (1 / 8) N,
      1 / ((r : ℝ) * Real.log (dualCutoff r))
  let R : ℝ := upperRemainingLogDensity (1 / 8) N
  let L : ℝ := Real.log (Real.log (N : ℝ))
  have hsplit := upperReciprocalLogDensity_eq_small_add_remaining
    (N := N) (δ := (1 / 8 : ℝ)) (by norm_num) (by omega)
  have hsmall : |S - L| ≤ buchstabZDensityErrorConstant (1 / 8) := by
    dsimp [S, L]
    simpa [dualCutoff, buchstabZ] using
      abs_buchstabZLogDensitySum_sub_loglog_le
        (N := N) (δ := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
          (by omega) (by linarith)
  have hrem : R ≤ Real.log 16 + buchstabZPerturbationConstant +
      2 / Real.log (4 / 3 : ℝ) := by
    dsimp [R]
    convert upperRemainingLogDensity_le
      (N := N) (δ := (1 / 8 : ℝ)) (by norm_num) (by norm_num) hN hpow using 1
    norm_num
  have hrem0 : 0 ≤ R := by
    dsimp [R]
    exact upperRemainingLogDensity_nonneg
  rw [hsplit]
  change |S + R - L| ≤ upperReciprocalLogErrorConstant
  rw [show S + R - L = (S - L) + R by ring]
  calc
    |(S - L) + R| ≤ |S - L| + |R| := abs_add_le _ _
    _ = |S - L| + R := by rw [abs_of_nonneg hrem0]
    _ ≤ buchstabZDensityErrorConstant (1 / 8) +
        (Real.log 16 + buchstabZPerturbationConstant +
          2 / Real.log (4 / 3 : ℝ)) := add_le_add hsmall hrem
    _ = upperReciprocalLogErrorConstant := by
      unfold upperReciprocalLogErrorConstant
      ring

theorem eventually_abs_upperReciprocalLogDensity_sub_loglog_le :
    ∀ᶠ N : ℕ in atTop,
      |upperReciprocalLogDensity N - Real.log (Real.log (N : ℝ))| ≤
        upperReciprocalLogErrorConstant := by
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 8 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop
  have hpow := htend.eventually (eventually_ge_atTop 16)
  filter_upwards [hpow, eventually_ge_atTop 32] with N hpowN hN
  exact abs_upperReciprocalLogDensity_sub_loglog_le hN hpowN

/-! ## Comparison with the exact Mertens product -/

lemma abs_exp_sub_one_le_exp_abs_mul (x : ℝ) :
    |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have hm := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x)
      (Real.exp_pos x).le
    rw [mul_sub, mul_one, ← Real.exp_add] at hm
    norm_num at hm
    nlinarith
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx', abs_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx'.le)), neg_sub]
    have hbasic : 1 - Real.exp x ≤ -x := by
      linarith [Real.add_one_le_exp x]
    have hexpOne : 1 ≤ Real.exp (-x) :=
      Real.one_le_exp (neg_nonneg.mpr hx'.le)
    calc
      1 - Real.exp x ≤ -x := hbasic
      _ = 1 * (-x) := by ring
      _ ≤ Real.exp (-x) * (-x) :=
        mul_le_mul_of_nonneg_right hexpOne (by linarith)

/-- Absolute coefficient in the moving-cutoff third-Mertens error. -/
noncomputable def upperMertensTermErrorConstant : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) *
    Real.exp (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
      thirdMertensErrorConstant

theorem upperMertensTermErrorConstant_nonneg :
    0 ≤ upperMertensTermErrorConstant := by
  unfold upperMertensTermErrorConstant
  exact mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    thirdMertensErrorConstant_nonneg

/-- Pointwise third-Mertens error at the literal moving cutoff. -/
theorem dualPrimeProduct_term_error {r : ℕ} (hr : 16 ≤ r) :
    |dualPrimeProduct r / (r : ℝ) -
        Real.exp (-Real.eulerMascheroniConstant) /
          ((r : ℝ) * Real.log (dualCutoff r))| ≤
      upperMertensTermErrorConstant /
        ((r : ℝ) * (Real.log (dualCutoff r)) ^ 2) := by
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  let E : ℝ := Mertens.E₃ (dualCutoff r)
  let Z : ℝ := Real.log (dualCutoff r)
  have hZ : 0 < Z := by dsimp [Z]; exact dualLog_pos hr
  have hr0 : (0 : ℝ) < r := by positivity
  have hE : |E| ≤ thirdMertensErrorConstant / Z := by
    dsimp [E, Z]
    exact thirdMertensErrorConstant_spec (dualCutoff_ge_two hr)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlogLower : Real.log (4 / 3 : ℝ) ≤ Z := by
    dsimp [Z]
    simpa [dualCutoff, buchstabZ] using
      log_four_thirds_le_log_buchstabZ hr
  have hEglobal : |E| ≤
      thirdMertensErrorConstant / Real.log (4 / 3 : ℝ) :=
    hE.trans <| div_le_div_of_nonneg_left thirdMertensErrorConstant_nonneg
      hlog43 hlogLower
  have hexpAbs : Real.exp |E| ≤
      Real.exp (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr hEglobal
  have hexpError : |Real.exp E - 1| ≤
      Real.exp (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
        (thirdMertensErrorConstant / Z) := by
    calc
      |Real.exp E - 1| ≤ Real.exp |E| * |E| :=
        abs_exp_sub_one_le_exp_abs_mul E
      _ ≤ Real.exp (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
          (thirdMertensErrorConstant / Z) :=
        mul_le_mul hexpAbs hE (abs_nonneg E) (Real.exp_nonneg _)
  rw [dualPrimeProduct_eq_exp_error hr]
  change |(c * Real.exp E / Z) / (r : ℝ) - c / ((r : ℝ) * Z)| ≤ _
  have hid : (c * Real.exp E / Z) / (r : ℝ) - c / ((r : ℝ) * Z) =
      (c / ((r : ℝ) * Z)) * (Real.exp E - 1) := by
    field_simp [hZ.ne', hr0.ne']
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / ((r : ℝ) * Z))]
  unfold upperMertensTermErrorConstant
  change c / ((r : ℝ) * Z) * |Real.exp E - 1| ≤
    (c * Real.exp
        (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
      thirdMertensErrorConstant) / ((r : ℝ) * Z ^ 2)
  calc
    c / ((r : ℝ) * Z) * |Real.exp E - 1| ≤
        c / ((r : ℝ) * Z) *
          (Real.exp
              (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
            (thirdMertensErrorConstant / Z)) := by
      exact mul_le_mul_of_nonneg_left hexpError (by positivity)
    _ = (c * Real.exp
          (thirdMertensErrorConstant / Real.log (4 / 3 : ℝ)) *
        thirdMertensErrorConstant) / ((r : ℝ) * Z ^ 2) := by
      field_simp [hZ.ne', hr0.ne']

lemma movingLogSq_majorant {r : ℕ} (hr : 256 ≤ r) :
    1 / ((r : ℝ) * (Real.log (dualCutoff r)) ^ 2) ≤
      16 * invMulLogThreeHalves r := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hL : 1 ≤ Real.log (r : ℝ) :=
    one_le_log_nat_of_sixteen_le (by omega)
  have hZ : 0 < Real.log (dualCutoff r) := dualLog_pos (by omega)
  have hquarter := quarter_log_le_dualLog hr
  have hLpow : (Real.log (r : ℝ)) ^ (3 / 2 : ℝ) ≤
      (Real.log (r : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hsquare := sq_nonneg
    (Real.log (dualCutoff r) - Real.log (r : ℝ) / 4)
  have hsq : (Real.log (r : ℝ)) ^ 2 ≤
      16 * (Real.log (dualCutoff r)) ^ 2 := by
    nlinarith
  have hden :
      (r : ℝ) * (Real.log (r : ℝ)) ^ (3 / 2 : ℝ) ≤
        16 * ((r : ℝ) * (Real.log (dualCutoff r)) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (hLpow.trans hsq) hr0.le
    calc
      (r : ℝ) * (Real.log (r : ℝ)) ^ (3 / 2 : ℝ) ≤
          (r : ℝ) * (16 * (Real.log (dualCutoff r)) ^ 2) := hm
      _ = 16 * ((r : ℝ) * (Real.log (dualCutoff r)) ^ 2) := by ring
  unfold invMulLogThreeHalves
  have hdenLeft : 0 < (r : ℝ) * (Real.log (dualCutoff r)) ^ 2 := by
    positivity
  have hdenRight : 0 <
      (r : ℝ) * (Real.log (r : ℝ)) ^ (3 / 2 : ℝ) := by positivity
  rw [show 16 * (1 / ((r : ℝ) *
      (Real.log (r : ℝ)) ^ (3 / 2 : ℝ))) =
    16 / ((r : ℝ) * (Real.log (r : ℝ)) ^ (3 / 2 : ℝ)) by ring]
  exact (div_le_div_iff₀ hdenLeft hdenRight).2 (by simpa using hden)

/-- Nonnegative extension of the pointwise moving Mertens error. -/
noncomputable def upperMertensDensityError (r : ℕ) : ℝ :=
  if 16 ≤ r then
    |dualPrimeProduct r / (r : ℝ) -
      Real.exp (-Real.eulerMascheroniConstant) /
        ((r : ℝ) * Real.log (dualCutoff r))|
  else 0

theorem upperMertensDensityError_nonneg (r : ℕ) :
    0 ≤ upperMertensDensityError r := by
  unfold upperMertensDensityError
  split_ifs <;> positivity

theorem summable_upperMertensDensityError :
    Summable upperMertensDensityError := by
  apply (summable_invMulLogThreeHalves_nat.mul_left
    (16 * upperMertensTermErrorConstant)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 256] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (upperMertensDensityError_nonneg r)]
  unfold upperMertensDensityError
  rw [if_pos (by omega : 16 ≤ r)]
  calc
    |dualPrimeProduct r / (r : ℝ) -
        Real.exp (-Real.eulerMascheroniConstant) /
          ((r : ℝ) * Real.log (dualCutoff r))| ≤
      upperMertensTermErrorConstant /
        ((r : ℝ) * (Real.log (dualCutoff r)) ^ 2) :=
      dualPrimeProduct_term_error (by omega)
    _ ≤ upperMertensTermErrorConstant *
        (16 * invMulLogThreeHalves r) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_div] using movingLogSq_majorant hr)
        upperMertensTermErrorConstant_nonneg
    _ = 16 * upperMertensTermErrorConstant *
        invMulLogThreeHalves r := by ring

/-- A finite explicit constant controlling all moving Mertens errors. -/
noncomputable def upperMertensDensityErrorConstant : ℝ :=
  ∑' r : ℕ, upperMertensDensityError r

theorem upperMertensDensityErrorConstant_nonneg :
    0 ≤ upperMertensDensityErrorConstant :=
  tsum_nonneg upperMertensDensityError_nonneg

/-- The exact moving prime-product density differs from the elementary
reciprocal-log density by a uniformly bounded amount. -/
theorem abs_upperPrimeProductDensityModel_sub_reciprocal_le (N : ℕ) :
    |upperPrimeProductDensityModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogDensity N| ≤
      upperMertensDensityErrorConstant := by
  unfold upperPrimeProductDensityModel upperReciprocalLogDensity
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ Finset.Ico 16 N,
        (dualPrimeProduct r / (r : ℝ) -
          Real.exp (-Real.eulerMascheroniConstant) *
            (1 / ((r : ℝ) * Real.log (dualCutoff r))))| ≤
      ∑ r ∈ Finset.Ico 16 N,
        |dualPrimeProduct r / (r : ℝ) -
          Real.exp (-Real.eulerMascheroniConstant) *
            (1 / ((r : ℝ) * Real.log (dualCutoff r)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Ico 16 N, upperMertensDensityError r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr16 := (Finset.mem_Ico.mp hr).1
      simp only [upperMertensDensityError, if_pos hr16]
      congr 1
      ring
    _ ≤ upperMertensDensityErrorConstant := by
      unfold upperMertensDensityErrorConstant
      exact summable_upperMertensDensityError.sum_le_tsum _
        (fun r _hr ↦ upperMertensDensityError_nonneg r)

/-- The exact prime-product density has the paper's logarithmic main term. -/
noncomputable def upperPrimeDensityErrorConstant : ℝ :=
  upperMertensDensityErrorConstant +
    Real.exp (-Real.eulerMascheroniConstant) *
      upperReciprocalLogErrorConstant

theorem upperPrimeDensityErrorConstant_nonneg :
    0 ≤ upperPrimeDensityErrorConstant := by
  unfold upperPrimeDensityErrorConstant
  exact add_nonneg upperMertensDensityErrorConstant_nonneg
    (mul_nonneg (Real.exp_pos _).le upperReciprocalLogErrorConstant_nonneg)

theorem eventually_abs_upperPrimeProductDensityModel_sub_loglog_le :
    ∀ᶠ N : ℕ in atTop,
      |upperPrimeProductDensityModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))| ≤
        upperPrimeDensityErrorConstant := by
  filter_upwards [eventually_abs_upperReciprocalLogDensity_sub_loglog_le]
      with N hlog
  have hproduct := abs_upperPrimeProductDensityModel_sub_reciprocal_le N
  have hc : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) :=
    (Real.exp_pos _).le
  have hscaled :
      |Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogDensity N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))| ≤
        Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogErrorConstant := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hlog hc
  calc
    |upperPrimeProductDensityModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))| ≤
      |upperPrimeProductDensityModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogDensity N| +
      |Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogDensity N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))| := abs_sub_le _ _ _
    _ ≤ upperMertensDensityErrorConstant +
        Real.exp (-Real.eulerMascheroniConstant) *
          upperReciprocalLogErrorConstant := add_le_add hproduct hscaled
    _ = upperPrimeDensityErrorConstant := rfl

/-- The exact prime-product density multiplied by the ambient interval. -/
noncomputable def upperPrimeProductPartialMain (N : ℕ) : ℝ :=
  (N : ℝ) * upperPrimeProductDensityModel N

theorem upperPrimeProductPartialMain_hasLinearError :
    HasLinearError upperPrimeProductPartialMain erdosAverageMainTerm := by
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp eventually_abs_upperPrimeProductDensityModel_sub_loglog_le
  refine ⟨upperPrimeDensityErrorConstant,
    upperPrimeDensityErrorConstant_nonneg, N₀, fun N hN ↦ ?_⟩
  have hNR : (0 : ℝ) ≤ N := by positivity
  have hbound := hN₀ N hN
  unfold upperPrimeProductPartialMain erdosAverageMainTerm
  rw [show (N : ℝ) * upperPrimeProductDensityModel N -
      Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
        Real.log (Real.log (N : ℝ)) =
    (N : ℝ) * (upperPrimeProductDensityModel N -
      Real.exp (-Real.eulerMascheroniConstant) *
        Real.log (Real.log (N : ℝ))) by ring,
    abs_mul, abs_of_nonneg hNR]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound hNR

/-- The prime-product and telescoping moving models differ by linear error. -/
theorem upperPrimeProductPartialMain_hasLinearError_moving :
    HasLinearError upperPrimeProductPartialMain upperMovingMertensPartialMain :=
  upperPrimeProductPartialMain_hasLinearError.trans_main
    upperMovingMertensPartialMain_hasLinearError.symm

/-! ## Finite beta-sieve comparison at the moving cutoff -/

/-- The explicit relative beta-sieve coefficient used at the upper cutoff. -/
noncomputable def upperBetaRelativeError (beta : ℕ) : ℝ :=
  4 * dimensionTwoEulerConstant *
    (longBetaStopRatio beta (beta - 1)) ^ (beta - 1)

/-- The explicit CRT remainder at the moving natural cutoff. -/
noncomputable def upperBetaAdditiveError (r beta : ℕ) : ℝ :=
  ((dualCutoffNat r) ^ (2 * beta) : ℝ) *
    (1 + Real.log ((dualCutoffNat r) ^ (2 * beta) : ℕ))

private theorem dualPrimeProduct_nonneg (r : ℕ) :
    0 ≤ dualPrimeProduct r := by
  unfold dualPrimeProduct primeMertensProduct
  apply Finset.prod_nonneg
  intro p hp
  have hp' := (mem_primesUpTo.mp hp).1
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  exact sub_nonneg.mpr (by
    rw [div_le_one (by positivity : (0 : ℝ) < p)]
    exact_mod_cast hp'.one_le)

/-- Pointwise beta-sieve error for the exact rough count occurring in the
upper mean.  The three terms are the relative Rosser error, the explicit CRT
remainder, and the cost of replacing `N-r` by `N`. -/
theorem upperRoughCount_pointwise_beta_error
    {N r beta : ℕ} (hr : 16 ≤ r) (hbeta : 2 ≤ beta)
    (hcut : 2 ^ (2 * beta - 1) < dualCutoffNat r)
    (hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1) :
    |(1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
        (N : ℝ) * dualPrimeProduct r / (r : ℝ)| ≤
      (N : ℝ) * upperBetaRelativeError beta * dualPrimeProduct r /
          (r : ℝ) +
        upperBetaAdditiveError r beta / (r : ℝ) +
          dualPrimeProduct r := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hNsub : N - r ≤ N := Nat.sub_le N r
  have hfinite := roughCount_beta_geometric_bound
    (N - r) (dualCutoffNat r) beta hbeta hcut hratio
  have hV0 : 0 ≤ dualPrimeProduct r := dualPrimeProduct_nonneg r
  have hsplit :
      (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
          (N : ℝ) * dualPrimeProduct r / (r : ℝ) =
        ((roughCount (N - r) (dualCutoffNat r) : ℝ) -
            ((N - r : ℕ) : ℝ) * dualPrimeProduct r) / (r : ℝ) +
          ((((N - r : ℕ) : ℝ) - (N : ℝ)) *
            dualPrimeProduct r) / (r : ℝ) := by ring
  rw [hsplit]
  calc
    |_ + _| ≤
        |((roughCount (N - r) (dualCutoffNat r) : ℝ) -
            ((N - r : ℕ) : ℝ) * dualPrimeProduct r) / (r : ℝ)| +
          |((((N - r : ℕ) : ℝ) - (N : ℝ)) *
            dualPrimeProduct r) / (r : ℝ)| := abs_add_le _ _
    _ =
        |(roughCount (N - r) (dualCutoffNat r) : ℝ) -
            ((N - r : ℕ) : ℝ) * dualPrimeProduct r| / (r : ℝ) +
          |(((N - r : ℕ) : ℝ) - (N : ℝ)) *
            dualPrimeProduct r| / (r : ℝ) := by
      rw [abs_div, abs_div, abs_of_pos hr0]
    _ ≤ ((((N - r : ℕ) : ℝ) * upperBetaRelativeError beta *
              dualPrimeProduct r + upperBetaAdditiveError r beta) /
            (r : ℝ)) + dualPrimeProduct r := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hr0.le
        unfold dualPrimeProduct upperBetaRelativeError upperBetaAdditiveError
        simpa [mul_assoc] using hfinite
      · rw [abs_mul, abs_of_nonneg hV0]
        have hdiff : |(((N - r : ℕ) : ℝ) - (N : ℝ))| ≤ (r : ℝ) := by
          have hcast : (((N - r : ℕ) : ℝ) ≤ (N : ℝ)) := by
            exact_mod_cast hNsub
          rw [abs_of_nonpos (sub_nonpos.mpr hcast), neg_sub,
            ← Nat.cast_sub hNsub]
          exact_mod_cast (show N - (N - r) ≤ r by omega)
        rw [div_le_iff₀ hr0]
        calc
          |((N - r : ℕ) : ℝ) - (N : ℝ)| * dualPrimeProduct r ≤
              (r : ℝ) * dualPrimeProduct r :=
            mul_le_mul_of_nonneg_right hdiff hV0
          _ = dualPrimeProduct r * (r : ℝ) := by ring
    _ ≤ (N : ℝ) * upperBetaRelativeError beta * dualPrimeProduct r /
          (r : ℝ) + upperBetaAdditiveError r beta / (r : ℝ) +
            dualPrimeProduct r := by
      have hcastSub : (((N - r : ℕ) : ℝ) ≤ (N : ℝ)) := by
        exact_mod_cast hNsub
      have hrelativeNonneg : 0 ≤ upperBetaRelativeError beta := by
        unfold upperBetaRelativeError
        exact mul_nonneg
          (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
          (pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _)
      rw [add_div]
      gcongr

/-! ## Multiscale cores for the moving upper cutoff -/

/-- The natural floor cutoff retains a fixed fraction of the ambient
logarithmic scale.  This is the comparison used to sum upper beta shells. -/
theorem eighth_log_le_dualCutoffNat_log {r : ℕ} (hr : 256 ≤ r) :
    (1 / 8 : ℝ) * Real.log (r : ℝ) ≤
      Real.log (dualCutoffNat r : ℝ) := by
  have hr16 : 16 ≤ r := by omega
  have hy2 : 2 ≤ dualCutoffNat r := dualCutoffNat_ge_two hr16
  have hy0 : (0 : ℝ) < dualCutoffNat r := by positivity
  have hcutPos : 0 < dualCutoff r :=
    (show (0 : ℝ) < 2 by norm_num).trans_le (dualCutoff_ge_two hr16)
  have hfloor := Nat.lt_floor_add_one (dualCutoff r)
  have hcutSucc : dualCutoff r < (dualCutoffNat r : ℝ) + 1 := by
    unfold dualCutoffNat
    simpa using hfloor
  have hsuccTwo : (dualCutoffNat r : ℝ) + 1 ≤
      2 * (dualCutoffNat r : ℝ) := by
    have : (1 : ℝ) ≤ dualCutoffNat r := by exact_mod_cast (show 1 ≤ dualCutoffNat r by omega)
    linarith
  have hcutTwo : dualCutoff r ≤ 2 * (dualCutoffNat r : ℝ) :=
    hcutSucc.le.trans hsuccTwo
  have hlogCutTwo : Real.log (dualCutoff r) ≤
      Real.log (2 * (dualCutoffNat r : ℝ)) :=
    Real.log_le_log hcutPos hcutTwo
  have hlogMul : Real.log (2 * (dualCutoffNat r : ℝ)) =
      Real.log 2 + Real.log (dualCutoffNat r : ℝ) := by
    rw [Real.log_mul (by norm_num) hy0.ne']
  have hquarter := quarter_log_le_dualLog hr
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hlog256le : Real.log (256 : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  rw [hlogMul] at hlogCutTwo
  rw [hlog256] at hlog256le
  linarith

/-- The moving prime product divided by its distance is controlled by the
standard logarithmic-density kernel. -/
theorem dualPrimeProduct_div_le_logDensity {r : ℕ} (hr : 256 ≤ r) :
    dualPrimeProduct r / (r : ℝ) ≤
      (8 * primeProductUpperConstant) * buchstabInvMulLog r := by
  have hr16 : 16 ≤ r := by omega
  have hy2 : 2 ≤ dualCutoffNat r := dualCutoffNat_ge_two hr16
  have hr0 : (0 : ℝ) < r := by positivity
  have hlogr : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hlogy : 0 < Real.log (dualCutoffNat r : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < dualCutoffNat r by omega))
  have hscale := eighth_log_le_dualCutoffNat_log hr
  have hC : 0 ≤ primeProductUpperConstant := primeProductUpperConstant_pos.le
  have hratio : primeProductUpperConstant /
        Real.log (dualCutoffNat r : ℝ) ≤
      (8 * primeProductUpperConstant) / Real.log (r : ℝ) := by
    rw [div_le_div_iff₀ hlogy hlogr]
    have hm := mul_le_mul_of_nonneg_left
      (show Real.log (r : ℝ) ≤
          8 * Real.log (dualCutoffNat r : ℝ) by linarith) hC
    nlinarith
  have hV : dualPrimeProduct r ≤
      (8 * primeProductUpperConstant) / Real.log (r : ℝ) := by
    unfold dualPrimeProduct
    exact (primeMertensProduct_le hy2).trans hratio
  have hdiv := div_le_div_of_nonneg_right hV hr0.le
  unfold buchstabInvMulLog
  calc
    dualPrimeProduct r / (r : ℝ) ≤
        ((8 * primeProductUpperConstant) / Real.log (r : ℝ)) /
          (r : ℝ) := hdiv
    _ = (8 * primeProductUpperConstant) *
        (1 / ((r : ℝ) * Real.log (r : ℝ))) := by
      field_simp

/-- Distances on which the moving cutoff supports beta parameter `beta` and
the explicit CRT remainder is at most square-root scale. -/
def upperAggregateBetaCore (N beta : ℕ) : Finset ℕ :=
  (Finset.Icc 256 (N / 2)).filter fun r ↦
    2 ^ (16 * beta) < r ∧ r ^ (4 * beta) ≤ N

@[simp]
theorem mem_upperAggregateBetaCore {N beta r : ℕ} :
    r ∈ upperAggregateBetaCore N beta ↔
      256 ≤ r ∧ r ≤ N / 2 ∧
        2 ^ (16 * beta) < r ∧ r ^ (4 * beta) ≤ N := by
  simp [upperAggregateBetaCore, and_assoc]

/-- The moving-cutoff shell where `beta` is valid but `beta+1` is not. -/
def upperAggregateBetaShell (N beta : ℕ) : Finset ℕ :=
  upperAggregateBetaCore N beta \ upperAggregateBetaCore N (beta + 1)

/-- Increasing the beta parameter shrinks the moving-cutoff core. -/
theorem upperAggregateBetaCore_succ_subset {N beta : ℕ} :
    upperAggregateBetaCore N (beta + 1) ⊆
      upperAggregateBetaCore N beta := by
  intro r hr
  have hr' := mem_upperAggregateBetaCore.mp hr
  apply mem_upperAggregateBetaCore.mpr
  refine ⟨hr'.1, hr'.2.1, ?_, ?_⟩
  · have hexp : 16 * beta ≤ 16 * (beta + 1) := by omega
    exact (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) hexp).trans_lt
      hr'.2.2.1
  · have hrOne : 1 ≤ r := by omega
    have hexp : 4 * beta ≤ 4 * (beta + 1) := by omega
    exact (pow_le_pow_right' hrOne hexp).trans hr'.2.2.2

@[simp]
theorem mem_upperAggregateBetaShell {N beta r : ℕ} :
    r ∈ upperAggregateBetaShell N beta ↔
      r ∈ upperAggregateBetaCore N beta ∧
        r ∉ upperAggregateBetaCore N (beta + 1) := by
  simp [upperAggregateBetaShell]

/-- Failure of the next moving-cutoff core occurs at one of its two beta
boundaries. -/
theorem mem_upperAggregateBetaShell_boundary {N beta r : ℕ}
    (hr : r ∈ upperAggregateBetaShell N beta) :
    r ≤ 2 ^ (16 * (beta + 1)) ∨
      N < r ^ (4 * (beta + 1)) := by
  have hcore := (mem_upperAggregateBetaShell.mp hr).1
  have hnext := (mem_upperAggregateBetaShell.mp hr).2
  by_cases hlower : r ≤ 2 ^ (16 * (beta + 1))
  · exact Or.inl hlower
  · right
    by_contra hupper
    apply hnext
    have hcore' := mem_upperAggregateBetaCore.mp hcore
    exact mem_upperAggregateBetaCore.mpr
      ⟨hcore'.1, hcore'.2.1, Nat.lt_of_not_ge hlower,
        Nat.le_of_not_gt hupper⟩

/-- Every sufficiently deep moving-cutoff core is empty. -/
theorem upperAggregateBetaCore_eq_empty_of_N_lt_two_pow
    {N beta : ℕ} (hN : N < 2 ^ (16 * beta)) :
    upperAggregateBetaCore N beta = ∅ := by
  ext r
  constructor
  · intro hr
    have hr' := mem_upperAggregateBetaCore.mp hr
    have : False := by omega
    exact this.elim
  · simp

/-- The coarse ambient lower boundary of a moving core implies the exact
cutoff condition required by the beta-sieve theorem. -/
theorem dualCutoffNat_beta_threshold_of_mem_core
    {N beta r : ℕ} (hbeta : 2 ≤ beta)
    (hr : r ∈ upperAggregateBetaCore N beta) :
    2 ^ (2 * beta - 1) < dualCutoffNat r := by
  have hr' := mem_upperAggregateBetaCore.mp hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpowPos : (0 : ℝ) < (2 ^ (16 * beta) : ℕ) := by
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) (16 * beta))
  have hrPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlogPowLt : Real.log ((2 ^ (16 * beta) : ℕ) : ℝ) <
      Real.log (r : ℝ) :=
    (Real.strictMonoOn_log.lt_iff_lt hpowPos hrPos).2
      (by exact_mod_cast hr'.2.2.1)
  have hlogPow : Real.log ((2 ^ (16 * beta) : ℕ) : ℝ) =
      (16 * beta : ℕ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hyLog := eighth_log_le_dualCutoffNat_log hr'.1
  have htargetLog :
      Real.log ((2 ^ (2 * beta - 1) : ℕ) : ℝ) <
        Real.log (dualCutoffNat r : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [hlogPow] at hlogPowLt
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hlogPowLt
    have hcast : (((2 * beta - 1 : ℕ) : ℝ)) ≤ 2 * (beta : ℝ) := by
      exact_mod_cast (show 2 * beta - 1 ≤ 2 * beta by omega)
    nlinarith
  have hleftPos : (0 : ℝ) < (2 ^ (2 * beta - 1) : ℕ) := by
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) (2 * beta - 1))
  have hrightPos : (0 : ℝ) < dualCutoffNat r := by
    exact_mod_cast (show 0 < dualCutoffNat r by
      have := dualCutoffNat_ge_two (show 16 ≤ r by omega)
      omega)
  exact_mod_cast ((Real.strictMonoOn_log.lt_iff_lt hleftPos hrightPos).mp
    htargetLog)

/-- The pointwise upper beta estimate specialized to a member of a moving
core. -/
theorem upperRoughCount_core_pointwise_error
    {N beta r : ℕ} (hbeta : 2 ≤ beta)
    (hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1)
    (hr : r ∈ upperAggregateBetaCore N beta) :
    |(1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
        (N : ℝ) * dualPrimeProduct r / (r : ℝ)| ≤
      (N : ℝ) * upperBetaRelativeError beta * dualPrimeProduct r /
          (r : ℝ) +
        upperBetaAdditiveError r beta / (r : ℝ) +
          dualPrimeProduct r := by
  have hr' := mem_upperAggregateBetaCore.mp hr
  exact upperRoughCount_pointwise_beta_error (by omega) hbeta
    (dualCutoffNat_beta_threshold_of_mem_core hbeta hr) hratio

/-! ## Logarithmic density of moving upper shells -/

/-- Low-boundary part of a moving upper shell. -/
def upperAggregateBetaLowShell (N beta : ℕ) : Finset ℕ :=
  (upperAggregateBetaShell N beta).filter fun r ↦
    r ≤ 2 ^ (16 * (beta + 1))

/-- High-boundary part of a moving upper shell. -/
def upperAggregateBetaHighShell (N beta : ℕ) : Finset ℕ :=
  (upperAggregateBetaShell N beta).filter fun r ↦
    ¬r ≤ 2 ^ (16 * (beta + 1))

theorem upperAggregateBetaShell_sum_eq_low_add_high
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ upperAggregateBetaShell N beta, f r) =
      (∑ r ∈ upperAggregateBetaLowShell N beta, f r) +
        ∑ r ∈ upperAggregateBetaHighShell N beta, f r := by
  unfold upperAggregateBetaLowShell upperAggregateBetaHighShell
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem mem_upperAggregateBetaHighShell_upper_failure
    {N beta r : ℕ} (hr : r ∈ upperAggregateBetaHighShell N beta) :
    N < r ^ (4 * (beta + 1)) := by
  have hr' := Finset.mem_filter.mp hr
  rcases mem_upperAggregateBetaShell_boundary hr'.1 with hl | hu
  · exact (hr'.2 hl).elim
  · exact hu

/-- Every low moving shell has a uniform logarithmic-density bound. -/
theorem upperAggregateBetaLowShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateBetaLowShell N beta, buchstabInvMulLog r) ≤
      Real.log 3 := by
  let A : ℕ := 2 ^ (16 * beta) + 1
  let B : ℕ := 2 ^ (16 * (beta + 1))
  have hA : 4 ≤ A := by
    dsimp [A]
    have hp : 2 ^ 2 ≤ 2 ^ (16 * beta) :=
      pow_le_pow_right' (by norm_num) (by omega)
    omega
  have hAB : A ≤ B := by
    dsimp [A, B]
    have hpow : 2 ^ (16 * beta) * 2 ^ 16 =
        2 ^ (16 * (beta + 1)) := by
      rw [← pow_add]
      congr 1
    have hfactor : 2 ≤ 2 ^ 16 := by norm_num
    nlinarith [show 0 < 2 ^ (16 * beta) by positivity]
  have hsubset : upperAggregateBetaLowShell N beta ⊆ Finset.Icc A B := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hcore := (mem_upperAggregateBetaShell.mp hr'.1).1
    have hcore' := mem_upperAggregateBetaCore.mp hcore
    exact Finset.mem_Icc.mpr ⟨by dsimp [A]; omega, by simpa [B] using hr'.2⟩
  have hnonneg : ∀ r ∈ Finset.Icc A B,
      r ∉ upperAggregateBetaLowShell N beta → 0 ≤ buchstabInvMulLog r := by
    intro r hr _
    have hrA := (Finset.mem_Icc.mp hr).1
    exact buchstabInvMulLog_nonneg_of_three_le
      (by exact_mod_cast (show 3 ≤ r by omega))
  calc
    (∑ r ∈ upperAggregateBetaLowShell N beta, buchstabInvMulLog r) ≤
        ∑ r ∈ Finset.Icc A B, buchstabInvMulLog r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
    _ ≤ Real.log (Real.log B) -
        Real.log (Real.log ((A - 1 : ℕ) : ℝ)) :=
      sum_buchstabInvMulLog_Icc_le_loglog_sub hA hAB
    _ ≤ Real.log 3 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hAminus : A - 1 = 2 ^ (16 * beta) := by simp [A]
      have hlogLow : Real.log ((A - 1 : ℕ) : ℝ) =
          (16 * beta : ℕ) * Real.log 2 := by
        rw [hAminus, Nat.cast_pow, Real.log_pow]
        norm_num
      have hlogHigh : Real.log (B : ℝ) =
          (16 * (beta + 1) : ℕ) * Real.log 2 := by
        dsimp [B]
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      rw [hlogLow, hlogHigh]
      have hratio : ((16 * (beta + 1) : ℕ) : ℝ) ≤
          3 * ((16 * beta : ℕ) : ℝ) := by
        exact_mod_cast (show 16 * (beta + 1) ≤ 3 * (16 * beta) by omega)
      have hhigh : (0 : ℝ) < ((16 * (beta + 1) : ℕ) : ℝ) := by
        positivity
      have hlogRatio := Real.log_le_log
        (mul_pos hhigh hlog2)
        (show ((16 * (beta + 1) : ℕ) : ℝ) * Real.log 2 ≤
            3 * (((16 * beta : ℕ) : ℝ) * Real.log 2) by
          calc
            ((16 * (beta + 1) : ℕ) : ℝ) * Real.log 2 ≤
                (3 * ((16 * beta : ℕ) : ℝ)) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hratio hlog2.le
            _ = _ := by ring)
      have hlow : (0 : ℝ) < ((16 * beta : ℕ) : ℝ) := by positivity
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
        (mul_ne_zero hlow.ne' hlog2.ne')] at hlogRatio
      linarith

/-- Reciprocal exponent for the high moving boundary. -/
noncomputable def upperAggregateHighDelta (beta : ℕ) : ℝ :=
  ((4 * (beta + 1) : ℕ) : ℝ)⁻¹

theorem upperAggregateBetaHighShell_subset_transition
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    upperAggregateBetaHighShell N beta ⊆
      buchstabTransitionWindow (upperAggregateHighDelta beta) N := by
  intro r hr
  have hrFilter := Finset.mem_filter.mp hr
  have hcore := (mem_upperAggregateBetaShell.mp hrFilter.1).1
  have hcore' := mem_upperAggregateBetaCore.mp hcore
  have hupper := mem_upperAggregateBetaHighShell_upper_failure hr
  have hkpos : (0 : ℝ) < ((4 * (beta + 1) : ℕ) : ℝ) := by positivity
  have hupperR : (N : ℝ) <
      (r : ℝ) ^ (((4 * (beta + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hupper
  have hpowLt : (N : ℝ) ^ upperAggregateHighDelta beta < (r : ℝ) := by
    unfold upperAggregateHighDelta
    exact (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) hkpos).2
      hupperR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hcore'.2.1⟩, hpowLt⟩

theorem four_rpow_le_of_upperAggregateBetaCore_nonempty
    {N beta : ℕ} (hbeta : 2 ≤ beta)
    (hne : (upperAggregateBetaCore N beta).Nonempty) :
    (4 : ℝ) ≤ (N : ℝ) ^ upperAggregateHighDelta beta := by
  obtain ⟨r, hr⟩ := hne
  have hr' := mem_upperAggregateBetaCore.mp hr
  let k : ℕ := 4 * (beta + 1)
  have hexp : 2 * k ≤ (16 * beta) * (4 * beta) := by
    dsimp [k]
    nlinarith [show 0 ≤ beta * beta by positivity]
  have hfourPow : 4 ^ k ≤ N := by
    calc
      4 ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ ((16 * beta) * (4 * beta)) :=
        pow_le_pow_right' (by norm_num) hexp
      _ = (2 ^ (16 * beta)) ^ (4 * beta) := by rw [pow_mul]
      _ ≤ r ^ (4 * beta) := Nat.pow_le_pow_left hr'.2.2.1.le _
      _ ≤ N := hr'.2.2.2
  have hfourPowR : (4 : ℝ) ^ (k : ℝ) ≤ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hfourPow
  unfold upperAggregateHighDelta
  change (4 : ℝ) ≤ (N : ℝ) ^ (((4 * (beta + 1) : ℕ) : ℝ))⁻¹
  exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0 : ℝ) < ((4 * (beta + 1) : ℕ) : ℝ))).2 hfourPowR

theorem upperAggregateBetaHighShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateBetaHighShell N beta, buchstabInvMulLog r) ≤
      Real.log (8 * (beta + 1 : ℕ)) := by
  by_cases hne : (upperAggregateBetaHighShell N beta).Nonempty
  · have hcoreNe : (upperAggregateBetaCore N beta).Nonempty := by
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, (mem_upperAggregateBetaShell.mp
        (Finset.mem_filter.mp hr).1).1⟩
    have hpow := four_rpow_le_of_upperAggregateBetaCore_nonempty hbeta hcoreNe
    have hdelta0 : 0 < upperAggregateHighDelta beta := by
      unfold upperAggregateHighDelta
      positivity
    have hdelta : upperAggregateHighDelta beta ≤ 1 / 4 := by
      unfold upperAggregateHighDelta
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast (show 4 ≤ 4 * (beta + 1) by omega))
    have hN4 : 4 ≤ N := by
      obtain ⟨r, hr⟩ := hcoreNe
      have hr' := mem_upperAggregateBetaCore.mp hr
      omega
    have hsubset := upperAggregateBetaHighShell_subset_transition
      (N := N) hbeta
    have hnonneg : ∀ r ∈ buchstabTransitionWindow
        (upperAggregateHighDelta beta) N,
        r ∉ upperAggregateBetaHighShell N beta → 0 ≤ buchstabInvMulLog r := by
      intro r hr _
      have hr3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      exact buchstabInvMulLog_nonneg_of_three_le (by exact_mod_cast hr3)
    calc
      (∑ r ∈ upperAggregateBetaHighShell N beta, buchstabInvMulLog r) ≤
          ∑ r ∈ buchstabTransitionWindow (upperAggregateHighDelta beta) N,
            buchstabInvMulLog r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
      _ ≤ Real.log (2 / upperAggregateHighDelta beta) :=
        transition_logDensitySum_le hdelta0 hdelta hN4 hpow
      _ = Real.log (8 * (beta + 1 : ℕ)) := by
        unfold upperAggregateHighDelta
        congr 1
        push_cast
        field_simp
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty]
    exact Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 8 * (beta + 1) by omega))

theorem upperAggregateBetaShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateBetaShell N beta, buchstabInvMulLog r) ≤
      Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) := by
  rw [upperAggregateBetaShell_sum_eq_low_add_high]
  exact add_le_add (upperAggregateBetaLowShell_logDensity_le hbeta)
    (upperAggregateBetaHighShell_logDensity_le hbeta)

/-- The relative beta-sieve error over one moving shell is controlled by its
bounded logarithmic density. -/
theorem upperAggregateBetaShell_relativeErrorSum_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateBetaShell N beta,
      (N : ℝ) * upperBetaRelativeError beta *
        dualPrimeProduct r / (r : ℝ)) ≤
      (N : ℝ) * upperBetaRelativeError beta *
        (8 * primeProductUpperConstant) *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) := by
  have hcoef : 0 ≤ (N : ℝ) * upperBetaRelativeError beta := by
    apply mul_nonneg (by positivity)
    unfold upperBetaRelativeError
    exact mul_nonneg
      (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
      (pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _)
  calc
    (∑ r ∈ upperAggregateBetaShell N beta,
      (N : ℝ) * upperBetaRelativeError beta *
        dualPrimeProduct r / (r : ℝ)) =
      ∑ r ∈ upperAggregateBetaShell N beta,
        ((N : ℝ) * upperBetaRelativeError beta) *
          (dualPrimeProduct r / (r : ℝ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ ∑ r ∈ upperAggregateBetaShell N beta,
        ((N : ℝ) * upperBetaRelativeError beta) *
          ((8 * primeProductUpperConstant) * buchstabInvMulLog r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (dualPrimeProduct_div_le_logDensity
          (mem_upperAggregateBetaCore.mp
            (mem_upperAggregateBetaShell.mp hr).1).1) hcoef
    _ = (N : ℝ) * upperBetaRelativeError beta *
        (8 * primeProductUpperConstant) *
          (∑ r ∈ upperAggregateBetaShell N beta,
            buchstabInvMulLog r) := by
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * upperBetaRelativeError beta *
        (8 * primeProductUpperConstant) *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) := by
      apply mul_le_mul_of_nonneg_left
        (upperAggregateBetaShell_logDensity_le hbeta)
      exact mul_nonneg hcoef
        (mul_nonneg (by norm_num) primeProductUpperConstant_pos.le)

/-- After the absolute beta threshold, one moving shell is bounded by eight
times the common summable shell envelope. -/
theorem upperAggregateBetaShell_relativeErrorSum_le_envelope
    {N beta beta0 : ℕ}
    (hthreshold : ∀ b : ℕ, beta0 ≤ b →
      2 * longBetaStopRatio b (b - 1) ≤ 1 ∧
      aggregateBetaRelativeError b ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (b - 1))
    (hbeta0 : 2 ≤ beta0) (hbeta : beta0 ≤ beta) :
    (∑ r ∈ upperAggregateBetaShell N beta,
      (N : ℝ) * upperBetaRelativeError beta *
        dualPrimeProduct r / (r : ℝ)) ≤
      (N : ℝ) * (8 * aggregateShellEnvelope beta) := by
  have hb2 : 2 ≤ beta := hbeta0.trans hbeta
  have hgeom := (hthreshold beta hbeta).2
  have hbracket : 0 ≤
      Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) := by
    exact add_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ 8 * (beta + 1) by omega)))
  calc
    (∑ r ∈ upperAggregateBetaShell N beta,
      (N : ℝ) * upperBetaRelativeError beta *
        dualPrimeProduct r / (r : ℝ)) ≤
      (N : ℝ) * upperBetaRelativeError beta *
        (8 * primeProductUpperConstant) *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) :=
      upperAggregateBetaShell_relativeErrorSum_le hb2
    _ ≤ (N : ℝ) *
        (4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) *
        (8 * primeProductUpperConstant) *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) := by
      have hN : (0 : ℝ) ≤ N := by positivity
      have hrest : 0 ≤ (8 * primeProductUpperConstant) *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) := by
        exact mul_nonneg
          (mul_nonneg (by norm_num) primeProductUpperConstant_pos.le) hbracket
      apply mul_le_mul_of_nonneg_right _ hbracket
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (by norm_num) primeProductUpperConstant_pos.le)
      apply mul_le_mul_of_nonneg_left _ hN
      simpa [upperBetaRelativeError, aggregateBetaRelativeError] using hgeom
    _ = (N : ℝ) * (8 * aggregateShellEnvelope beta) := by
      unfold aggregateShellEnvelope
      ring

/-! ## Finite telescoping and total moving-core errors -/

theorem upperAggregateBetaCore_sum_eq_shell_add_next
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ upperAggregateBetaCore N beta, f r) =
      (∑ r ∈ upperAggregateBetaShell N beta, f r) +
        ∑ r ∈ upperAggregateBetaCore N (beta + 1), f r := by
  have hsplit := Finset.sum_sdiff (f := f)
    (upperAggregateBetaCore_succ_subset (N := N) (beta := beta))
  simpa only [upperAggregateBetaShell] using hsplit.symm

theorem upperAggregateBetaCore_sum_telescope
    (N beta k : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ upperAggregateBetaCore N beta, f r) =
      (∑ j ∈ Finset.range k,
        ∑ r ∈ upperAggregateBetaShell N (beta + j), f r) +
      ∑ r ∈ upperAggregateBetaCore N (beta + k), f r := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ih, Finset.sum_range_succ]
      have hstep := upperAggregateBetaCore_sum_eq_shell_add_next
        N (beta + k) f
      rw [hstep, show beta + (k + 1) = beta + k + 1 by omega]
      ring

theorem upperAggregateBetaCore_far_empty (N beta : ℕ) :
    upperAggregateBetaCore N (beta + N + 1) = ∅ := by
  apply upperAggregateBetaCore_eq_empty_of_N_lt_two_pow
  have hpow : N < 2 ^ (N + 1) :=
    (Nat.lt_two_pow_self (n := N)).trans_le
      (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega))
  exact hpow.trans_le
    (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega))

theorem upperAggregateBetaCore_sum_eq_sum_shells
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ upperAggregateBetaCore N beta, f r) =
      ∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta + j), f r := by
  rw [upperAggregateBetaCore_sum_telescope N beta (N + 1) f,
    show beta + (N + 1) = beta + N + 1 by omega,
    upperAggregateBetaCore_far_empty]
  simp

theorem upperAggregateBetaShell_totalRelativeError_le
    {N beta0 : ℕ} (hbeta0 : 2 ≤ beta0)
    (hthreshold : ∀ beta : ℕ, beta0 ≤ beta →
      2 * longBetaStopRatio beta (beta - 1) ≤ 1 ∧
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
        (N : ℝ) * upperBetaRelativeError (beta0 + j) *
          dualPrimeProduct r / (r : ℝ)) ≤
      (N : ℝ) * (8 * ∑' beta : ℕ, aggregateShellEnvelope beta) := by
  calc
    (∑ j ∈ Finset.range (N + 1),
      ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
        (N : ℝ) * upperBetaRelativeError (beta0 + j) *
          dualPrimeProduct r / (r : ℝ)) ≤
      ∑ j ∈ Finset.range (N + 1),
        (N : ℝ) * (8 * aggregateShellEnvelope (beta0 + j)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact upperAggregateBetaShell_relativeErrorSum_le_envelope
        hthreshold hbeta0 (by omega)
    _ = (N : ℝ) * 8 *
        (∑ j ∈ Finset.range (N + 1),
          aggregateShellEnvelope (beta0 + j)) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.mul_sum (Finset.range (N + 1))
        (fun j ↦ aggregateShellEnvelope (beta0 + j)) (8 : ℝ)).symm
    _ ≤ (N : ℝ) * 8 *
        (∑' beta : ℕ, aggregateShellEnvelope beta) := by
      apply mul_le_mul_of_nonneg_left
        (aggregateShellEnvelope_shifted_sum_le_tsum beta0 (N + 1))
      positivity
    _ = (N : ℝ) * (8 * ∑' beta : ℕ,
        aggregateShellEnvelope beta) := by ring

theorem dualCutoffNat_le_self {r : ℕ} (hr : 16 ≤ r) :
    dualCutoffNat r ≤ r := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hlog : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogr : Real.log 2 ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ r by omega))
  have hden : 1 ≤ 2 * Real.log (r : ℝ) := by linarith
  have hcut : dualCutoff r ≤ (r : ℝ) := by
    unfold dualCutoff
    rw [div_le_iff₀ (mul_pos (by norm_num) hlog)]
    nlinarith
  unfold dualCutoffNat
  exact Nat.floor_le_of_le hcut

theorem sum_inv_upperAggregateBetaCore_le_one_add_log (N beta : ℕ) :
    (∑ r ∈ upperAggregateBetaCore N beta, (r : ℝ)⁻¹) ≤
      1 + Real.log N := by
  calc
    (∑ r ∈ upperAggregateBetaCore N beta, (r : ℝ)⁻¹) ≤
        ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        have hr' := mem_upperAggregateBetaCore.mp hr
        exact Finset.mem_Icc.mpr
          ⟨by omega, hr'.2.1.trans (Nat.div_le_self N 2)⟩
      · intro r hr _
        positivity
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

theorem upperBetaAdditiveError_div_le
    {N beta r : ℕ} (hr : r ∈ upperAggregateBetaCore N beta) :
    upperBetaAdditiveError r beta / (r : ℝ) ≤
      Real.sqrt N * (1 + Real.log N) / (r : ℝ) := by
  have hr' := mem_upperAggregateBetaCore.mp hr
  have hrpos : 0 < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hyLe : dualCutoffNat r ≤ r := dualCutoffNat_le_self (by omega)
  have hyOne : 1 ≤ dualCutoffNat r := by
    have := dualCutoffNat_ge_two (show 16 ≤ r by omega)
    omega
  have hyPowLe : (dualCutoffNat r) ^ (4 * beta) ≤ N :=
    (Nat.pow_le_pow_left hyLe _).trans hr'.2.2.2
  have hNnat : 1 ≤ N := by omega
  have hNspos : 0 < (N : ℝ) := by positivity
  have hypos : 0 < (dualCutoffNat r : ℝ) := by positivity
  have hsquare : (((dualCutoffNat r : ℝ) ^ (2 * beta)) ^ 2) ≤
      (N : ℝ) := by
    rw [← pow_mul, show (2 * beta) * 2 = 4 * beta by omega]
    exact_mod_cast hyPowLe
  have hsqrt : (dualCutoffNat r : ℝ) ^ (2 * beta) ≤ Real.sqrt N :=
    (Real.le_sqrt (pow_nonneg hypos.le _ ) hNspos.le).2 hsquare
  have hyPowNnat : (dualCutoffNat r) ^ (2 * beta) ≤ N := by
    have hexp : 2 * beta ≤ 4 * beta := by omega
    exact (pow_le_pow_right' hyOne hexp).trans hyPowLe
  have hyPowN : (dualCutoffNat r : ℝ) ^ (2 * beta) ≤ (N : ℝ) := by
    exact_mod_cast hyPowNnat
  have hpowpos : 0 < (dualCutoffNat r : ℝ) ^ (2 * beta) :=
    pow_pos hypos _
  have hlog : Real.log ((dualCutoffNat r : ℝ) ^ (2 * beta)) ≤
      Real.log N := (Real.log_le_log_iff hpowpos hNspos).2 hyPowN
  have hlognonneg : 0 ≤
      1 + Real.log ((dualCutoffNat r : ℝ) ^ (2 * beta)) := by
    have hpOne : (1 : ℝ) ≤ (dualCutoffNat r : ℝ) ^ (2 * beta) :=
      one_le_pow₀ (by exact_mod_cast hyOne)
    linarith [Real.log_nonneg hpOne]
  unfold upperBetaAdditiveError
  simp only [Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ hrpos.le
  exact mul_le_mul hsqrt (by linarith) hlognonneg (Real.sqrt_nonneg _)

theorem upperAggregateBetaShell_totalAdditiveError_le
    (N beta0 : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
        upperBetaAdditiveError r (beta0 + j) / (r : ℝ)) ≤
      Real.sqrt N * (1 + Real.log N) ^ 2 := by
  let C : ℝ := Real.sqrt N * (1 + Real.log N)
  calc
    (∑ j ∈ Finset.range (N + 1),
      ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
        upperBetaAdditiveError r (beta0 + j) / (r : ℝ)) ≤
      ∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j), C / (r : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro r hr
      exact upperBetaAdditiveError_div_le
        (mem_upperAggregateBetaShell.mp hr).1
    _ = C * (∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j), (r : ℝ)⁻¹) := by
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
    _ = C * (∑ r ∈ upperAggregateBetaCore N beta0, (r : ℝ)⁻¹) := by
      rw [upperAggregateBetaCore_sum_eq_sum_shells]
    _ ≤ C * (1 + Real.log N) := by
      have hC : 0 ≤ C := by
        dsimp [C]
        by_cases hN : N = 0
        · subst N
          simp
        · have hN1 : (1 : ℝ) ≤ N := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
          exact mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (by norm_num) (Real.log_nonneg hN1))
      exact mul_le_mul_of_nonneg_left
        (sum_inv_upperAggregateBetaCore_le_one_add_log N beta0) hC
    _ = Real.sqrt N * (1 + Real.log N) ^ 2 := by
      dsimp [C]
      ring

theorem eventually_upperAggregateBetaShell_totalAdditiveError_le_linear :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ beta0 : ℕ,
      (∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          upperBetaAdditiveError r (beta0 + j) / (r : ℝ)) ≤ N := by
  obtain ⟨N₀, hN₀⟩ := eventually_sqrt_mul_one_add_log_sq_le_nat
  exact ⟨N₀, fun N hN beta0 ↦
    (upperAggregateBetaShell_totalAdditiveError_le N beta0).trans (hN₀ N hN)⟩

theorem dualPrimeProduct_le_one (r : ℕ) : dualPrimeProduct r ≤ 1 := by
  unfold dualPrimeProduct
  exact primeMertensProduct_le_one_all _

theorem upperAggregateBetaShell_totalPrimeProduct_le (N beta0 : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
        dualPrimeProduct r) ≤ N := by
  rw [← upperAggregateBetaCore_sum_eq_sum_shells]
  calc
    (∑ r ∈ upperAggregateBetaCore N beta0, dualPrimeProduct r) ≤
        ∑ _r ∈ upperAggregateBetaCore N beta0, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact dualPrimeProduct_le_one r
    _ = ((upperAggregateBetaCore N beta0).card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (N : ℝ) := by
      have hcard := Finset.card_le_card (show upperAggregateBetaCore N beta0 ⊆
          Finset.range N by
        intro r hr
        have hr' := mem_upperAggregateBetaCore.mp hr
        exact Finset.mem_range.mpr (by
          have hNpos : 0 < N := by omega
          exact hr'.2.1.trans_lt (Nat.div_lt_self hNpos (by norm_num))))
      simpa only [Finset.card_range, Nat.cast_le] using hcard

/-- Complete finite discrepancy bound on the initial moving beta core. -/
theorem upperAggregateBetaCore_discrepancy_le
    {N beta0 : ℕ} (hbeta0 : 2 ≤ beta0)
    (hthreshold : ∀ beta : ℕ, beta0 ≤ beta →
      2 * longBetaStopRatio beta (beta - 1) ≤ 1 ∧
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    |(∑ r ∈ upperAggregateBetaCore N beta0,
        (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r)) -
      ∑ r ∈ upperAggregateBetaCore N beta0,
        (N : ℝ) * dualPrimeProduct r / (r : ℝ)| ≤
      (N : ℝ) * (8 * ∑' beta : ℕ, aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + (N : ℝ) := by
  rw [← Finset.sum_sub_distrib,
    upperAggregateBetaCore_sum_eq_sum_shells]
  calc
    |∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          ((1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
            (N : ℝ) * dualPrimeProduct r / (r : ℝ))| ≤
      ∑ j ∈ Finset.range (N + 1),
        |∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          ((1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
            (N : ℝ) * dualPrimeProduct r / (r : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          |(1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) -
            (N : ℝ) * dualPrimeProduct r / (r : ℝ)| := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          ((N : ℝ) * upperBetaRelativeError (beta0 + j) *
              dualPrimeProduct r / (r : ℝ) +
            upperBetaAdditiveError r (beta0 + j) / (r : ℝ) +
              dualPrimeProduct r) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro r hr
      exact upperRoughCount_core_pointwise_error (hbeta0.trans (by omega))
        (hthreshold (beta0 + j) (by omega)).1
        (mem_upperAggregateBetaShell.mp hr).1
    _ =
      (∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          (N : ℝ) * upperBetaRelativeError (beta0 + j) *
            dualPrimeProduct r / (r : ℝ)) +
      (∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          upperBetaAdditiveError r (beta0 + j) / (r : ℝ)) +
      (∑ j ∈ Finset.range (N + 1),
        ∑ r ∈ upperAggregateBetaShell N (beta0 + j),
          dualPrimeProduct r) := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ (N : ℝ) * (8 * ∑' beta : ℕ,
          aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + (N : ℝ) := by
      exact add_le_add
        (add_le_add
          (upperAggregateBetaShell_totalRelativeError_le hbeta0 hthreshold)
          (upperAggregateBetaShell_totalAdditiveError_le N beta0))
        (upperAggregateBetaShell_totalPrimeProduct_le N beta0)

/-- Eventually the full moving-core discrepancy is bounded by one explicit
absolute multiple of `N`. -/
theorem eventually_upperAggregateBetaCore_discrepancy_le_linear :
    ∃ beta0 : ℕ, 2 ≤ beta0 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ r ∈ upperAggregateBetaCore N beta0,
          (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r)) -
        ∑ r ∈ upperAggregateBetaCore N beta0,
          (N : ℝ) * dualPrimeProduct r / (r : ℝ)| ≤
        (8 * (∑' beta : ℕ, aggregateShellEnvelope beta) + 2) * N := by
  obtain ⟨beta0, hbeta0, hthreshold⟩ :=
    exists_aggregateBeta_geometric_threshold
  obtain ⟨N₀, hN₀⟩ :=
    eventually_sqrt_mul_one_add_log_sq_le_nat
  refine ⟨beta0, hbeta0, N₀, fun N hN ↦ ?_⟩
  have hcore := upperAggregateBetaCore_discrepancy_le
    (N := N) hbeta0 hthreshold
  have hadd : Real.sqrt N * (1 + Real.log N) ^ 2 ≤ (N : ℝ) :=
    hN₀ N hN
  calc
    |(∑ r ∈ upperAggregateBetaCore N beta0,
        (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r)) -
      ∑ r ∈ upperAggregateBetaCore N beta0,
        (N : ℝ) * dualPrimeProduct r / (r : ℝ)| ≤
      (N : ℝ) * (8 * ∑' beta : ℕ, aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + (N : ℝ) := hcore
    _ ≤ (N : ℝ) * (8 * ∑' beta : ℕ,
        aggregateShellEnvelope beta) + (N : ℝ) + (N : ℝ) := by
      linarith
    _ = (8 * (∑' beta : ℕ, aggregateShellEnvelope beta) + 2) * N := by
      ring

/-! ## Complement of the initial moving core -/

/-- Full set of upper-mean distances not handled by the initial beta core. -/
def upperAggregateBetaComplement (N beta : ℕ) : Finset ℕ :=
  Finset.Ico 16 N \ upperAggregateBetaCore N beta

/-- Fixed lower cutoff absorbing both the literal endpoint and the lower
beta-validity boundary. -/
def upperAggregateSmallBound (beta : ℕ) : ℕ :=
  max 255 (2 ^ (16 * beta))

/-- Fixed finite part of the complement. -/
def upperAggregateSmallComplement (N beta : ℕ) : Finset ℕ :=
  (upperAggregateBetaComplement N beta).filter fun r ↦
    r ≤ upperAggregateSmallBound beta

/-- Middle part of the complement, where the fixed upper-power condition
fails and a transition-window bound applies. -/
def upperAggregateTransitionComplement (N beta : ℕ) : Finset ℕ :=
  (upperAggregateBetaComplement N beta).filter fun r ↦
    upperAggregateSmallBound beta < r ∧ r ≤ N / 2

/-- Final distances `r>N/2`, controlled directly by interval length. -/
def upperAggregateHighComplement (N beta : ℕ) : Finset ℕ :=
  (upperAggregateBetaComplement N beta).filter fun r ↦
    upperAggregateSmallBound beta < r ∧ N / 2 < r

@[simp]
theorem mem_upperAggregateBetaComplement {N beta r : ℕ} :
    r ∈ upperAggregateBetaComplement N beta ↔
      16 ≤ r ∧ r < N ∧ r ∉ upperAggregateBetaCore N beta := by
  simp [upperAggregateBetaComplement, and_assoc]

/-- Exact three-piece partition of any sum over the complement. -/
theorem upperAggregateBetaComplement_sum_eq_three
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ upperAggregateBetaComplement N beta, f r) =
      (∑ r ∈ upperAggregateSmallComplement N beta, f r) +
      (∑ r ∈ upperAggregateTransitionComplement N beta, f r) +
      ∑ r ∈ upperAggregateHighComplement N beta, f r := by
  let C := upperAggregateBetaComplement N beta
  let P : ℕ → Prop := fun r ↦ r ≤ upperAggregateSmallBound beta
  let Q : ℕ → Prop := fun r ↦ r ≤ N / 2
  have hsmall : C.filter P = upperAggregateSmallComplement N beta := by
    rfl
  have htransition : (C.filter fun r ↦ ¬P r).filter Q =
      upperAggregateTransitionComplement N beta := by
    ext r
    simp [C, P, Q, upperAggregateTransitionComplement, and_assoc]
  have hhigh : (C.filter fun r ↦ ¬P r).filter (fun r ↦ ¬Q r) =
      upperAggregateHighComplement N beta := by
    ext r
    simp [C, P, Q, upperAggregateHighComplement, and_assoc]
  calc
    (∑ r ∈ upperAggregateBetaComplement N beta, f r) =
        (∑ r ∈ C.filter P, f r) +
          ∑ r ∈ C.filter (fun r ↦ ¬P r), f r :=
      (Finset.sum_filter_add_sum_filter_not C P f).symm
    _ = (∑ r ∈ C.filter P, f r) +
        ((∑ r ∈ (C.filter fun r ↦ ¬P r).filter Q, f r) +
          ∑ r ∈ (C.filter fun r ↦ ¬P r).filter
            (fun r ↦ ¬Q r), f r) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (C.filter fun r ↦ ¬P r) Q f]
    _ = (∑ r ∈ upperAggregateSmallComplement N beta, f r) +
        (∑ r ∈ upperAggregateTransitionComplement N beta, f r) +
        ∑ r ∈ upperAggregateHighComplement N beta, f r := by
      rw [hsmall, htransition, hhigh]
      ring

/-- Membership in the middle complement forces failure of the core's upper
power condition. -/
theorem mem_upperAggregateTransitionComplement_power_failure
    {N beta r : ℕ} (hr : r ∈ upperAggregateTransitionComplement N beta) :
    N < r ^ (4 * beta) := by
  have hr' := Finset.mem_filter.mp hr
  have hc := mem_upperAggregateBetaComplement.mp hr'.1
  have hsmall := hr'.2.1
  have hr256 : 256 ≤ r := by
    have : 255 < r := (le_max_left 255 (2 ^ (16 * beta))).trans_lt hsmall
    omega
  have hlower : 2 ^ (16 * beta) < r :=
    (le_max_right 255 (2 ^ (16 * beta))).trans_lt hsmall
  by_contra hpow
  apply hc.2.2
  exact mem_upperAggregateBetaCore.mpr
    ⟨hr256, hr'.2.2, hlower, Nat.le_of_not_gt hpow⟩

/-- The exact rough-count summand in the upper mean. -/
noncomputable def upperRoughWeightedTerm (N r : ℕ) : ℝ :=
  (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r)

/-- The corresponding exact prime-product model summand. -/
noncomputable def upperPrimeWeightedTerm (N r : ℕ) : ℝ :=
  (N : ℝ) * dualPrimeProduct r / (r : ℝ)

theorem upperRoughWeightedTerm_nonneg (N r : ℕ) :
    0 ≤ upperRoughWeightedTerm N r := by
  unfold upperRoughWeightedTerm
  positivity

theorem upperPrimeWeightedTerm_nonneg (N r : ℕ) :
    0 ≤ upperPrimeWeightedTerm N r := by
  unfold upperPrimeWeightedTerm
  exact div_nonneg
    (mul_nonneg (by positivity) (dualPrimeProduct_nonneg r)) (by positivity)

theorem upper_roughCount_le_self (x y : ℕ) : roughCount x y ≤ x := by
  classical
  unfold roughCount
  calc
    ((Finset.Icc 1 x).filter (IsRough · y)).card ≤
        (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ ≤ x := by simp

theorem upperRoughWeightedTerm_le_N_of_complement
    {N beta r : ℕ} (hr : r ∈ upperAggregateBetaComplement N beta) :
    upperRoughWeightedTerm N r ≤ N := by
  have hr' := mem_upperAggregateBetaComplement.mp hr
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hcount : (roughCount (N - r) (dualCutoffNat r) : ℝ) ≤ N := by
    exact_mod_cast (upper_roughCount_le_self (N - r) (dualCutoffNat r) |>.trans
      (Nat.sub_le N r))
  unfold upperRoughWeightedTerm
  rw [one_div]
  calc
    (r : ℝ)⁻¹ * (roughCount (N - r) (dualCutoffNat r) : ℝ) ≤
        1 * (roughCount (N - r) (dualCutoffNat r) : ℝ) :=
      mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ hrOne) (by positivity)
    _ ≤ (N : ℝ) := by simpa using hcount

theorem upperPrimeWeightedTerm_le_N_of_complement
    {N beta r : ℕ} (hr : r ∈ upperAggregateBetaComplement N beta) :
    upperPrimeWeightedTerm N r ≤ N := by
  have hr' := mem_upperAggregateBetaComplement.mp hr
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hV0 := dualPrimeProduct_nonneg r
  have hV1 := dualPrimeProduct_le_one r
  unfold upperPrimeWeightedTerm
  rw [div_eq_mul_inv]
  calc
    (N : ℝ) * dualPrimeProduct r * (r : ℝ)⁻¹ ≤
        (N : ℝ) * 1 * 1 := by
      gcongr
      exact inv_le_one_of_one_le₀ hrOne
    _ = (N : ℝ) := by ring

theorem card_upperAggregateSmallComplement_le (N beta : ℕ) :
    (upperAggregateSmallComplement N beta).card ≤
      upperAggregateSmallBound beta + 1 := by
  have hcard := Finset.card_le_card (show upperAggregateSmallComplement N beta ⊆
      Finset.range (upperAggregateSmallBound beta + 1) by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact Finset.mem_range.mpr (by omega))
  simpa using hcard

/-- The fixed finite part of the complement costs at most a fixed multiple
of `N`. -/
theorem upperAggregateSmallComplement_total_le (N beta : ℕ) :
    (∑ r ∈ upperAggregateSmallComplement N beta,
      (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) ≤
      (2 * (upperAggregateSmallBound beta + 1) : ℕ) * (N : ℝ) := by
  calc
    (∑ r ∈ upperAggregateSmallComplement N beta,
      (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) ≤
      ∑ _r ∈ upperAggregateSmallComplement N beta,
        (2 * (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hc := (Finset.mem_filter.mp hr).1
      linarith [upperRoughWeightedTerm_le_N_of_complement hc,
        upperPrimeWeightedTerm_le_N_of_complement hc]
    _ = ((upperAggregateSmallComplement N beta).card : ℝ) *
        (2 * (N : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (upperAggregateSmallBound beta + 1 : ℕ) *
        (2 * (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_upperAggregateSmallComplement_le N beta
    _ = (2 * (upperAggregateSmallBound beta + 1) : ℕ) *
        (N : ℝ) := by
      push_cast
      ring

theorem upperRoughWeightedTerm_le_one_of_high
    {N beta r : ℕ} (hr : r ∈ upperAggregateHighComplement N beta) :
    upperRoughWeightedTerm N r ≤ 1 := by
  have hrFilter := Finset.mem_filter.mp hr
  have hc := mem_upperAggregateBetaComplement.mp hrFilter.1
  have hhigh := hrFilter.2.2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hcountNat : roughCount (N - r) (dualCutoffNat r) ≤ r :=
    (upper_roughCount_le_self (N - r) (dualCutoffNat r)).trans (by omega)
  have hcount : (roughCount (N - r) (dualCutoffNat r) : ℝ) ≤ r := by
    exact_mod_cast hcountNat
  unfold upperRoughWeightedTerm
  rw [one_div, mul_comm]
  exact (div_le_one hrpos).2 hcount

theorem upperPrimeWeightedTerm_le_two_of_high
    {N beta r : ℕ} (hr : r ∈ upperAggregateHighComplement N beta) :
    upperPrimeWeightedTerm N r ≤ 2 := by
  have hrFilter := Finset.mem_filter.mp hr
  have hc := mem_upperAggregateBetaComplement.mp hrFilter.1
  have hhigh := hrFilter.2.2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hNrNat : N ≤ 2 * r := by omega
  have hNr : (N : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hNrNat
  have hV0 := dualPrimeProduct_nonneg r
  have hV1 := dualPrimeProduct_le_one r
  unfold upperPrimeWeightedTerm
  rw [div_le_iff₀ hrpos]
  calc
    (N : ℝ) * dualPrimeProduct r ≤ (N : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hV1 (by positivity)
    _ ≤ 2 * (r : ℝ) := by simpa using hNr

theorem card_upperAggregateHighComplement_le (N beta : ℕ) :
    (upperAggregateHighComplement N beta).card ≤ N := by
  have hcard := Finset.card_le_card (show upperAggregateHighComplement N beta ⊆
      Finset.range N by
    intro r hr
    have hc := mem_upperAggregateBetaComplement.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_range.mpr hc.2.1)
  simpa using hcard

/-- The terminal half of the distance interval costs at most `3N`. -/
theorem upperAggregateHighComplement_total_le (N beta : ℕ) :
    (∑ r ∈ upperAggregateHighComplement N beta,
      (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) ≤
      3 * (N : ℝ) := by
  calc
    (∑ r ∈ upperAggregateHighComplement N beta,
      (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) ≤
      ∑ _r ∈ upperAggregateHighComplement N beta, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      linarith [upperRoughWeightedTerm_le_one_of_high hr,
        upperPrimeWeightedTerm_le_two_of_high hr]
    _ = ((upperAggregateHighComplement N beta).card : ℝ) * 3 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * 3 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast card_upperAggregateHighComplement_le N beta
    _ = 3 * (N : ℝ) := by ring

/-- Reciprocal exponent governing the middle complement. -/
noncomputable def upperComplementDelta (beta : ℕ) : ℝ :=
  ((4 * beta : ℕ) : ℝ)⁻¹

theorem upperAggregateTransitionComplement_subset_transition
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    upperAggregateTransitionComplement N beta ⊆
      buchstabTransitionWindow (upperComplementDelta beta) N := by
  intro r hr
  have hrFilter := Finset.mem_filter.mp hr
  have hc := mem_upperAggregateBetaComplement.mp hrFilter.1
  have hfailure := mem_upperAggregateTransitionComplement_power_failure hr
  have hkpos : (0 : ℝ) < ((4 * beta : ℕ) : ℝ) := by positivity
  have hfailureR : (N : ℝ) < (r : ℝ) ^ (((4 * beta : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hfailure
  have hpowLt : (N : ℝ) ^ upperComplementDelta beta < (r : ℝ) := by
    unfold upperComplementDelta
    exact (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) hkpos).2
      hfailureR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hrFilter.2.2⟩, hpowLt⟩

theorem four_rpow_le_of_upperTransition_nonempty
    {N beta : ℕ} (hbeta : 2 ≤ beta)
    (hne : (upperAggregateTransitionComplement N beta).Nonempty) :
    (4 : ℝ) ≤ (N : ℝ) ^ upperComplementDelta beta := by
  obtain ⟨r, hr⟩ := hne
  have hrFilter := Finset.mem_filter.mp hr
  have hsmall := hrFilter.2.1
  have hrN : r ≤ N := hrFilter.2.2.trans (Nat.div_le_self N 2)
  have hlower : 2 ^ (16 * beta) < r :=
    (le_max_right 255 (2 ^ (16 * beta))).trans_lt hsmall
  have hexp : 2 * (4 * beta) ≤ 16 * beta := by omega
  have hfourPow : 4 ^ (4 * beta) ≤ N := by
    calc
      4 ^ (4 * beta) = 2 ^ (2 * (4 * beta)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (16 * beta) :=
        pow_le_pow_right' (by norm_num) hexp
      _ ≤ r := hlower.le
      _ ≤ N := hrN
  have hfourPowR : (4 : ℝ) ^ (((4 * beta : ℕ) : ℝ)) ≤
      (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hfourPow
  unfold upperComplementDelta
  exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0 : ℝ) < ((4 * beta : ℕ) : ℝ))).2 hfourPowR

theorem upperAggregateTransitionComplement_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateTransitionComplement N beta,
      buchstabInvMulLog r) ≤ Real.log (8 * beta : ℕ) := by
  by_cases hne : (upperAggregateTransitionComplement N beta).Nonempty
  · have hdelta0 : 0 < upperComplementDelta beta := by
      unfold upperComplementDelta
      positivity
    have hdelta : upperComplementDelta beta ≤ 1 / 4 := by
      unfold upperComplementDelta
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast (show 4 ≤ 4 * beta by omega))
    have hpow := four_rpow_le_of_upperTransition_nonempty hbeta hne
    have hN4 : 4 ≤ N := by
      obtain ⟨r, hr⟩ := hne
      have hr' := Finset.mem_filter.mp hr
      have hr256 : 256 ≤ r := by
        have := (le_max_left 255 (2 ^ (16 * beta))).trans_lt hr'.2.1
        omega
      have hrN : r ≤ N := hr'.2.2.trans (Nat.div_le_self N 2)
      omega
    have hsubset := upperAggregateTransitionComplement_subset_transition
      (N := N) hbeta
    have hnonneg : ∀ r ∈ buchstabTransitionWindow
        (upperComplementDelta beta) N,
        r ∉ upperAggregateTransitionComplement N beta →
          0 ≤ buchstabInvMulLog r := by
      intro r hr _
      have hr3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      exact buchstabInvMulLog_nonneg_of_three_le (by exact_mod_cast hr3)
    calc
      (∑ r ∈ upperAggregateTransitionComplement N beta,
        buchstabInvMulLog r) ≤
        ∑ r ∈ buchstabTransitionWindow (upperComplementDelta beta) N,
          buchstabInvMulLog r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
      _ ≤ Real.log (2 / upperComplementDelta beta) :=
        transition_logDensitySum_le hdelta0 hdelta hN4 hpow
      _ = Real.log (8 * beta : ℕ) := by
        unfold upperComplementDelta
        congr 1
        push_cast
        field_simp
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty]
    exact Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 8 * beta by omega))

private theorem one_add_log_nat_le_nat {N : ℕ} (hN : 1 ≤ N) :
    1 + Real.log (N : ℝ) ≤ N := by
  have hNpos : (0 : ℝ) < N := by positivity
  linarith [Real.log_le_sub_one_of_pos hNpos]

/-- Parameterized transition-complement estimate.  Supplying one uniform
global rough-count upper constant makes the displayed coefficient independent
of both `N` and the transition set. -/
theorem upperAggregateTransitionComplement_rough_le_of_bound
    {C : ℝ} (hC : 0 < C)
    (hrough : ∀ x y : ℕ, 2 ≤ y →
      (roughCount x y : ℝ) ≤ C * ((x : ℝ) / Real.log y) + 1)
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateTransitionComplement N beta,
      upperRoughWeightedTerm N r) ≤
      (8 * C * Real.log (8 * beta : ℕ) + 1) * N := by
  by_cases hne : (upperAggregateTransitionComplement N beta).Nonempty
  · have hN1 : 1 ≤ N := by
      obtain ⟨r, hr⟩ := hne
      have hr' := Finset.mem_filter.mp hr
      omega
    calc
      (∑ r ∈ upperAggregateTransitionComplement N beta,
        upperRoughWeightedTerm N r) ≤
        ∑ r ∈ upperAggregateTransitionComplement N beta,
          (8 * C * (N : ℝ) * buchstabInvMulLog r + (r : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrFilter := Finset.mem_filter.mp hr
        have hc := mem_upperAggregateBetaComplement.mp hrFilter.1
        have hr256 : 256 ≤ r := by
          have := (le_max_left 255 (2 ^ (16 * beta))).trans_lt hrFilter.2.1
          omega
        have hy2 := dualCutoffNat_ge_two (show 16 ≤ r by omega)
        have hcount := hrough (N - r) (dualCutoffNat r) hy2
        have hlogy : 0 < Real.log (dualCutoffNat r : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < dualCutoffNat r by omega))
        have hlogr : 0 < Real.log (r : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < r by omega))
        have hscale := eighth_log_le_dualCutoffNat_log hr256
        have hrecip : 1 / Real.log (dualCutoffNat r : ℝ) ≤
            8 / Real.log (r : ℝ) := by
          rw [div_le_div_iff₀ hlogy hlogr]
          nlinarith
        unfold upperRoughWeightedTerm buchstabInvMulLog
        rw [one_div]
        calc
          (r : ℝ)⁻¹ * (roughCount (N - r) (dualCutoffNat r) : ℝ) ≤
              (r : ℝ)⁻¹ *
                (C * (((N - r : ℕ) : ℝ) /
                  Real.log (dualCutoffNat r : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hcount (by positivity)
          _ ≤ (r : ℝ)⁻¹ *
                (C * ((N : ℝ) * (8 / Real.log (r : ℝ))) + 1) := by
            have hsub : (((N - r : ℕ) : ℝ) ≤ N) := by
              exact_mod_cast Nat.sub_le N r
            have hfrac : ((N - r : ℕ) : ℝ) /
                Real.log (dualCutoffNat r : ℝ) ≤
                (N : ℝ) * (8 / Real.log (r : ℝ)) := by
              rw [div_eq_mul_inv]
              calc
                ((N - r : ℕ) : ℝ) *
                    (Real.log (dualCutoffNat r : ℝ))⁻¹ ≤
                    (N : ℝ) *
                      (Real.log (dualCutoffNat r : ℝ))⁻¹ := by
                  exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr hlogy.le)
                _ ≤ (N : ℝ) * (8 / Real.log (r : ℝ)) := by
                  exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hrecip)
                    (by positivity)
            have hinside :
                C * (((N - r : ℕ) : ℝ) /
                    Real.log (dualCutoffNat r : ℝ)) + 1 ≤
                  C * ((N : ℝ) * (8 / Real.log (r : ℝ))) + 1 := by
              simpa [add_comm] using
                (add_le_add_right (mul_le_mul_of_nonneg_left hfrac hC.le) 1)
            exact mul_le_mul_of_nonneg_left hinside (inv_nonneg.mpr (by positivity))
          _ = 8 * C * (N : ℝ) *
                (1 / ((r : ℝ) * Real.log (r : ℝ))) + (r : ℝ)⁻¹ := by
            field_simp
      _ = 8 * C * (N : ℝ) *
            (∑ r ∈ upperAggregateTransitionComplement N beta,
              buchstabInvMulLog r) +
          (∑ r ∈ upperAggregateTransitionComplement N beta,
            (r : ℝ)⁻¹) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 8 * C * (N : ℝ) * Real.log (8 * beta : ℕ) +
            (1 + Real.log N) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left
            (upperAggregateTransitionComplement_logDensity_le hbeta)
          positivity
        · calc
            (∑ r ∈ upperAggregateTransitionComplement N beta,
              (r : ℝ)⁻¹) ≤ ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro r hr
                  have hc := mem_upperAggregateBetaComplement.mp
                    (Finset.mem_filter.mp hr).1
                  exact Finset.mem_Icc.mpr ⟨by omega, hc.2.1.le⟩
                · intro r hr _
                  positivity
            _ = (harmonic N : ℝ) := by
              simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
                Rat.cast_natCast]
            _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ (8 * C * Real.log (8 * beta : ℕ) + 1) * N := by
        have hlogN := one_add_log_nat_le_nat hN1
        nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty]
    have hlog : 0 ≤ Real.log (8 * beta : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * beta by omega))
    exact mul_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hC.le) hlog)
        (by norm_num))
      (by positivity)

/-- Existential form of the transition bound obtained from the proved global
one-class upper sieve. -/
theorem upperAggregateTransitionComplement_rough_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    ∃ C : ℝ, 0 < C ∧
      (∑ r ∈ upperAggregateTransitionComplement N beta,
        upperRoughWeightedTerm N r) ≤
      (8 * C * Real.log (8 * beta : ℕ) + 1) * N := by
  obtain ⟨C, hC, hrough⟩ := exists_roughCount_globalUpperConstant
  exact ⟨C, hC,
    upperAggregateTransitionComplement_rough_le_of_bound hC hrough hbeta⟩

/-- The exact prime-product comparison on the transition complement is
controlled by the same logarithmic transition mass. -/
theorem upperAggregateTransitionComplement_prime_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ r ∈ upperAggregateTransitionComplement N beta,
      upperPrimeWeightedTerm N r) ≤
      (8 * primeProductUpperConstant * Real.log (8 * beta : ℕ)) * N := by
  calc
    (∑ r ∈ upperAggregateTransitionComplement N beta,
      upperPrimeWeightedTerm N r) ≤
        ∑ r ∈ upperAggregateTransitionComplement N beta,
          (N : ℝ) * (8 * primeProductUpperConstant) *
            buchstabInvMulLog r := by
      apply Finset.sum_le_sum
      intro r hr
      have hrFilter := Finset.mem_filter.mp hr
      have hr256 : 256 ≤ r := by
        have := (le_max_left 255 (2 ^ (16 * beta))).trans_lt hrFilter.2.1
        omega
      unfold upperPrimeWeightedTerm
      calc
        (N : ℝ) * dualPrimeProduct r / (r : ℝ) =
            (N : ℝ) * (dualPrimeProduct r / (r : ℝ)) := by ring
        _ ≤ (N : ℝ) *
            ((8 * primeProductUpperConstant) * buchstabInvMulLog r) :=
          mul_le_mul_of_nonneg_left
            (dualPrimeProduct_div_le_logDensity hr256) (by positivity)
        _ = (N : ℝ) * (8 * primeProductUpperConstant) *
            buchstabInvMulLog r := by ring
    _ = (N : ℝ) * (8 * primeProductUpperConstant) *
          (∑ r ∈ upperAggregateTransitionComplement N beta,
            buchstabInvMulLog r) := by
      simp_rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (8 * primeProductUpperConstant) *
          Real.log (8 * beta : ℕ) := by
      apply mul_le_mul_of_nonneg_left
        (upperAggregateTransitionComplement_logDensity_le hbeta)
      exact mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) primeProductUpperConstant_pos.le)
    _ = (8 * primeProductUpperConstant * Real.log (8 * beta : ℕ)) * N := by
      ring

/-- Uniformly in `N`, the full complement of the initial moving beta core
costs at most one beta-dependent multiple of the ambient interval. -/
theorem upperAggregateBetaComplement_total_le
    (beta : ℕ) (hbeta : 2 ≤ beta) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ N : ℕ,
        (∑ r ∈ upperAggregateBetaComplement N beta,
          (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) ≤
          K * N := by
  obtain ⟨C, hC, hrough⟩ := exists_roughCount_globalUpperConstant
  let L : ℝ := Real.log (8 * beta : ℕ)
  let K : ℝ :=
    (2 * (upperAggregateSmallBound beta + 1) : ℕ) +
      (8 * C * L + 1) +
      (8 * primeProductUpperConstant * L) + 3
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 8 * beta by omega))
  have hK : 0 ≤ K := by
    dsimp [K]
    have hCL : 0 ≤ C * L := mul_nonneg hC.le hL
    have hPL : 0 ≤ primeProductUpperConstant * L :=
      mul_nonneg primeProductUpperConstant_pos.le hL
    have h8CL : 0 ≤ 8 * C * L := by nlinarith
    have h8PL : 0 ≤ 8 * primeProductUpperConstant * L := by nlinarith
    exact add_nonneg
      (add_nonneg
        (add_nonneg (by positivity) (add_nonneg h8CL (by norm_num)))
        h8PL)
      (by norm_num)
  refine ⟨K, hK, fun N ↦ ?_⟩
  have htransitionRough :=
    upperAggregateTransitionComplement_rough_le_of_bound
      hC hrough (N := N) hbeta
  rw [upperAggregateBetaComplement_sum_eq_three]
  calc
    (∑ r ∈ upperAggregateSmallComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) +
      (∑ r ∈ upperAggregateTransitionComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) +
      (∑ r ∈ upperAggregateHighComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) =
      (∑ r ∈ upperAggregateSmallComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) +
      ((∑ r ∈ upperAggregateTransitionComplement N beta,
          upperRoughWeightedTerm N r) +
        (∑ r ∈ upperAggregateTransitionComplement N beta,
          upperPrimeWeightedTerm N r)) +
      (∑ r ∈ upperAggregateHighComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)) := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ ((2 * (upperAggregateSmallBound beta + 1) : ℕ) : ℝ) * N +
        (((8 * C * L + 1) * N) +
          ((8 * primeProductUpperConstant * L) * N)) +
        3 * N := by
      apply add_le_add
      · apply add_le_add
        · exact upperAggregateSmallComplement_total_le N beta
        · apply add_le_add
          · simpa [L] using htransitionRough
          · simpa [L] using
              (upperAggregateTransitionComplement_prime_le
                (N := N) hbeta)
      · exact upperAggregateHighComplement_total_le N beta
    _ = K * N := by
      dsimp [K]
      ring

/-! ## Assembly of the core and complement -/

theorem upperAggregateBetaCore_subset_range {N beta : ℕ} :
    upperAggregateBetaCore N beta ⊆ Finset.Ico 16 N := by
  intro r hr
  have hr' := mem_upperAggregateBetaCore.mp hr
  exact Finset.mem_Ico.mpr ⟨by omega, by
    have hNpos : 0 < N := by omega
    exact hr'.2.1.trans_lt (Nat.div_lt_self hNpos (by norm_num))⟩

/-- Exact decomposition of the literal upper rough-count mean into the
initial beta core and its set-theoretic complement. -/
theorem upperRoughCountMeanSum_eq_complement_add_core (N beta : ℕ) :
    upperRoughCountMeanSum N =
      (∑ r ∈ upperAggregateBetaComplement N beta,
        upperRoughWeightedTerm N r) +
      ∑ r ∈ upperAggregateBetaCore N beta,
        upperRoughWeightedTerm N r := by
  rw [upperRoughCountMeanSum_eq_floorModel]
  change (∑ r ∈ Finset.Ico 16 N, upperRoughWeightedTerm N r) = _
  exact (Finset.sum_sdiff
    (upperAggregateBetaCore_subset_range (N := N) (beta := beta))).symm

/-- The exact prime-product partial main term is the sum of the canonical
prime weighted terms over precisely the paper's upper distance range. -/
theorem upperPrimeProductPartialMain_eq_weightedSum (N : ℕ) :
    upperPrimeProductPartialMain N =
      ∑ r ∈ Finset.Ico 16 N, upperPrimeWeightedTerm N r := by
  unfold upperPrimeProductPartialMain upperPrimeProductDensityModel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold upperPrimeWeightedTerm
  ring

/-- Exact core/complement decomposition of the prime-product partial main
term, with the same complement as the rough-count mean. -/
theorem upperPrimeProductPartialMain_eq_complement_add_core
    (N beta : ℕ) :
    upperPrimeProductPartialMain N =
      (∑ r ∈ upperAggregateBetaComplement N beta,
        upperPrimeWeightedTerm N r) +
      ∑ r ∈ upperAggregateBetaCore N beta,
        upperPrimeWeightedTerm N r := by
  rw [upperPrimeProductPartialMain_eq_weightedSum]
  exact (Finset.sum_sdiff
    (upperAggregateBetaCore_subset_range (N := N) (beta := beta))).symm

private theorem abs_sum_sub_sum_le_sum_add
    (s : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    |(∑ x ∈ s, f x) - ∑ x ∈ s, g x| ≤
      ∑ x ∈ s, (f x + g x) := by
  have hfs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf
  have hgs : 0 ≤ ∑ x ∈ s, g x := Finset.sum_nonneg hg
  calc
    |(∑ x ∈ s, f x) - ∑ x ∈ s, g x| ≤
        |(∑ x ∈ s, f x)| + |(∑ x ∈ s, g x)| := abs_sub _ _
    _ = (∑ x ∈ s, f x) + ∑ x ∈ s, g x := by
      rw [abs_of_nonneg hfs, abs_of_nonneg hgs]
    _ = ∑ x ∈ s, (f x + g x) := by rw [Finset.sum_add_distrib]

/-- The full literal upper discrepancy is at most the proved beta-core
discrepancy plus the nonnegative mass of the common complement. -/
theorem upper_full_discrepancy_le (N beta : ℕ) :
    |upperRoughCountMeanSum N - upperPrimeProductPartialMain N| ≤
      |(∑ r ∈ upperAggregateBetaCore N beta,
          upperRoughWeightedTerm N r) -
        ∑ r ∈ upperAggregateBetaCore N beta,
          upperPrimeWeightedTerm N r| +
      ∑ r ∈ upperAggregateBetaComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r) := by
  rw [upperRoughCountMeanSum_eq_complement_add_core,
    upperPrimeProductPartialMain_eq_complement_add_core]
  let CR : ℝ := ∑ r ∈ upperAggregateBetaCore N beta,
    upperRoughWeightedTerm N r
  let CP : ℝ := ∑ r ∈ upperAggregateBetaCore N beta,
    upperPrimeWeightedTerm N r
  let ER : ℝ := ∑ r ∈ upperAggregateBetaComplement N beta,
    upperRoughWeightedTerm N r
  let EP : ℝ := ∑ r ∈ upperAggregateBetaComplement N beta,
    upperPrimeWeightedTerm N r
  have hcomplement : |ER - EP| ≤
      ∑ r ∈ upperAggregateBetaComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r) := by
    dsimp [ER, EP]
    exact abs_sum_sub_sum_le_sum_add _ _ _
      (fun r hr ↦ upperRoughWeightedTerm_nonneg N r)
      (fun r hr ↦ upperPrimeWeightedTerm_nonneg N r)
  change |(ER + CR) - (EP + CP)| ≤
    |CR - CP| + ∑ r ∈ upperAggregateBetaComplement N beta,
      (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r)
  rw [show (ER + CR) - (EP + CP) = (CR - CP) + (ER - EP) by ring]
  calc
    |(CR - CP) + (ER - EP)| ≤ |CR - CP| + |ER - EP| := abs_add_le _ _
    _ ≤ |CR - CP| + ∑ r ∈ upperAggregateBetaComplement N beta,
        (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r) := by
      apply add_le_add
      · exact le_rfl
      · exact hcomplement

/-! ## Unconditional upper mean -/

/-- The exact upper rough-count mean differs from the exact moving
prime-product partial main term by at most a uniform multiple of `N`. -/
theorem upperRoughCountMeanSum_hasLinearError_primeProduct :
    HasLinearError upperRoughCountMeanSum upperPrimeProductPartialMain := by
  obtain ⟨beta, hbeta, N₀, hcore⟩ :=
    eventually_upperAggregateBetaCore_discrepancy_le_linear
  obtain ⟨K, hK, hcomplement⟩ :=
    upperAggregateBetaComplement_total_le beta hbeta
  let A : ℝ := 8 * (∑' b : ℕ, aggregateShellEnvelope b) + 2
  have hT : 0 ≤ ∑' b : ℕ, aggregateShellEnvelope b :=
    tsum_nonneg aggregateShellEnvelope_nonneg
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  refine ⟨A + K, add_nonneg hA hK, N₀, ?_⟩
  intro N hN
  have hcore' :
      |(∑ r ∈ upperAggregateBetaCore N beta,
          upperRoughWeightedTerm N r) -
        ∑ r ∈ upperAggregateBetaCore N beta,
          upperPrimeWeightedTerm N r| ≤ A * N := by
    simpa [A, upperRoughWeightedTerm, upperPrimeWeightedTerm] using hcore N hN
  calc
    |upperRoughCountMeanSum N - upperPrimeProductPartialMain N| ≤
        |(∑ r ∈ upperAggregateBetaCore N beta,
            upperRoughWeightedTerm N r) -
          ∑ r ∈ upperAggregateBetaCore N beta,
            upperPrimeWeightedTerm N r| +
        ∑ r ∈ upperAggregateBetaComplement N beta,
          (upperRoughWeightedTerm N r + upperPrimeWeightedTerm N r) :=
      upper_full_discrepancy_le N beta
    _ ≤ A * N + K * N := add_le_add hcore' (hcomplement N)
    _ = (A + K) * N := by ring

/-- Unconditional construction of the aggregate upper-sieve discrepancy
contract used by the paper-facing upper-mean assembly. -/
theorem aggregateUpperRoughSieveDiscrepancy_unconditional :
    AggregateUpperRoughSieveDiscrepancy := by
  have h : HasLinearError upperRoughCountMeanSum
      upperMovingMertensPartialMain :=
    upperRoughCountMeanSum_hasLinearError_primeProduct.trans_main
      upperPrimeProductPartialMain_hasLinearError_moving
  simpa [AggregateUpperRoughSieveDiscrepancy, HasLinearError] using h

/-- Unconditional paper-facing form of `prop:upper`: the exact bounded-dual
residual mean equals `e^{-γ} N log log N` up to a uniform linear error. -/
theorem upperMean_unconditional :
    HasLinearError upperResidualPartialSum erdosAverageMainTerm :=
  upperMean_of_aggregateUpperRoughSieveDiscrepancy
    aggregateUpperRoughSieveDiscrepancy_unconditional

end

end ErdosAverageCertificates
