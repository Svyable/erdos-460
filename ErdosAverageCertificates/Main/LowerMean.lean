module
public import ErdosAverageCertificates.Main.AverageOrderAssembly
public import ErdosAverageCertificates.Main.MeanIdentities
public import ErdosAverageCertificates.Analytic.RoughRecursion
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Tactic

@[expose] public section


/-!
# Lower-mean Mertens model and assembly target

This module proves the complete Mertens/model side of the paper's
`prop:lower`.  The sole remaining analytic input is exposed as the finite,
endpoint-explicit proposition `AggregateRoughSieveDiscrepancy`; it is a theorem
argument, not an ambient assumption.  Consequently the assembly theorem below
is intentionally conditional until a lower/fundamental sieve proves that
proposition.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- The exact real rough-count sum occurring after changing variables. -/
noncomputable def roughCountMeanSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 N,
    (roughCount (N - d) d : ℝ) / (d : ℝ)

/-- Real form of the exact finite identity behind `prop:lower`. -/
theorem selfRoughPartialSum_eq_roughCountMeanSum (N : ℕ) :
    selfRoughPartialSum N = roughCountMeanSum N := by
  unfold selfRoughPartialSum selfRoughSum roughCountMeanSum
  rw [← Rat.cast_sum, selfRough_mean_exact]
  push_cast
  rfl

/-- The elementary density model suggested by finite Eratosthenes sieving. -/
noncomputable def roughDensityModel (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 N, primeMertensProduct d / (d : ℝ)

private noncomputable def invMulLog (x : ℝ) : ℝ :=
  1 / (x * Real.log x)

private noncomputable def invMulLogSq (x : ℝ) : ℝ :=
  1 / (x * Real.log x ^ 2)

private lemma invMulLog_antitone :
    AntitoneOn invMulLog (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  apply one_div_le_one_div_of_le (mul_pos ha0 hla)
  exact mul_le_mul hab hlab hla.le hb0.le

private lemma invMulLogSq_antitone :
    AntitoneOn invMulLogSq (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := hla.trans_le (Real.log_le_log ha0 hab)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hsq : Real.log a ^ 2 ≤ Real.log b ^ 2 := by nlinarith
  apply one_div_le_one_div_of_le (mul_pos ha0 (sq_pos_of_pos hla))
  exact mul_le_mul hab hsq (sq_nonneg _) hb0.le

private lemma integral_invMulLog {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, invMulLog t =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
  simpa only [invMulLog] using Mertens.integral_one_div_mul_log hx

private lemma hasDerivAt_neg_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (invMulLogSq x) x := by
  convert! (Real.hasDerivAt_inv_log (by linarith : x ≠ 0)
    (by linarith : x ≠ 1) (by linarith : x ≠ -1)).neg using 1
  unfold invMulLogSq
  field

private lemma integral_invMulLogSq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, invMulLogSq t =
      1 / Real.log 2 - 1 / Real.log x := by
  rw [show 1 / Real.log 2 - 1 / Real.log x =
    -(Real.log x)⁻¹ - (-(Real.log 2)⁻¹) by simp [one_div]; ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ => -(Real.log t)⁻¹) hx
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    fun_prop
  · intro t ht
    exact hasDerivAt_neg_inv_log (by linarith [ht.1])
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero _ hlog)
    apply ContinuousAt.continuousWithinAt
    unfold invMulLogSq
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden

private lemma invMulLog_sum_sub_loglog_abs_le {N : ℕ} (hN : 2 ≤ N) :
    |(∑ d ∈ Finset.Icc 2 N, invMulLog d) -
        (Real.log (Real.log N) - Real.log (Real.log 2))| ≤ invMulLog 2 := by
  let S : ℝ := ∑ d ∈ Finset.Icc 2 N, invMulLog d
  let L : ℝ := Real.log (Real.log N) - Real.log (Real.log 2)
  have hanti : AntitoneOn invMulLog (Set.Icc (2 : ℝ) (N : ℝ)) :=
    invMulLog_antitone.mono Set.Icc_subset_Ici_self
  have hnonneg (d : ℕ) (hd : d ∈ Finset.Icc 2 N) : 0 ≤ invMulLog d := by
    have hd2 := (Finset.mem_Icc.mp hd).1
    unfold invMulLog
    positivity
  have hlower : L ≤ S := by
    have hint := hanti.integral_le_sum_Ico hN
    norm_num only [Nat.cast_ofNat] at hint
    rw [integral_invMulLog (x := (N : ℝ)) (by exact_mod_cast hN)] at hint
    change L ≤ S
    exact hint.trans <| Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Icc_self) (fun d hd _ ↦ hnonneg d hd)
  have hdecomp : Finset.Icc 2 N =
      insert 2 ((Finset.Ico 2 N).image (fun d ↦ d + 1)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · intro hd
      by_cases hd2 : d = 2
      · exact Or.inl hd2
      · exact Or.inr ⟨d - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨le_rfl, hN⟩
      · omega
  have hupper : S ≤ invMulLog 2 + L := by
    have hsum := hanti.sum_le_integral_Ico hN
    norm_num only [Nat.cast_ofNat] at hsum
    rw [integral_invMulLog (x := (N : ℝ)) (by exact_mod_cast hN)] at hsum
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

private lemma invMulLogSq_sum_le {N : ℕ} (hN : 2 ≤ N) :
    (∑ d ∈ Finset.Icc 2 N, invMulLogSq d) ≤
      invMulLogSq 2 + 1 / Real.log 2 := by
  have hanti : AntitoneOn invMulLogSq (Set.Icc (2 : ℝ) (N : ℝ)) :=
    invMulLogSq_antitone.mono Set.Icc_subset_Ici_self
  have hdecomp : Finset.Icc 2 N =
      insert 2 ((Finset.Ico 2 N).image (fun d ↦ d + 1)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · intro hd
      by_cases hd2 : d = 2
      · exact Or.inl hd2
      · exact Or.inr ⟨d - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨le_rfl, hN⟩
      · omega
  have hsum := hanti.sum_le_integral_Ico hN
  norm_num only [Nat.cast_ofNat] at hsum
  rw [integral_invMulLogSq (x := (N : ℝ)) (by exact_mod_cast hN)] at hsum
  rw [hdecomp, Finset.sum_insert]
  · rw [Finset.sum_image]
    · norm_num only [Nat.cast_ofNat] at hsum ⊢
      calc
        invMulLogSq 2 + ∑ x ∈ Finset.Ico 2 N,
            invMulLogSq ((x + 1 : ℕ) : ℝ) ≤
            invMulLogSq 2 +
              (1 / Real.log 2 - 1 / Real.log N) := by linarith
        _ ≤ invMulLogSq 2 + 1 / Real.log 2 := by
          have hlog : 0 < Real.log (N : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < N by omega))
          have : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
          linarith
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  · simp

private lemma exists_mertensE3_nat_abs_le_one :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → |Mertens.E₃ (d : ℝ)| ≤ 1 := by
  have hlim : Filter.Tendsto Mertens.E₃ Filter.atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hlimNat : Filter.Tendsto (fun d : ℕ ↦ Mertens.E₃ (d : ℝ))
      Filter.atTop (nhds 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp hlimNat) 1 zero_lt_one
  refine ⟨D, fun d hd ↦ ?_⟩
  have := hD d hd
  rw [Real.dist_eq, sub_zero] at this
  exact this.le

private lemma primeMertens_term_error {d : ℕ} (hd : 2 ≤ d)
    (hsmall : |Mertens.E₃ (d : ℝ)| ≤ 1) :
    |primeMertensProduct d / (d : ℝ) -
        Real.exp (-Real.eulerMascheroniConstant) * invMulLog d| ≤
      (2 * Real.exp (-Real.eulerMascheroniConstant) *
          thirdMertensErrorConstant) * invMulLogSq d := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hlog : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hc : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hE := thirdMertensErrorConstant_spec (x := (d : ℝ))
    (by exact_mod_cast hd)
  have hexp := Real.abs_exp_sub_one_le hsmall
  rw [primeMertensProduct_eq_exp_error hd]
  have hid :
      (Real.exp (-Real.eulerMascheroniConstant) *
            Real.exp (Mertens.E₃ (d : ℝ)) / Real.log d) / (d : ℝ) -
          Real.exp (-Real.eulerMascheroniConstant) * invMulLog d =
        (Real.exp (-Real.eulerMascheroniConstant) /
            ((d : ℝ) * Real.log d)) *
          (Real.exp (Mertens.E₃ (d : ℝ)) - 1) := by
    unfold invMulLog
    field_simp
  rw [hid, abs_mul, abs_of_pos (div_pos hc (mul_pos hd0 hlog))]
  calc
    Real.exp (-Real.eulerMascheroniConstant) /
          ((d : ℝ) * Real.log d) *
        |Real.exp (Mertens.E₃ (d : ℝ)) - 1| ≤
      Real.exp (-Real.eulerMascheroniConstant) /
          ((d : ℝ) * Real.log d) *
        (2 * |Mertens.E₃ (d : ℝ)|) := by
      gcongr
    _ ≤ Real.exp (-Real.eulerMascheroniConstant) /
          ((d : ℝ) * Real.log d) *
        (2 * (thirdMertensErrorConstant / Real.log d)) := by
      gcongr
    _ = (2 * Real.exp (-Real.eulerMascheroniConstant) *
          thirdMertensErrorConstant) * invMulLogSq d := by
      unfold invMulLogSq
      field_simp

private noncomputable def densityErrorTerm (d : ℕ) : ℝ :=
  primeMertensProduct d / (d : ℝ) -
    Real.exp (-Real.eulerMascheroniConstant) * invMulLog d

private noncomputable def densityTailCoefficient : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant) *
    thirdMertensErrorConstant

private lemma densityTailCoefficient_nonneg : 0 ≤ densityTailCoefficient := by
  unfold densityTailCoefficient
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    thirdMertensErrorConstant_nonneg

private lemma exists_density_model_vs_kernel_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 2 ≤ N →
      |roughDensityModel N -
          Real.exp (-Real.eulerMascheroniConstant) *
            (∑ d ∈ Finset.Icc 2 N, invMulLog d)| ≤ B := by
  obtain ⟨D, hD⟩ := exists_mertensE3_nat_abs_le_one
  let D' := max 2 D
  let B₀ : ℝ := ∑ d ∈ Finset.Ico 2 D', |densityErrorTerm d|
  let B₁ : ℝ := densityTailCoefficient *
    (invMulLogSq 2 + 1 / Real.log 2)
  refine ⟨B₀ + B₁, add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg densityTailCoefficient_nonneg ?_), ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hf2 : 0 ≤ invMulLogSq 2 := by
      unfold invMulLogSq
      positivity
    positivity
  · intro N hN
    have hrewrite :
        roughDensityModel N -
            Real.exp (-Real.eulerMascheroniConstant) *
              (∑ d ∈ Finset.Icc 2 N, invMulLog d) =
          ∑ d ∈ Finset.Icc 2 N, densityErrorTerm d := by
      unfold roughDensityModel densityErrorTerm
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hrewrite]
    calc
      |∑ d ∈ Finset.Icc 2 N, densityErrorTerm d| ≤
          ∑ d ∈ Finset.Icc 2 N, |densityErrorTerm d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 2 N,
          if d < D' then |densityErrorTerm d|
          else densityTailCoefficient * invMulLogSq d := by
        apply Finset.sum_le_sum
        intro d hd
        split_ifs with hdD
        · exact le_rfl
        · unfold densityErrorTerm densityTailCoefficient
          exact primeMertens_term_error (Finset.mem_Icc.mp hd).1
            (hD d (le_trans (le_max_right 2 D) (le_of_not_gt hdD)))
      _ = (∑ d ∈ (Finset.Icc 2 N).filter (· < D'),
            |densityErrorTerm d|) +
          ∑ d ∈ (Finset.Icc 2 N).filter (fun d ↦ ¬d < D'),
            densityTailCoefficient * invMulLogSq d := by
        rw [Finset.sum_ite]
      _ ≤ B₀ + B₁ := by
        apply add_le_add
        · unfold B₀
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            have hd' := Finset.mem_filter.mp hd
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hd'.1).1, hd'.2⟩
          · intro d _ _
            exact abs_nonneg _
        · unfold B₁
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ densityTailCoefficient_nonneg
          calc
            (∑ d ∈ (Finset.Icc 2 N).filter (fun d ↦ ¬d < D'),
                invMulLogSq d) ≤
              ∑ d ∈ Finset.Icc 2 N, invMulLogSq d := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · exact Finset.filter_subset _ _
                · intro d hd _
                  have hd2 := (Finset.mem_Icc.mp hd).1
                  unfold invMulLogSq
                  positivity
            _ ≤ invMulLogSq 2 + 1 / Real.log 2 :=
              invMulLogSq_sum_le hN

private lemma exists_density_model_loglog_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 2 ≤ N →
      |roughDensityModel N -
          Real.exp (-Real.eulerMascheroniConstant) *
            Real.log (Real.log N)| ≤ B := by
  obtain ⟨B₀, hB₀, hmodel⟩ := exists_density_model_vs_kernel_bound
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  let B : ℝ := B₀ + c * invMulLog 2 + |c * Real.log (Real.log 2)|
  refine ⟨B, ?_, ?_⟩
  · unfold B
    exact add_nonneg (add_nonneg hB₀ (mul_nonneg (Real.exp_pos _).le (by
      unfold invMulLog
      positivity))) (abs_nonneg _)
  · intro N hN
    have hkernel := invMulLog_sum_sub_loglog_abs_le hN
    have hc : 0 ≤ c := (Real.exp_pos _).le
    have hscaled :
        |c * (∑ d ∈ Finset.Icc 2 N, invMulLog d) -
            c * (Real.log (Real.log N) - Real.log (Real.log 2))| ≤
          c * invMulLog 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hkernel hc
    have hmodel' := hmodel N hN
    change |roughDensityModel N - c * Real.log (Real.log N)| ≤ B
    unfold B
    calc
      |roughDensityModel N - c * Real.log (Real.log N)| =
          |(roughDensityModel N -
              c * (∑ d ∈ Finset.Icc 2 N, invMulLog d)) +
            (c * (∑ d ∈ Finset.Icc 2 N, invMulLog d) -
              c * (Real.log (Real.log N) - Real.log (Real.log 2))) -
            c * Real.log (Real.log 2)| := by congr 1 ; ring
      _ ≤ |roughDensityModel N -
              c * (∑ d ∈ Finset.Icc 2 N, invMulLog d)| +
            |c * (∑ d ∈ Finset.Icc 2 N, invMulLog d) -
              c * (Real.log (Real.log N) - Real.log (Real.log 2))| +
            |c * Real.log (Real.log 2)| := by
        let A : ℝ := roughDensityModel N -
          c * (∑ d ∈ Finset.Icc 2 N, invMulLog d)
        let K : ℝ := c * (∑ d ∈ Finset.Icc 2 N, invMulLog d) -
          c * (Real.log (Real.log N) - Real.log (Real.log 2))
        let C : ℝ := c * Real.log (Real.log 2)
        change |A + K - C| ≤ |A| + |K| + |C|
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_three A K (-C)
      _ ≤ B₀ + c * invMulLog 2 + |c * Real.log (Real.log 2)| := by
        gcongr

/-- The density-model partial main term. -/
noncomputable def roughDensityPartialMain (N : ℕ) : ℝ :=
  (N : ℝ) * roughDensityModel N

/-- The proved Mertens density model already has the exact paper main term
with a linear error after multiplication by `N`. -/
theorem roughDensityPartialMain_hasLinearError :
    HasLinearError roughDensityPartialMain
      erdosAverageMainTerm := by
  obtain ⟨B, hB, hmodel⟩ := exists_density_model_loglog_bound
  refine ⟨B, hB, 2, ?_⟩
  intro N hN
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hm := hmodel N hN
  unfold roughDensityPartialMain erdosAverageMainTerm
  rw [show (N : ℝ) * roughDensityModel N -
      Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
        Real.log (Real.log N) =
      (N : ℝ) * (roughDensityModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log N)) by ring, abs_mul, abs_of_nonneg hNR]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hm hNR

/-! ## Exact remaining sieve contract and conditional assembly -/

/-- The load-bearing aggregate lower-sieve estimate, stated without hidden
asymptotic notation.  Its first sum has exactly the paper's distances
`1 ≤ d < N`; its comparison model has exactly `2 ≤ d ≤ N` and is multiplied
by `N`.  The omitted `d = 1` model term and the extra endpoint `d = N` cost
only linear error, which is deliberately absorbed here.

This proposition is not assumed globally.  A later lower/fundamental-sieve
module must construct a proof and pass it to the assembly theorem. -/
def AggregateRoughSieveDiscrepancy : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |roughCountMeanSum N - roughDensityPartialMain N| ≤ C * N

/-- The explicit aggregate sieve contract is exactly the linear-error bridge
from the finite rough-count mean to the Mertens density model. -/
theorem selfRough_hasLinearError_density_of_aggregateDiscrepancy
    (h : AggregateRoughSieveDiscrepancy) :
    HasLinearError selfRoughPartialSum roughDensityPartialMain := by
  rcases h with ⟨C, hC, N₀, hN⟩
  refine ⟨C, hC, N₀, fun N hN₀ ↦ ?_⟩
  rw [selfRoughPartialSum_eq_roughCountMeanSum]
  exact hN N hN₀

/-- Conditional assembly target for `prop:lower`.  Every Mertens and finite
summation ingredient is proved above; the only argument is the named
aggregate lower-sieve discrepancy. -/
theorem lowerMean_of_aggregateRoughSieveDiscrepancy
    (h : AggregateRoughSieveDiscrepancy) :
    HasLinearError selfRoughPartialSum erdosAverageMainTerm :=
  (selfRough_hasLinearError_density_of_aggregateDiscrepancy h).trans_main
    roughDensityPartialMain_hasLinearError

end

end ErdosAverageCertificates
