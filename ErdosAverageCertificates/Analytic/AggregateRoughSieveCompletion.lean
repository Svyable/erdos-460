module
public import ErdosAverageCertificates.Analytic.AggregateRoughSieve

@[expose] public section


/-!
# Completion of the multiscale aggregate rough sieve

This module bounds the complement of the multiscale beta core, reconciles the
finite endpoint conventions in the exact mean and density model, and proves
the paper's aggregate lower-sieve discrepancy unconditionally.
-/

open scoped BigOperators Topology

namespace ErdosAverageCertificates

noncomputable section

/-- Distances in the exact lower mean that lie outside the initial beta core. -/
def aggregateBetaComplement (N beta : ℕ) : Finset ℕ :=
  Finset.Ico 1 N \ aggregateBetaCore N beta

/-- The fixed lower-cutoff portion of the complement. -/
def aggregateBetaComplementLow (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaComplement N beta).filter
    (fun d ↦ d ≤ 2 ^ (2 * beta - 1))

/-- Complementary distances above the fixed lower beta cutoff. -/
def aggregateBetaComplementNonlow (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaComplement N beta).filter
    (fun d ↦ 2 ^ (2 * beta - 1) < d)

/-- The nonlow complement up to the half-way endpoint. -/
def aggregateBetaComplementTransition (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaComplementNonlow N beta).filter (fun d ↦ d ≤ N / 2)

/-- The terminal complement strictly beyond the half-way endpoint. -/
def aggregateBetaComplementHigh (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaComplementNonlow N beta).filter (fun d ↦ N / 2 < d)

@[simp] theorem mem_aggregateBetaComplement {N beta d : ℕ} :
    d ∈ aggregateBetaComplement N beta ↔
      1 ≤ d ∧ d < N ∧ d ∉ aggregateBetaCore N beta := by
  simp [aggregateBetaComplement, and_assoc]

@[simp] theorem mem_aggregateBetaComplementLow {N beta d : ℕ} :
    d ∈ aggregateBetaComplementLow N beta ↔
      d ∈ aggregateBetaComplement N beta ∧
        d ≤ 2 ^ (2 * beta - 1) := by
  simp [aggregateBetaComplementLow]

@[simp] theorem mem_aggregateBetaComplementNonlow {N beta d : ℕ} :
    d ∈ aggregateBetaComplementNonlow N beta ↔
      d ∈ aggregateBetaComplement N beta ∧
        2 ^ (2 * beta - 1) < d := by
  simp [aggregateBetaComplementNonlow]

@[simp] theorem mem_aggregateBetaComplementTransition {N beta d : ℕ} :
    d ∈ aggregateBetaComplementTransition N beta ↔
      d ∈ aggregateBetaComplement N beta ∧
        2 ^ (2 * beta - 1) < d ∧ d ≤ N / 2 := by
  simp [aggregateBetaComplementTransition, and_assoc]

@[simp] theorem mem_aggregateBetaComplementHigh {N beta d : ℕ} :
    d ∈ aggregateBetaComplementHigh N beta ↔
      d ∈ aggregateBetaComplement N beta ∧
        2 ^ (2 * beta - 1) < d ∧ N / 2 < d := by
  simp [aggregateBetaComplementHigh, and_assoc]

theorem aggregateBetaComplement_sum_eq_low_add_transition_add_high
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ aggregateBetaComplement N beta, f d) =
      (∑ d ∈ aggregateBetaComplementLow N beta, f d) +
      (∑ d ∈ aggregateBetaComplementTransition N beta, f d) +
      (∑ d ∈ aggregateBetaComplementHigh N beta, f d) := by
  have hlow := Finset.sum_filter_add_sum_filter_not
    (aggregateBetaComplement N beta)
    (fun d ↦ d ≤ 2 ^ (2 * beta - 1)) f
  have hhalf := Finset.sum_filter_add_sum_filter_not
    (aggregateBetaComplementNonlow N beta) (fun d ↦ d ≤ N / 2) f
  have hnonlow :
      (aggregateBetaComplement N beta).filter
          (fun d ↦ ¬d ≤ 2 ^ (2 * beta - 1)) =
        aggregateBetaComplementNonlow N beta := by
    ext d
    simp
  have hhigh :
      (aggregateBetaComplementNonlow N beta).filter
          (fun d ↦ ¬d ≤ N / 2) =
        aggregateBetaComplementHigh N beta := by
    ext d
    simp [and_assoc]
  rw [hnonlow] at hlow
  rw [hhigh] at hhalf
  change (∑ d ∈ aggregateBetaComplementLow N beta, f d) +
      (∑ d ∈ aggregateBetaComplementNonlow N beta, f d) =
        ∑ d ∈ aggregateBetaComplement N beta, f d at hlow
  change (∑ d ∈ aggregateBetaComplementTransition N beta, f d) +
      (∑ d ∈ aggregateBetaComplementHigh N beta, f d) =
        ∑ d ∈ aggregateBetaComplementNonlow N beta, f d at hhalf
  linarith

theorem roughCount_le_self (x y : ℕ) : roughCount x y ≤ x := by
  rw [roughCount_eq_card]
  calc
    (roughSet x y).card ≤ (Finset.Icc 1 x).card :=
      Finset.card_le_card (by
        intro m hm
        exact Finset.mem_Icc.mpr ⟨(mem_roughSet.mp hm).1,
          (mem_roughSet.mp hm).2.1⟩)
    _ = x := by simp

theorem aggregateBetaComplementLow_card_le (N beta : ℕ) :
    (aggregateBetaComplementLow N beta).card ≤
      2 ^ (2 * beta - 1) + 1 := by
  have hsub : aggregateBetaComplementLow N beta ⊆
      Finset.range (2 ^ (2 * beta - 1) + 1) := by
    intro d hd
    exact Finset.mem_range.mpr (by
      have := (mem_aggregateBetaComplementLow.mp hd).2
      omega)
  simpa using Finset.card_le_card hsub

theorem aggregateBetaComplementLow_roughSum_le (N beta : ℕ) :
    (∑ d ∈ aggregateBetaComplementLow N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
      (2 ^ (2 * beta - 1) + 1 : ℕ) * (N : ℝ) := by
  calc
    (∑ d ∈ aggregateBetaComplementLow N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
        ∑ _d ∈ aggregateBetaComplementLow N beta, (N : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd1 := (mem_aggregateBetaComplement.mp
        (mem_aggregateBetaComplementLow.mp hd).1).1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      rw [div_le_iff₀ hdpos]
      have hrough : (roughCount (N - d) d : ℝ) ≤ N := by
        exact_mod_cast (roughCount_le_self (N - d) d |>.trans (Nat.sub_le _ _))
      calc
        (roughCount (N - d) d : ℝ) ≤ N := hrough
        _ ≤ (N : ℝ) * (d : ℝ) := by
          nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd1]
    _ = ((aggregateBetaComplementLow N beta).card : ℝ) * N := by simp
    _ ≤ (2 ^ (2 * beta - 1) + 1 : ℕ) * (N : ℝ) := by
      gcongr
      exact_mod_cast aggregateBetaComplementLow_card_le N beta

theorem aggregateBetaComplementLow_modelSum_le (N beta : ℕ) :
    (N : ℝ) * (∑ d ∈ aggregateBetaComplementLow N beta,
      primeMertensProduct d / (d : ℝ)) ≤
      (2 ^ (2 * beta - 1) + 1 : ℕ) * (N : ℝ) := by
  rw [Finset.mul_sum]
  calc
    (∑ d ∈ aggregateBetaComplementLow N beta,
      (N : ℝ) * (primeMertensProduct d / (d : ℝ))) ≤
        ∑ _d ∈ aggregateBetaComplementLow N beta, (N : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd1 := (mem_aggregateBetaComplement.mp
        (mem_aggregateBetaComplementLow.mp hd).1).1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hfrac : primeMertensProduct d / (d : ℝ) ≤ 1 := by
        rw [div_le_one hdpos]
        exact (primeMertensProduct_le_one_all d).trans
          (by exact_mod_cast hd1)
      have hNnonneg : (0 : ℝ) ≤ N := by positivity
      calc
        (N : ℝ) * (primeMertensProduct d / (d : ℝ)) ≤
            (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac hNnonneg
        _ = N := mul_one _
    _ = ((aggregateBetaComplementLow N beta).card : ℝ) * N := by simp
    _ ≤ (2 ^ (2 * beta - 1) + 1 : ℕ) * (N : ℝ) := by
      gcongr
      exact_mod_cast aggregateBetaComplementLow_card_le N beta

theorem aggregateBetaComplementHigh_card_le (N beta : ℕ) :
    (aggregateBetaComplementHigh N beta).card ≤ N := by
  have hsub : aggregateBetaComplementHigh N beta ⊆ Finset.range N := by
    intro d hd
    exact Finset.mem_range.mpr
      (mem_aggregateBetaComplement.mp
        (mem_aggregateBetaComplementHigh.mp hd).1).2.1
  simpa using Finset.card_le_card hsub

theorem aggregateBetaComplementHigh_roughSum_le (N beta : ℕ) :
    (∑ d ∈ aggregateBetaComplementHigh N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤ N := by
  calc
    (∑ d ∈ aggregateBetaComplementHigh N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
        ∑ _d ∈ aggregateBetaComplementHigh N beta, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := mem_aggregateBetaComplementHigh.mp hd
      have hd1 := (mem_aggregateBetaComplement.mp hd'.1).1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      rw [div_le_one hdpos]
      exact_mod_cast (roughCount_le_self (N - d) d |>.trans (by omega))
    _ = ((aggregateBetaComplementHigh N beta).card : ℝ) := by simp
    _ ≤ (N : ℝ) := by
      exact_mod_cast aggregateBetaComplementHigh_card_le N beta

theorem aggregateBetaComplementHigh_modelSum_le (N beta : ℕ) :
    (N : ℝ) * (∑ d ∈ aggregateBetaComplementHigh N beta,
      primeMertensProduct d / (d : ℝ)) ≤ 2 * N := by
  rw [Finset.mul_sum]
  calc
    (∑ d ∈ aggregateBetaComplementHigh N beta,
      (N : ℝ) * (primeMertensProduct d / (d : ℝ))) ≤
        ∑ _d ∈ aggregateBetaComplementHigh N beta, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := mem_aggregateBetaComplementHigh.mp hd
      have hd1 := (mem_aggregateBetaComplement.mp hd'.1).1
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      rw [show (N : ℝ) * (primeMertensProduct d / (d : ℝ)) =
          ((N : ℝ) * primeMertensProduct d) / (d : ℝ) by ring,
        div_le_iff₀ hdpos]
      have hV := primeMertensProduct_le_one_all d
      have hNV : (N : ℝ) * primeMertensProduct d ≤ N :=
        mul_le_of_le_one_right (by positivity) hV
      have hNdNat : N ≤ 2 * d := by omega
      have hNd : (N : ℝ) ≤ 2 * d := by exact_mod_cast hNdNat
      nlinarith
    _ = 2 * ((aggregateBetaComplementHigh N beta).card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * (N : ℝ) := by
      gcongr
      exact_mod_cast aggregateBetaComplementHigh_card_le N beta

/-- The power exponent `1 / (4 * beta)` governing the transition window. -/
noncomputable def aggregateComplementDelta (beta : ℕ) : ℝ :=
  (((4 * beta : ℕ) : ℝ))⁻¹

theorem aggregateComplementDelta_pos {beta : ℕ} (hbeta : 1 ≤ beta) :
    0 < aggregateComplementDelta beta := by
  unfold aggregateComplementDelta
  positivity

theorem aggregateComplementDelta_le_quarter {beta : ℕ}
    (hbeta : 1 ≤ beta) : aggregateComplementDelta beta ≤ 1 / 4 := by
  unfold aggregateComplementDelta
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    (by exact_mod_cast (show 4 ≤ 4 * beta by omega))

theorem aggregateBetaComplementTransition_power_failure
    {N beta d : ℕ} (hbeta : 2 ≤ beta)
    (hd : d ∈ aggregateBetaComplementTransition N beta) :
    N < d ^ (4 * beta) := by
  have hd' := mem_aggregateBetaComplementTransition.mp hd
  have hD8 : 8 ≤ 2 ^ (2 * beta - 1) := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * beta - 1) :=
        pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
  by_contra hpow
  apply (mem_aggregateBetaComplement.mp hd'.1).2.2
  apply mem_aggregateBetaCore.mpr
  exact ⟨by omega, hd'.2.2, hd'.2.1, Nat.le_of_not_gt hpow⟩

theorem aggregateBetaComplementTransition_subset_buchstab
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    aggregateBetaComplementTransition N beta ⊆
      buchstabTransitionWindow (aggregateComplementDelta beta) N := by
  intro d hd
  have hd' := mem_aggregateBetaComplementTransition.mp hd
  have hD8 : 8 ≤ 2 ^ (2 * beta - 1) := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * beta - 1) :=
        pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
  have hpowNat := aggregateBetaComplementTransition_power_failure hbeta hd
  have hkpos : (0 : ℝ) < ((4 * beta : ℕ) : ℝ) := by positivity
  have hNnonneg : (0 : ℝ) ≤ N := by positivity
  have hdnonneg : (0 : ℝ) ≤ d := by positivity
  have hpow : (N : ℝ) ^ aggregateComplementDelta beta < (d : ℝ) := by
    unfold aggregateComplementDelta
    rw [Real.rpow_inv_lt_iff_of_pos hNnonneg hdnonneg hkpos,
      Real.rpow_natCast]
    exact_mod_cast hpowNat
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hd'.2.2⟩, hpow⟩

theorem aggregateBetaComplementTransition_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (∑ d ∈ aggregateBetaComplementTransition N beta,
      buchstabInvMulLog d) ≤
      Real.log (2 / aggregateComplementDelta beta) := by
  have hsub := aggregateBetaComplementTransition_subset_buchstab
    (N := N) hbeta
  calc
    (∑ d ∈ aggregateBetaComplementTransition N beta,
      buchstabInvMulLog d) ≤
        ∑ d ∈ buchstabTransitionWindow (aggregateComplementDelta beta) N,
          buchstabInvMulLog d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      have hd3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact buchstabInvMulLog_nonneg_of_three_le (by exact_mod_cast hd3)
    _ ≤ Real.log (2 / aggregateComplementDelta beta) :=
      transition_logDensitySum_le (aggregateComplementDelta_pos (by omega))
        (aggregateComplementDelta_le_quarter (by omega)) hN hpow

theorem aggregateBetaComplementTransition_invSum_le
    (N beta : ℕ) :
    (∑ d ∈ aggregateBetaComplementTransition N beta, (d : ℝ)⁻¹) ≤
      1 + Real.log N := by
  calc
    (∑ d ∈ aggregateBetaComplementTransition N beta, (d : ℝ)⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have hc := mem_aggregateBetaComplement.mp
          (mem_aggregateBetaComplementTransition.mp hd).1
        exact Finset.mem_Icc.mpr ⟨hc.1, hc.2.1.le⟩
      · intro d _ _
        positivity
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

theorem one_add_log_nat_le_nat {N : ℕ} (hN : 1 ≤ N) :
    1 + Real.log N ≤ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_le_sub_one_of_pos hNpos
  linarith

theorem aggregateBetaComplementTransition_roughSum_le
    {C : ℝ} (hC : 0 ≤ C)
    (hrough : ∀ x y : ℕ, 2 ≤ y →
      (roughCount x y : ℝ) ≤ C * ((x : ℝ) / Real.log y) + 1)
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (∑ d ∈ aggregateBetaComplementTransition N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
      (C * Real.log (2 / aggregateComplementDelta beta) + 1) * N := by
  have hpoint : ∀ d ∈ aggregateBetaComplementTransition N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ) ≤
        C * (N : ℝ) * buchstabInvMulLog d + (d : ℝ)⁻¹ := by
    intro d hd
    have hd' := mem_aggregateBetaComplementTransition.mp hd
    have hD8 : 8 ≤ 2 ^ (2 * beta - 1) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * beta - 1) :=
          pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
    have hd2 : 2 ≤ d := by omega
    have hdpos : (0 : ℝ) < d := by positivity
    have hlog : 0 < Real.log (d : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have hsub : (((N - d : ℕ) : ℝ) ≤ (N : ℝ)) := by
      exact_mod_cast Nat.sub_le N d
    have hmain : C * (((N - d : ℕ) : ℝ) / Real.log d) ≤
        C * ((N : ℝ) / Real.log d) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsub hlog.le) hC
    calc
      (roughCount (N - d) d : ℝ) / (d : ℝ) ≤
          (C * (((N - d : ℕ) : ℝ) / Real.log d) + 1) /
            (d : ℝ) :=
        div_le_div_of_nonneg_right (hrough (N - d) d hd2) hdpos.le
      _ ≤ (C * ((N : ℝ) / Real.log d) + 1) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hdpos.le
      _ = C * (N : ℝ) * buchstabInvMulLog d + (d : ℝ)⁻¹ := by
        unfold buchstabInvMulLog
        field_simp
  calc
    (∑ d ∈ aggregateBetaComplementTransition N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
        ∑ d ∈ aggregateBetaComplementTransition N beta,
          (C * (N : ℝ) * buchstabInvMulLog d + (d : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro d hd
      exact hpoint d hd
    _ = C * (N : ℝ) *
          (∑ d ∈ aggregateBetaComplementTransition N beta,
            buchstabInvMulLog d) +
        (∑ d ∈ aggregateBetaComplementTransition N beta,
          (d : ℝ)⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C * (N : ℝ) *
          Real.log (2 / aggregateComplementDelta beta) + N := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (aggregateBetaComplementTransition_logDensity_le hbeta hN hpow)
          (mul_nonneg hC (by positivity)))
        ((aggregateBetaComplementTransition_invSum_le N beta).trans
          (one_add_log_nat_le_nat (by omega)))
    _ = (C * Real.log (2 / aggregateComplementDelta beta) + 1) * N := by
      ring

theorem aggregateBetaComplementTransition_modelSum_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (N : ℝ) * (∑ d ∈ aggregateBetaComplementTransition N beta,
      primeMertensProduct d / (d : ℝ)) ≤
      (primeProductUpperConstant *
        Real.log (2 / aggregateComplementDelta beta)) * N := by
  rw [Finset.mul_sum]
  calc
    (∑ d ∈ aggregateBetaComplementTransition N beta,
      (N : ℝ) * (primeMertensProduct d / (d : ℝ))) ≤
        ∑ d ∈ aggregateBetaComplementTransition N beta,
          (N : ℝ) * primeProductUpperConstant * buchstabInvMulLog d := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := mem_aggregateBetaComplementTransition.mp hd
      have hD8 : 8 ≤ 2 ^ (2 * beta - 1) := by
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (2 * beta - 1) :=
            pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
      have hd2 : 2 ≤ d := by omega
      have hdpos : (0 : ℝ) < d := by positivity
      have hlog : 0 < Real.log (d : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      have hV := primeMertensProduct_le hd2
      unfold buchstabInvMulLog
      have hfrac : primeMertensProduct d / (d : ℝ) ≤
          primeProductUpperConstant * (1 / ((d : ℝ) * Real.log d)) := by
        calc
          primeMertensProduct d / (d : ℝ) ≤
              (primeProductUpperConstant / Real.log d) / (d : ℝ) :=
            div_le_div_of_nonneg_right hV hdpos.le
          _ = primeProductUpperConstant *
              (1 / ((d : ℝ) * Real.log d)) := by field_simp
      have hmul := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg N)
      simpa only [mul_assoc] using hmul
    _ = (N : ℝ) * primeProductUpperConstant *
        (∑ d ∈ aggregateBetaComplementTransition N beta,
          buchstabInvMulLog d) := by
      rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * primeProductUpperConstant *
        Real.log (2 / aggregateComplementDelta beta) := by
      exact mul_le_mul_of_nonneg_left
        (aggregateBetaComplementTransition_logDensity_le hbeta hN hpow)
        (mul_nonneg (by positivity) primeProductUpperConstant_pos.le)
    _ = (primeProductUpperConstant *
        Real.log (2 / aggregateComplementDelta beta)) * N := by ring

theorem aggregateBetaComplement_roughSum_le
    {C : ℝ} (hC : 0 ≤ C)
    (hrough : ∀ x y : ℕ, 2 ≤ y →
      (roughCount x y : ℝ) ≤ C * ((x : ℝ) / Real.log y) + 1)
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (∑ d ∈ aggregateBetaComplement N beta,
      (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
      ((2 ^ (2 * beta - 1) + 1 : ℕ) +
        C * Real.log (2 / aggregateComplementDelta beta) + 2) * N := by
  rw [aggregateBetaComplement_sum_eq_low_add_transition_add_high]
  calc
    (∑ d ∈ aggregateBetaComplementLow N beta,
        (roughCount (N - d) d : ℝ) / (d : ℝ)) +
      (∑ d ∈ aggregateBetaComplementTransition N beta,
        (roughCount (N - d) d : ℝ) / (d : ℝ)) +
      (∑ d ∈ aggregateBetaComplementHigh N beta,
        (roughCount (N - d) d : ℝ) / (d : ℝ)) ≤
        ((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) * N +
        (C * Real.log (2 / aggregateComplementDelta beta) + 1) * N +
        N := add_le_add
          (add_le_add (aggregateBetaComplementLow_roughSum_le N beta)
            (aggregateBetaComplementTransition_roughSum_le hC hrough
              hbeta hN hpow))
          (aggregateBetaComplementHigh_roughSum_le N beta)
    _ = ((2 ^ (2 * beta - 1) + 1 : ℕ) +
        C * Real.log (2 / aggregateComplementDelta beta) + 2) * N := by
      push_cast
      ring

theorem aggregateBetaComplement_modelSum_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (N : ℝ) * (∑ d ∈ aggregateBetaComplement N beta,
      primeMertensProduct d / (d : ℝ)) ≤
      ((2 ^ (2 * beta - 1) + 1 : ℕ) +
        primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta) + 2) * N := by
  rw [aggregateBetaComplement_sum_eq_low_add_transition_add_high,
    mul_add, mul_add]
  calc
    (N : ℝ) *
          (∑ d ∈ aggregateBetaComplementLow N beta,
            primeMertensProduct d / (d : ℝ)) +
      (N : ℝ) *
          (∑ d ∈ aggregateBetaComplementTransition N beta,
            primeMertensProduct d / (d : ℝ)) +
      (N : ℝ) *
          (∑ d ∈ aggregateBetaComplementHigh N beta,
            primeMertensProduct d / (d : ℝ)) ≤
        ((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) * N +
        (primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta)) * N +
        2 * N := add_le_add
          (add_le_add (aggregateBetaComplementLow_modelSum_le N beta)
            (aggregateBetaComplementTransition_modelSum_le hbeta hN hpow))
          (aggregateBetaComplementHigh_modelSum_le N beta)
    _ = ((2 ^ (2 * beta - 1) + 1 : ℕ) +
        primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta) + 2) * N := by
      push_cast
      ring

/-- The density-model range outside the initial beta core, with its literal
closed upper endpoint. -/
def aggregateDensityComplement (N beta : ℕ) : Finset ℕ :=
  Finset.Icc 2 N \ aggregateBetaCore N beta

theorem aggregateDensityComplement_subset
    {N beta : ℕ} :
    aggregateDensityComplement N beta ⊆
      aggregateBetaComplement N beta ∪ {N} := by
  intro d hd
  have hd' := Finset.mem_sdiff.mp hd
  have hdIcc := Finset.mem_Icc.mp hd'.1
  by_cases hdN : d = N
  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hdN)
  · apply Finset.mem_union_left
    exact mem_aggregateBetaComplement.mpr
      ⟨by omega, by omega, hd'.2⟩

theorem aggregateDensityComplement_modelSum_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    (N : ℝ) * (∑ d ∈ aggregateDensityComplement N beta,
      primeMertensProduct d / (d : ℝ)) ≤
      (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
        primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta) + 3) * N := by
  have hnonneg : ∀ d ∈ aggregateBetaComplement N beta ∪ {N},
      d ∉ aggregateDensityComplement N beta →
      0 ≤ primeMertensProduct d / (d : ℝ) := by
    intro d hd _
    have hdpos : (0 : ℝ) < d := by
      rcases Finset.mem_union.mp hd with hc | hNmem
      · exact_mod_cast (mem_aggregateBetaComplement.mp hc).1
      · simp at hNmem
        subst d
        positivity
    exact div_nonneg (primeMertensProduct_nonneg_all d) hdpos.le
  have hsubsetSum :
      (∑ d ∈ aggregateDensityComplement N beta,
          primeMertensProduct d / (d : ℝ)) ≤
        ∑ d ∈ aggregateBetaComplement N beta ∪ {N},
          primeMertensProduct d / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg aggregateDensityComplement_subset hnonneg
  have hNnot : N ∉ aggregateBetaComplement N beta := by
    simp [aggregateBetaComplement]
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hNnot)] at hsubsetSum
  simp only [Finset.sum_singleton] at hsubsetSum
  have hmul := mul_le_mul_of_nonneg_left hsubsetSum (Nat.cast_nonneg N)
  calc
    (N : ℝ) * (∑ d ∈ aggregateDensityComplement N beta,
      primeMertensProduct d / (d : ℝ)) ≤
        (N : ℝ) * (∑ d ∈ aggregateBetaComplement N beta,
          primeMertensProduct d / (d : ℝ)) +
        (N : ℝ) * (primeMertensProduct N / (N : ℝ)) := by
      simpa [mul_add] using hmul
    _ ≤ (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
          primeProductUpperConstant *
            Real.log (2 / aggregateComplementDelta beta) + 2) * N + N := by
      apply add_le_add (aggregateBetaComplement_modelSum_le hbeta hN hpow)
      have hNpos : (0 : ℝ) < N := by positivity
      rw [show (N : ℝ) * (primeMertensProduct N / (N : ℝ)) =
        primeMertensProduct N by field_simp]
      exact (primeMertensProduct_le_one_all N).trans
        (by exact_mod_cast (show 1 ≤ N by omega))
    _ = (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
        primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta) + 3) * N := by ring

theorem aggregateBetaCore_subset_meanRange {N beta : ℕ} :
    aggregateBetaCore N beta ⊆ Finset.Ico 1 N := by
  intro d hd
  have hd' := mem_aggregateBetaCore.mp hd
  exact Finset.mem_Ico.mpr ⟨by omega, by
    have hNpos : 0 < N := by omega
    exact hd'.2.1.trans_lt (Nat.div_lt_self hNpos (by norm_num))⟩

theorem aggregateBetaCore_subset_densityRange {N beta : ℕ} :
    aggregateBetaCore N beta ⊆ Finset.Icc 2 N := by
  intro d hd
  have hd' := mem_aggregateBetaCore.mp hd
  exact Finset.mem_Icc.mpr ⟨by omega, hd'.2.1.trans (Nat.div_le_self N 2)⟩

theorem aggregate_full_discrepancy_le
    {C : ℝ} (hC : 0 ≤ C)
    (hrough : ∀ x y : ℕ, 2 ≤ y →
      (roughCount x y : ℝ) ≤ C * ((x : ℝ) / Real.log y) + 1)
    {N beta : ℕ} (hbeta : 2 ≤ beta)
    (hratio : ∀ b : ℕ, beta ≤ b →
      2 * longBetaStopRatio b (b - 1) ≤ 1)
    (hgeometric : ∀ b : ℕ, beta ≤ b →
      aggregateBetaRelativeError b ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (b - 1))
    (hN : 4 ≤ N)
    (hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta) :
    |roughCountMeanSum N - roughDensityPartialMain N| ≤
      (N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N +
      ((2 ^ (2 * beta - 1) + 1 : ℕ) +
        C * Real.log (2 / aggregateComplementDelta beta) + 2) * N +
      (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
        primeProductUpperConstant *
          Real.log (2 / aggregateComplementDelta beta) + 3) * N := by
  let r : ℕ → ℝ := fun d ↦
    (roughCount (N - d) d : ℝ) / (d : ℝ)
  let m : ℕ → ℝ := fun d ↦ primeMertensProduct d / (d : ℝ)
  have hrsplit := Finset.sum_sdiff
    (aggregateBetaCore_subset_meanRange (N := N) (beta := beta)) (f := r)
  have hmsplit := Finset.sum_sdiff
    (aggregateBetaCore_subset_densityRange (N := N) (beta := beta)) (f := m)
  have hrEq : roughCountMeanSum N =
      (∑ d ∈ aggregateBetaComplement N beta, r d) +
      ∑ d ∈ aggregateBetaCore N beta, r d := by
    unfold roughCountMeanSum aggregateBetaComplement
    exact hrsplit.symm
  have hmEq : roughDensityPartialMain N = (N : ℝ) *
      ((∑ d ∈ aggregateDensityComplement N beta, m d) +
      ∑ d ∈ aggregateBetaCore N beta, m d) := by
    unfold roughDensityPartialMain roughDensityModel aggregateDensityComplement
    rw [hmsplit]
  rw [hrEq, hmEq]
  have hrearrange :
      ((∑ d ∈ aggregateBetaComplement N beta, r d) +
          ∑ d ∈ aggregateBetaCore N beta, r d) -
        (N : ℝ) *
          ((∑ d ∈ aggregateDensityComplement N beta, m d) +
            ∑ d ∈ aggregateBetaCore N beta, m d) =
      ((∑ d ∈ aggregateBetaCore N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateBetaCore N beta, m d) +
      ((∑ d ∈ aggregateBetaComplement N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d) := by
    ring
  rw [hrearrange]
  have hrNonneg : 0 ≤ ∑ d ∈ aggregateBetaComplement N beta, r d := by
    apply Finset.sum_nonneg
    intro d hd
    dsimp [r]
    exact div_nonneg (by positivity) (by positivity)
  have hmNonneg : 0 ≤
      (N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro d hd
    dsimp [m]
    have hd2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1
    exact div_nonneg (primeMertensProduct_nonneg_all d)
      (by exact_mod_cast (show 0 ≤ d by omega))
  calc
    |((∑ d ∈ aggregateBetaCore N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateBetaCore N beta, m d) +
      ((∑ d ∈ aggregateBetaComplement N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d)| ≤
      |(∑ d ∈ aggregateBetaCore N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateBetaCore N beta, m d| +
      |(∑ d ∈ aggregateBetaComplement N beta, r d) -
        (N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d| :=
      abs_add_le _ _
    _ ≤
      ((N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N) +
      ((∑ d ∈ aggregateBetaComplement N beta, r d) +
        (N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d) := by
      apply add_le_add
      · dsimp [r, m]
        exact aggregateBetaCore_discrepancy_le hbeta hratio hgeometric
      · have habs := abs_sub_le
          (∑ d ∈ aggregateBetaComplement N beta, r d) 0
          ((N : ℝ) * ∑ d ∈ aggregateDensityComplement N beta, m d)
        simpa [abs_of_nonneg hrNonneg, abs_of_nonneg hmNonneg] using habs
    _ ≤
      ((N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N) +
      (((2 ^ (2 * beta - 1) + 1 : ℕ) +
          C * Real.log (2 / aggregateComplementDelta beta) + 2) * N +
        (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
          primeProductUpperConstant *
            Real.log (2 / aggregateComplementDelta beta) + 3) * N) := by
      have hrbound : (∑ d ∈ aggregateBetaComplement N beta, r d) ≤
          ((2 ^ (2 * beta - 1) + 1 : ℕ) +
            C * Real.log (2 / aggregateComplementDelta beta) + 2) * N := by
        dsimp [r]
        exact aggregateBetaComplement_roughSum_le hC hrough hbeta hN hpow
      have hmbound : (N : ℝ) *
          (∑ d ∈ aggregateDensityComplement N beta, m d) ≤
          (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
            primeProductUpperConstant *
              Real.log (2 / aggregateComplementDelta beta) + 3) * N := by
        dsimp [m]
        exact aggregateDensityComplement_modelSum_le hbeta hN hpow
      exact add_le_add_right (add_le_add hrbound hmbound)
        ((N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
          Real.sqrt N * (1 + Real.log N) ^ 2 + N)
    _ = _ := by ring

theorem aggregateRoughSieveDiscrepancy_unconditional :
    AggregateRoughSieveDiscrepancy := by
  obtain ⟨C, hCpos, hrough⟩ := exists_roughCount_globalUpperConstant
  obtain ⟨beta, hbeta, hgeometric⟩ :=
    exists_aggregateBeta_geometric_threshold
  let delta : ℝ := aggregateComplementDelta beta
  have hdeltaPos : 0 < delta := by
    dsimp [delta]
    exact aggregateComplementDelta_pos (by omega)
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    dsimp [delta]
    exact aggregateComplementDelta_le_quarter (by omega)
  have hpowTend : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ delta) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hdeltaPos).comp tendsto_natCast_atTop_atTop
  have hpowEventually : ∀ᶠ N : ℕ in Filter.atTop,
      4 ≤ (N : ℝ) ^ delta :=
    hpowTend.eventually (Filter.eventually_ge_atTop 4)
  obtain ⟨Npow, hNpow⟩ := Filter.eventually_atTop.mp hpowEventually
  obtain ⟨Nsqrt, hNsqrt⟩ := eventually_sqrt_mul_one_add_log_sq_le_nat
  let L : ℝ := Real.log (2 / delta)
  let D : ℝ := ((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ)
  let K : ℝ :=
    (∑' b : ℕ, aggregateShellEnvelope b) + 2 +
      (D + C * L + 2) +
      (D + primeProductUpperConstant * L + 3)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by
      rw [one_le_div hdeltaPos]
      linarith)
  have hT : 0 ≤ ∑' b : ℕ, aggregateShellEnvelope b :=
    tsum_nonneg aggregateShellEnvelope_nonneg
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    have hCL : 0 ≤ C * L := mul_nonneg hCpos.le hL
    have hPL : 0 ≤ primeProductUpperConstant * L :=
      mul_nonneg primeProductUpperConstant_pos.le hL
    positivity
  refine ⟨K, hK, max 4 (max Npow Nsqrt), ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left 4 (max Npow Nsqrt)).trans hN
  have hNpow' : Npow ≤ N :=
    (le_max_left Npow Nsqrt).trans (le_max_right 4 _ |>.trans hN)
  have hNsqrt' : Nsqrt ≤ N :=
    (le_max_right Npow Nsqrt).trans (le_max_right 4 _ |>.trans hN)
  have hpow : 4 ≤ (N : ℝ) ^ aggregateComplementDelta beta := by
    change 4 ≤ (N : ℝ) ^ delta
    exact hNpow N hNpow'
  have hfull := aggregate_full_discrepancy_le hCpos.le hrough hbeta
    (fun b hb ↦ (hgeometric b hb).1)
    (fun b hb ↦ (hgeometric b hb).2) hN4 hpow
  have hsqrt := hNsqrt N hNsqrt'
  calc
    |roughCountMeanSum N - roughDensityPartialMain N| ≤
        (N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
          Real.sqrt N * (1 + Real.log N) ^ 2 + N +
        ((2 ^ (2 * beta - 1) + 1 : ℕ) +
          C * Real.log (2 / aggregateComplementDelta beta) + 2) * N +
        (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
          primeProductUpperConstant *
            Real.log (2 / aggregateComplementDelta beta) + 3) * N := hfull
    _ ≤ (N : ℝ) * (∑' b : ℕ, aggregateShellEnvelope b) +
          N + N +
        ((2 ^ (2 * beta - 1) + 1 : ℕ) +
          C * Real.log (2 / aggregateComplementDelta beta) + 2) * N +
        (((2 ^ (2 * beta - 1) + 1 : ℕ) : ℝ) +
          primeProductUpperConstant *
            Real.log (2 / aggregateComplementDelta beta) + 3) * N := by
      linarith
    _ = K * N := by
      dsimp [K, D, L, delta]
      ring

/-- Unconditional paper-facing form of `prop:lower`: the exact self-rough
partial mean equals `e^{-γ} N log log N` up to a uniform linear error. -/
theorem lowerMean_unconditional :
    HasLinearError selfRoughPartialSum erdosAverageMainTerm :=
  lowerMean_of_aggregateRoughSieveDiscrepancy
    aggregateRoughSieveDiscrepancy_unconditional

end

end ErdosAverageCertificates
