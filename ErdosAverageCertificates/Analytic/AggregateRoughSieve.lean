module
public import ErdosAverageCertificates.Analytic.BuchstabSummation
public import ErdosAverageCertificates.Analytic.RoughAsymptotic
public import ErdosAverageCertificates.Analytic.GrowthBounds
public import ErdosAverageCertificates.Main.LowerMean
public import ErdosAverageCertificates.Certificates.PowerTail
public import Mathlib.Tactic

@[expose] public section


/-!
# Multiscale aggregate one-class sieve

This module builds the aggregate sieve estimate needed by the paper's lower
mean theorem.  A single fixed beta-sieve parameter leaves a relative error
whose logarithmic accumulation is too large.  The nested cores below instead
increase the beta parameter whenever both the lower prime cutoff and the CRT
level permit it.  Each resulting shell has bounded logarithmic density, while
the relative Rosser error decreases geometrically.
-/

open scoped BigOperators Topology
open Filter

namespace ErdosAverageCertificates

noncomputable section

/-- The relative error coefficient in the explicit one-class beta sieve. -/
noncomputable def aggregateBetaRelativeError (beta : ℕ) : ℝ :=
  4 * dimensionTwoEulerConstant *
    (longBetaStopRatio beta (beta - 1)) ^ (beta - 1)

/-- Distances where the beta sieve has a square-root-sized CRT remainder. -/
def aggregateBetaCore (N beta : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (N / 2)).filter fun d ↦
    2 ^ (2 * beta - 1) < d ∧ d ^ (4 * beta) ≤ N

@[simp]
theorem mem_aggregateBetaCore {N beta d : ℕ} :
    d ∈ aggregateBetaCore N beta ↔
      3 ≤ d ∧ d ≤ N / 2 ∧
        2 ^ (2 * beta - 1) < d ∧ d ^ (4 * beta) ≤ N := by
  simp [aggregateBetaCore, and_assoc]

/-- The shell on which `beta` is valid but `beta + 1` is not. -/
def aggregateBetaShell (N beta : ℕ) : Finset ℕ :=
  aggregateBetaCore N beta \ aggregateBetaCore N (beta + 1)

/-- Increasing the beta parameter shrinks the valid core. -/
theorem aggregateBetaCore_succ_subset {N beta : ℕ} :
    aggregateBetaCore N (beta + 1) ⊆ aggregateBetaCore N beta := by
  intro d hd
  have hd' := mem_aggregateBetaCore.mp hd
  apply mem_aggregateBetaCore.mpr
  refine ⟨hd'.1, hd'.2.1, ?_, ?_⟩
  · have hexp : 2 * beta - 1 ≤ 2 * (beta + 1) - 1 := by omega
    exact (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) hexp).trans_lt hd'.2.2.1
  · have hdOne : 1 ≤ d := by omega
    have hexp : 4 * beta ≤ 4 * (beta + 1) := by omega
    exact (pow_le_pow_right' hdOne hexp).trans hd'.2.2.2

@[simp]
theorem mem_aggregateBetaShell {N beta d : ℕ} :
    d ∈ aggregateBetaShell N beta ↔
      d ∈ aggregateBetaCore N beta ∧ d ∉ aggregateBetaCore N (beta + 1) := by
  simp [aggregateBetaShell]

/-- Failure of the next core occurs at one of its two moving boundaries. -/
theorem mem_aggregateBetaShell_boundary {N beta d : ℕ}
    (hd : d ∈ aggregateBetaShell N beta) :
    d ≤ 2 ^ (2 * (beta + 1) - 1) ∨
      N < d ^ (4 * (beta + 1)) := by
  have hcore := (mem_aggregateBetaShell.mp hd).1
  have hnext := (mem_aggregateBetaShell.mp hd).2
  by_cases hlower : d ≤ 2 ^ (2 * (beta + 1) - 1)
  · exact Or.inl hlower
  · right
    by_contra hupper
    apply hnext
    have hcore' := mem_aggregateBetaCore.mp hcore
    exact mem_aggregateBetaCore.mpr
      ⟨hcore'.1, hcore'.2.1, Nat.lt_of_not_ge hlower, Nat.le_of_not_gt hupper⟩

/-- Every sufficiently deep core is empty, giving a finite shell partition. -/
theorem aggregateBetaCore_eq_empty_of_N_lt_two_pow
    {N beta : ℕ} (hN : N < 2 ^ (2 * beta - 1)) :
    aggregateBetaCore N beta = ∅ := by
  ext d
  constructor
  · intro hd
    have hd' := mem_aggregateBetaCore.mp hd
    have : False := by omega
    exact this.elim
  · intro hd
    simp at hd

/-- Beyond an absolute beta threshold the Rosser ratio is at most one quarter,
and hence the relative coefficient has an explicit geometric majorant. -/
theorem exists_aggregateBeta_geometric_threshold :
    ∃ beta0 : ℕ, 2 ≤ beta0 ∧ ∀ beta : ℕ, beta0 ≤ beta →
      2 * longBetaStopRatio beta (beta - 1) ≤ 1 ∧
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1) := by
  obtain ⟨n0, hn0⟩ :=
    (Metric.tendsto_atTop.mp tendsto_longBetaStopRatio_diagonal)
      (1 / 4) (by norm_num)
  let beta0 := n0 + 2
  refine ⟨beta0, by dsimp [beta0]; omega, ?_⟩
  intro beta hbeta
  let n := beta - 2
  have hn0n : n0 ≤ n := by
    dsimp [n, beta0] at hbeta ⊢
    omega
  have hbetaEq : n + 2 = beta := by
    dsimp [n]
    omega
  have hbetaPredEq : n + 1 = beta - 1 := by
    dsimp [n]
    omega
  have hratioNonneg :
      0 ≤ longBetaStopRatio beta (beta - 1) :=
    longBetaStopRatio_nonneg (by omega) (by omega)
  have hdist := hn0 n hn0n
  have hratioLt : longBetaStopRatio beta (beta - 1) < 1 / 4 := by
    change dist (longBetaStopRatio (n + 2) (n + 1)) 0 < 1 / 4 at hdist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (longBetaStopRatio_nonneg (by omega) (by omega))] at hdist
    simpa only [hbetaEq, hbetaPredEq] using hdist
  constructor
  · linarith
  · unfold aggregateBetaRelativeError
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
    exact pow_le_pow_left₀ hratioNonneg hratioLt.le _

/-- The part of a beta shell lost through the next lower-cutoff condition. -/
def aggregateBetaLowShell (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaShell N beta).filter fun d ↦
    d ≤ 2 ^ (2 * (beta + 1) - 1)

/-- The complementary part of a beta shell; its next upper-power condition
must fail. -/
def aggregateBetaHighShell (N beta : ℕ) : Finset ℕ :=
  (aggregateBetaShell N beta).filter fun d ↦
    ¬d ≤ 2 ^ (2 * (beta + 1) - 1)

/-- Membership in the high shell forces failure of the next upper-power
condition. -/
theorem mem_aggregateBetaHighShell_upper_failure
    {N beta d : ℕ} (hd : d ∈ aggregateBetaHighShell N beta) :
    N < d ^ (4 * (beta + 1)) := by
  have hd' := Finset.mem_filter.mp hd
  rcases mem_aggregateBetaShell_boundary hd'.1 with hl | hu
  · exact (hd'.2 hl).elim
  · exact hu

/-- Exact low/high decomposition of a shell sum. -/
theorem aggregateBetaShell_sum_eq_low_add_high
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ aggregateBetaShell N beta, f d) =
      (∑ d ∈ aggregateBetaLowShell N beta, f d) +
        ∑ d ∈ aggregateBetaHighShell N beta, f d := by
  unfold aggregateBetaLowShell aggregateBetaHighShell
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The low-boundary part of every shell has uniformly bounded logarithmic
density. -/
theorem aggregateBetaLowShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ d ∈ aggregateBetaLowShell N beta, buchstabInvMulLog d) ≤
      Real.log 3 := by
  let A : ℕ := 2 ^ (2 * beta - 1) + 1
  let B : ℕ := 2 ^ (2 * (beta + 1) - 1)
  have hA : 4 ≤ A := by
    dsimp [A]
    have hexp : 3 ≤ 2 * beta - 1 := by omega
    have hp : 2 ^ 3 ≤ 2 ^ (2 * beta - 1) :=
      pow_le_pow_right' (by norm_num) hexp
    omega
  have hAB : A ≤ B := by
    dsimp [A, B]
    have hpow : 2 ^ (2 * beta - 1) * 4 =
        2 ^ (2 * (beta + 1) - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    omega
  have hsubset : aggregateBetaLowShell N beta ⊆ Finset.Icc A B := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hcore := (mem_aggregateBetaShell.mp hd'.1).1
    have hcore' := mem_aggregateBetaCore.mp hcore
    exact Finset.mem_Icc.mpr ⟨by dsimp [A]; omega, by simpa [B] using hd'.2⟩
  have hnonneg : ∀ d ∈ Finset.Icc A B,
      d ∉ aggregateBetaLowShell N beta → 0 ≤ buchstabInvMulLog d := by
    intro d hd _
    have hdA := (Finset.mem_Icc.mp hd).1
    have hd3 : 3 ≤ d := (show 3 ≤ A by omega).trans hdA
    exact buchstabInvMulLog_nonneg_of_three_le (by exact_mod_cast hd3)
  calc
    (∑ d ∈ aggregateBetaLowShell N beta, buchstabInvMulLog d) ≤
        ∑ d ∈ Finset.Icc A B, buchstabInvMulLog d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
    _ ≤ Real.log (Real.log B) -
        Real.log (Real.log ((A - 1 : ℕ) : ℝ)) :=
      sum_buchstabInvMulLog_Icc_le_loglog_sub hA hAB
    _ ≤ Real.log 3 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hAminus : A - 1 = 2 ^ (2 * beta - 1) := by
        simp [A]
      have hlogLow : Real.log ((A - 1 : ℕ) : ℝ) =
          (2 * beta - 1 : ℕ) * Real.log 2 := by
        rw [hAminus, Nat.cast_pow, Real.log_pow]
        norm_num
      have hlogHigh : Real.log (B : ℝ) =
          (2 * (beta + 1) - 1 : ℕ) * Real.log 2 := by
        dsimp [B]
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      rw [hlogLow, hlogHigh]
      have hratio :
          ((2 * (beta + 1) - 1 : ℕ) : ℝ) ≤
            3 * ((2 * beta - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (beta + 1) - 1 ≤
          3 * (2 * beta - 1) by omega)
      have hlogRatio :
          Real.log (((2 * (beta + 1) - 1 : ℕ) : ℝ) * Real.log 2) ≤
            Real.log (3 * (((2 * beta - 1 : ℕ) : ℝ) * Real.log 2)) := by
        have hhighNat : 0 < 2 * (beta + 1) - 1 := by omega
        have hhigh : (0 : ℝ) < ((2 * (beta + 1) - 1 : ℕ) : ℝ) := by
          exact_mod_cast hhighNat
        apply Real.log_le_log
        · exact mul_pos hhigh hlog2
        · calc
            ((2 * (beta + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤
                (3 * ((2 * beta - 1 : ℕ) : ℝ)) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hratio hlog2.le
            _ = 3 * (((2 * beta - 1 : ℕ) : ℝ) * Real.log 2) := by ring
      have hlowNat : 0 < 2 * beta - 1 := by omega
      have hlow : (0 : ℝ) < ((2 * beta - 1 : ℕ) : ℝ) := by
        exact_mod_cast hlowNat
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
        (mul_ne_zero hlow.ne' hlog2.ne')] at hlogRatio
      linarith

/-- Reciprocal power used to embed the high boundary of a beta shell into a
Buchstab transition window. -/
noncomputable def aggregateHighDelta (beta : ℕ) : ℝ :=
  ((4 * (beta + 1) : ℕ) : ℝ)⁻¹

/-- The high-boundary part of a beta shell lies in the corresponding
real-power transition window. -/
theorem aggregateBetaHighShell_subset_transition
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    aggregateBetaHighShell N beta ⊆
      buchstabTransitionWindow (aggregateHighDelta beta) N := by
  intro d hd
  have hdFilter := Finset.mem_filter.mp hd
  have hcore := (mem_aggregateBetaShell.mp hdFilter.1).1
  have hcore' := mem_aggregateBetaCore.mp hcore
  have hupper := mem_aggregateBetaHighShell_upper_failure hd
  have hkpos : (0 : ℝ) < ((4 * (beta + 1) : ℕ) : ℝ) := by positivity
  have hupperR : (N : ℝ) <
      (d : ℝ) ^ (((4 * (beta + 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hupper
  have hpowLt : (N : ℝ) ^ aggregateHighDelta beta < (d : ℝ) := by
    unfold aggregateHighDelta
    exact (Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) hkpos).2 hupperR
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hcore'.1, hcore'.2.1⟩, hpowLt⟩

/-- A nonempty beta core forces the associated transition cutoff to be at
least four. -/
theorem four_rpow_le_of_aggregateBetaCore_nonempty
    {N beta : ℕ} (hbeta : 2 ≤ beta)
    (hne : (aggregateBetaCore N beta).Nonempty) :
    (4 : ℝ) ≤ (N : ℝ) ^ aggregateHighDelta beta := by
  obtain ⟨d, hd⟩ := hne
  have hd' := mem_aggregateBetaCore.mp hd
  let k : ℕ := 4 * (beta + 1)
  have hkposNat : 0 < k := by dsimp [k]; omega
  have hexp : 2 * k ≤ (2 * beta - 1) * (4 * beta) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbeta
    dsimp [k]
    ring_nf
    have hsub : 4 + t * 2 - 1 = 3 + 2 * t := by omega
    rw [hsub]
    nlinarith [Nat.zero_le (t * t)]
  have hfourPow : 4 ^ k ≤ N := by
    calc
      4 ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ ((2 * beta - 1) * (4 * beta)) :=
        pow_le_pow_right' (by norm_num) hexp
      _ = (2 ^ (2 * beta - 1)) ^ (4 * beta) := by
        rw [pow_mul]
      _ ≤ d ^ (4 * beta) :=
        Nat.pow_le_pow_left hd'.2.2.1.le _
      _ ≤ N := hd'.2.2.2
  have hfourPowR : (4 : ℝ) ^ (k : ℝ) ≤ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hfourPow
  unfold aggregateHighDelta
  change (4 : ℝ) ≤ (N : ℝ) ^ (((4 * (beta + 1) : ℕ) : ℝ))⁻¹
  have hk : (k : ℝ) = ((4 * (beta + 1) : ℕ) : ℝ) := by rfl
  rw [← hk]
  exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0 : ℝ) < k)).2 hfourPowR

/-- The high-boundary part of a shell also has an explicit logarithmic-density
bound.  Its mild `log beta` growth is harmless against the geometric Rosser
coefficient. -/
theorem aggregateBetaHighShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ d ∈ aggregateBetaHighShell N beta, buchstabInvMulLog d) ≤
      Real.log (8 * (beta + 1 : ℕ)) := by
  by_cases hne : (aggregateBetaHighShell N beta).Nonempty
  · have hcoreNe : (aggregateBetaCore N beta).Nonempty := by
      obtain ⟨d, hd⟩ := hne
      exact ⟨d, (mem_aggregateBetaShell.mp (Finset.mem_filter.mp hd).1).1⟩
    have hpow := four_rpow_le_of_aggregateBetaCore_nonempty hbeta hcoreNe
    have hdelta0 : 0 < aggregateHighDelta beta := by
      unfold aggregateHighDelta
      positivity
    have hdelta : aggregateHighDelta beta ≤ 1 / 4 := by
      unfold aggregateHighDelta
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast (show 4 ≤ 4 * (beta + 1) by omega))
    have hN4 : 4 ≤ N := by
      have hNpos : (0 : ℝ) < N := by
        obtain ⟨d, hd⟩ := hcoreNe
        have hd' := mem_aggregateBetaCore.mp hd
        have hp : 0 < d ^ (4 * beta) := pow_pos (by omega) _
        exact_mod_cast hp.trans_le hd'.2.2.2
      have hNgeOne : (1 : ℝ) ≤ N := by
        have hNnat : 0 < N := by exact_mod_cast hNpos
        exact_mod_cast hNnat
      have hpowLeN : (N : ℝ) ^ aggregateHighDelta beta ≤ (N : ℝ) := by
        have hdeltaOne : aggregateHighDelta beta ≤ 1 :=
          hdelta.trans (by norm_num)
        simpa using Real.rpow_le_rpow_of_exponent_le hNgeOne hdeltaOne
      exact_mod_cast hpow.trans hpowLeN
    have hsubset := aggregateBetaHighShell_subset_transition (N := N) hbeta
    have hnonneg : ∀ d ∈ buchstabTransitionWindow (aggregateHighDelta beta) N,
        d ∉ aggregateBetaHighShell N beta → 0 ≤ buchstabInvMulLog d := by
      intro d hd _
      have hd3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact buchstabInvMulLog_nonneg_of_three_le (by exact_mod_cast hd3)
    calc
      (∑ d ∈ aggregateBetaHighShell N beta, buchstabInvMulLog d) ≤
          ∑ d ∈ buchstabTransitionWindow (aggregateHighDelta beta) N,
            buchstabInvMulLog d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
      _ ≤ Real.log (2 / aggregateHighDelta beta) :=
        transition_logDensitySum_le hdelta0 hdelta hN4 hpow
      _ = Real.log (8 * (beta + 1 : ℕ)) := by
        unfold aggregateHighDelta
        congr 1
        push_cast
        field_simp
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty]
    exact Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 8 * (beta + 1) by omega))

/-! ## Pointwise sieve error on a core -/

/-- The finite Mertens product is nonnegative at every natural cutoff. -/
theorem primeMertensProduct_nonneg_all (d : ℕ) :
    0 ≤ primeMertensProduct d := by
  unfold primeMertensProduct
  apply Finset.prod_nonneg
  intro p hp
  have hp' := (mem_primesUpTo.mp hp).1
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  exact sub_nonneg.mpr (by
    rw [div_le_one (by positivity : (0 : ℝ) < p)]
    exact_mod_cast hp'.one_le)

/-- The finite Mertens product never exceeds one. -/
theorem primeMertensProduct_le_one_all (d : ℕ) :
    primeMertensProduct d ≤ 1 := by
  unfold primeMertensProduct
  apply Finset.prod_le_one₀
  · intro p hp
    have hp' := (mem_primesUpTo.mp hp).1
    exact sub_nonneg.mpr (by
      rw [div_le_one (by exact_mod_cast hp'.pos : (0 : ℝ) < p)]
      exact_mod_cast hp'.one_le)
  · intro p hp
    exact sub_le_self 1 (by positivity)

/-- The explicit CRT remainder in the one-class beta sieve. -/
noncomputable def aggregateBetaAdditiveError (d beta : ℕ) : ℝ :=
  (d ^ (2 * beta) : ℝ) * (1 + Real.log (d ^ (2 * beta) : ℕ))

/-- Corewise comparison of the exact weighted rough count with the common
Mertens model.  The three terms are respectively the relative Rosser error,
the CRT remainder, and the cost of replacing `N-d` by `N`. -/
theorem roughCount_core_pointwise_error
    {N beta d : ℕ} (hbeta : 2 ≤ beta)
    (hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1)
    (hd : d ∈ aggregateBetaCore N beta) :
    |(roughCount (N - d) d : ℝ) / (d : ℝ) -
        (N : ℝ) * primeMertensProduct d / (d : ℝ)| ≤
      (N : ℝ) * aggregateBetaRelativeError beta *
          primeProductUpperConstant * buchstabInvMulLog d +
        aggregateBetaAdditiveError d beta / (d : ℝ) +
          primeMertensProduct d := by
  have hd' := mem_aggregateBetaCore.mp hd
  have hd3 : 3 ≤ d := hd'.1
  have hd0 : (0 : ℝ) < d := by positivity
  have hlog : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hNsub : N - d ≤ N := Nat.sub_le N d
  have hfinite := roughCount_beta_geometric_bound (N - d) d beta hbeta
    hd'.2.2.1 hratio
  have hrelativeNonneg : 0 ≤ aggregateBetaRelativeError beta := by
    unfold aggregateBetaRelativeError
    exact mul_nonneg
      (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
      (pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _)
  have hV0 := primeMertensProduct_nonneg_all d
  have hVupper := primeMertensProduct_le (show 2 ≤ d by omega)
  have hsplit :
      (roughCount (N - d) d : ℝ) / (d : ℝ) -
          (N : ℝ) * primeMertensProduct d / (d : ℝ) =
        ((roughCount (N - d) d : ℝ) -
            ((N - d : ℕ) : ℝ) * primeMertensProduct d) / (d : ℝ) +
          ((((N - d : ℕ) : ℝ) - (N : ℝ)) *
            primeMertensProduct d) / (d : ℝ) := by ring
  rw [hsplit]
  calc
    |_ + _| ≤
        |((roughCount (N - d) d : ℝ) -
            ((N - d : ℕ) : ℝ) * primeMertensProduct d) / (d : ℝ)| +
          |((((N - d : ℕ) : ℝ) - (N : ℝ)) *
            primeMertensProduct d) / (d : ℝ)| := abs_add_le _ _
    _ =
        |(roughCount (N - d) d : ℝ) -
            ((N - d : ℕ) : ℝ) * primeMertensProduct d| / (d : ℝ) +
          |(((N - d : ℕ) : ℝ) - (N : ℝ)) *
            primeMertensProduct d| / (d : ℝ) := by
      rw [abs_div, abs_div, abs_of_pos hd0]
    _ ≤ ((((N - d : ℕ) : ℝ) * aggregateBetaRelativeError beta *
              primeMertensProduct d + aggregateBetaAdditiveError d beta) /
            (d : ℝ)) + primeMertensProduct d := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right (by
          simpa [aggregateBetaRelativeError, aggregateBetaAdditiveError,
            mul_assoc] using hfinite) hd0.le
      · rw [abs_mul, abs_of_nonneg hV0]
        have hdiff : |(((N - d : ℕ) : ℝ) - (N : ℝ))| ≤ (d : ℝ) := by
          have hcast : (((N - d : ℕ) : ℝ) ≤ (N : ℝ)) := by exact_mod_cast hNsub
          rw [abs_of_nonpos (sub_nonpos.mpr hcast), neg_sub,
            ← Nat.cast_sub hNsub]
          exact_mod_cast (show N - (N - d) ≤ d by omega)
        rw [div_le_iff₀ hd0]
        calc
          |((N - d : ℕ) : ℝ) - (N : ℝ)| * primeMertensProduct d ≤
              (d : ℝ) * primeMertensProduct d :=
            mul_le_mul_of_nonneg_right hdiff hV0
          _ = primeMertensProduct d * (d : ℝ) := by ring
    _ ≤ (N : ℝ) * aggregateBetaRelativeError beta *
          primeProductUpperConstant * buchstabInvMulLog d +
        aggregateBetaAdditiveError d beta / (d : ℝ) +
          primeMertensProduct d := by
      have hcastSub : (((N - d : ℕ) : ℝ) ≤ (N : ℝ)) := by exact_mod_cast hNsub
      have hrelative :
          (((N - d : ℕ) : ℝ) * aggregateBetaRelativeError beta *
                primeMertensProduct d) / (d : ℝ) ≤
            (N : ℝ) * aggregateBetaRelativeError beta *
              primeProductUpperConstant * buchstabInvMulLog d := by
        unfold buchstabInvMulLog
        calc
          (((N - d : ℕ) : ℝ) * aggregateBetaRelativeError beta *
                primeMertensProduct d) / (d : ℝ) ≤
              ((N : ℝ) * aggregateBetaRelativeError beta *
                primeMertensProduct d) / (d : ℝ) := by
            gcongr
          _ ≤ ((N : ℝ) * aggregateBetaRelativeError beta *
                (primeProductUpperConstant / Real.log d)) / (d : ℝ) := by
            gcongr
          _ = (N : ℝ) * aggregateBetaRelativeError beta *
                primeProductUpperConstant * (1 / ((d : ℝ) * Real.log d)) := by
            field_simp
      rw [add_div]
      linarith

/-- The full beta shell has logarithmic density controlled uniformly in the
ambient averaging parameter.  This is the sum of the fixed low boundary and
the moving high transition boundary. -/
theorem aggregateBetaShell_logDensity_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ d ∈ aggregateBetaShell N beta, buchstabInvMulLog d) ≤
      Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) := by
  rw [aggregateBetaShell_sum_eq_low_add_high]
  exact add_le_add
    (aggregateBetaLowShell_logDensity_le hbeta)
    (aggregateBetaHighShell_logDensity_le hbeta)

/-- Summing the relative part of the pointwise sieve error over one beta shell
costs only its logarithmic density. -/
theorem aggregateBetaShell_relativeErrorSum_le
    {N beta : ℕ} (hbeta : 2 ≤ beta) :
    (∑ d ∈ aggregateBetaShell N beta,
      (N : ℝ) * aggregateBetaRelativeError beta *
        primeProductUpperConstant * buchstabInvMulLog d) ≤
      (N : ℝ) * aggregateBetaRelativeError beta *
        primeProductUpperConstant *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) := by
  rw [← Finset.mul_sum]
  have hcoef : 0 ≤ (N : ℝ) * aggregateBetaRelativeError beta *
      primeProductUpperConstant := by
    exact mul_nonneg
      (mul_nonneg (by positivity) (by
        unfold aggregateBetaRelativeError
        exact mul_nonneg
          (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
          (pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _)))
      primeProductUpperConstant_pos.le
  exact mul_le_mul_of_nonneg_left
    (aggregateBetaShell_logDensity_le hbeta) hcoef

/-- A concrete summable envelope for every geometrically weighted shell. -/
noncomputable def aggregateShellEnvelope (beta : ℕ) : ℝ :=
  4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1) *
    primeProductUpperConstant *
      (Real.log 3 + Real.log (8 * (beta + 1 : ℕ)))

theorem aggregateShellEnvelope_nonneg (beta : ℕ) :
    0 ≤ aggregateShellEnvelope beta := by
  unfold aggregateShellEnvelope
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogBeta : 0 ≤ Real.log (8 * (beta + 1 : ℕ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * (beta + 1) by omega))
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
        (pow_nonneg (by norm_num) _)) primeProductUpperConstant_pos.le)
    (add_nonneg hlog3 hlogBeta)

private theorem log_nat_le_nat (n : ℕ) : Real.log (n : ℝ) ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have h := Real.log_le_sub_one_of_pos hn0
    linarith

theorem aggregateShellEnvelope_le_simple (beta : ℕ) :
    aggregateShellEnvelope beta ≤
      (4 * dimensionTwoEulerConstant * primeProductUpperConstant *
        (Real.log 3 + 16)) *
          ((beta : ℝ) + 1) * (1 / 4 : ℝ) ^ (beta - 1) := by
  have hlog : Real.log (8 * (beta + 1 : ℕ)) ≤
      ((8 * (beta + 1 : ℕ) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      log_nat_le_nat (8 * (beta + 1))
  have hlog' : Real.log (8 * (beta + 1 : ℕ)) ≤
      8 * ((beta : ℝ) + 1) := by
    norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hlog ⊢
    exact hlog
  have hbeta1 : (1 : ℝ) ≤ (beta : ℝ) + 1 := by
    exact_mod_cast (show 1 ≤ beta + 1 by omega)
  have hbracket :
      Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) ≤
        (Real.log 3 + 16) * ((beta : ℝ) + 1) := by
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    calc
      Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) ≤
          Real.log 3 + 8 * ((beta : ℝ) + 1) :=
            add_le_add_right hlog' (Real.log 3) |>.trans_eq (by ring)
      _ ≤ Real.log 3 * ((beta : ℝ) + 1) +
          16 * ((beta : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hbeta1 hlog3
        nlinarith
      _ = (Real.log 3 + 16) * ((beta : ℝ) + 1) := by ring
  unfold aggregateShellEnvelope
  have hnonneg : 0 ≤ 4 * dimensionTwoEulerConstant *
      (1 / 4 : ℝ) ^ (beta - 1) * primeProductUpperConstant := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
        (pow_nonneg (by norm_num) _)) primeProductUpperConstant_pos.le
  calc
    4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1) *
        primeProductUpperConstant *
          (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) ≤
      (4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1) *
        primeProductUpperConstant) *
          ((Real.log 3 + 16) * ((beta : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hbracket hnonneg
    _ = (4 * dimensionTwoEulerConstant * primeProductUpperConstant *
        (Real.log 3 + 16)) *
          ((beta : ℝ) + 1) * (1 / 4 : ℝ) ^ (beta - 1) := by ring

theorem summable_aggregateShellEnvelope :
    Summable aggregateShellEnvelope := by
  let C : ℝ := 4 * dimensionTwoEulerConstant * primeProductUpperConstant *
    (Real.log 3 + 16)
  have hgeom : Summable (fun beta : ℕ ↦
      ((beta : ℝ) + 1) * (1 / 4 : ℝ) ^ (beta - 1)) := by
    have hbase : Summable (fun beta : ℕ ↦
        ((beta : ℝ) + 1) * (1 / 4 : ℝ) ^ beta) := by
      have hpow : Summable (fun beta : ℕ ↦ (1 / 2 : ℝ) ^ beta) :=
        summable_geometric_of_norm_lt_one (by norm_num)
      apply hpow.of_nonneg_of_le
      · intro beta
        positivity
      · intro beta
        have hbeta : ((beta : ℝ) + 1) ≤ 2 ^ beta := by
          exact_mod_cast (show beta + 1 ≤ 2 ^ beta by
            exact Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := beta)))
        calc
          ((beta : ℝ) + 1) * (1 / 4 : ℝ) ^ beta ≤
              (2 : ℝ) ^ beta * (1 / 4 : ℝ) ^ beta :=
            mul_le_mul_of_nonneg_right hbeta (by positivity)
          _ = (1 / 2 : ℝ) ^ beta := by rw [← mul_pow]; ring_nf
    have hq : Summable (fun beta : ℕ ↦ (1 / 4 : ℝ) ^ beta) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hshift : Summable (fun beta : ℕ ↦
        (((beta + 1 : ℕ) : ℝ) + 1) *
          (1 / 4 : ℝ) ^ ((beta + 1) - 1)) := by
      apply (hbase.add hq).congr
      intro beta
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show beta + 1 - 1 = beta by omega]
      ring
    exact (summable_nat_add_iff 1).mp hshift
  have hCgeom := hgeom.mul_left C
  dsimp [C] at hCgeom
  have hCgeom' : Summable (fun beta : ℕ ↦
      (4 * dimensionTwoEulerConstant * primeProductUpperConstant *
        (Real.log 3 + 16)) * ((beta : ℝ) + 1) *
          (1 / 4 : ℝ) ^ (beta - 1)) := by
    apply hCgeom.congr
    intro beta
    ring
  exact hCgeom'.of_nonneg_of_le
    aggregateShellEnvelope_nonneg aggregateShellEnvelope_le_simple

/-- One nested beta core is the disjoint union of its shell and the next core. -/
theorem aggregateBetaCore_sum_eq_shell_add_next
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ aggregateBetaCore N beta, f d) =
      (∑ d ∈ aggregateBetaShell N beta, f d) +
        ∑ d ∈ aggregateBetaCore N (beta + 1), f d := by
  have hsplit := Finset.sum_sdiff (f := f)
    (aggregateBetaCore_succ_subset (N := N) (beta := beta))
  simpa only [aggregateBetaShell] using hsplit.symm

/-- Finite telescoping of the first `k` nested beta shells. -/
theorem aggregateBetaCore_sum_telescope
    (N beta k : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ aggregateBetaCore N beta, f d) =
      (∑ j ∈ Finset.range k,
        ∑ d ∈ aggregateBetaShell N (beta + j), f d) +
      ∑ d ∈ aggregateBetaCore N (beta + k), f d := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ih, Finset.sum_range_succ]
      have hstep := aggregateBetaCore_sum_eq_shell_add_next
        N (beta + k) f
      rw [hstep]
      rw [show beta + (k + 1) = beta + k + 1 by omega]
      ring

/-- After at most `N + 1` further beta steps, the core is empty. -/
theorem aggregateBetaCore_far_empty (N beta : ℕ) :
    aggregateBetaCore N (beta + N + 1) = ∅ := by
  apply aggregateBetaCore_eq_empty_of_N_lt_two_pow
  have hpow : N < 2 ^ (N + 1) :=
    (Nat.lt_two_pow_self (n := N)).trans_le
      (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega))
  exact hpow.trans_le
    (pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega))

/-- Exact partition of a beta core into finitely many successive shells. -/
theorem aggregateBetaCore_sum_eq_sum_shells
    (N beta : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ aggregateBetaCore N beta, f d) =
      ∑ j ∈ Finset.range (N + 1),
        ∑ d ∈ aggregateBetaShell N (beta + j), f d := by
  rw [aggregateBetaCore_sum_telescope N beta (N + 1) f,
    show beta + (N + 1) = beta + N + 1 by omega,
    aggregateBetaCore_far_empty]
  simp

/-- The relative sieve error on one shell is bounded by its summable
geometric envelope. -/
theorem aggregateBetaShell_relativeErrorSum_le_envelope
    {N beta : ℕ} (hbeta : 2 ≤ beta)
    (hgeometric : aggregateBetaRelativeError beta ≤
      4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    (∑ d ∈ aggregateBetaShell N beta,
      (N : ℝ) * aggregateBetaRelativeError beta *
        primeProductUpperConstant * buchstabInvMulLog d) ≤
      (N : ℝ) * aggregateShellEnvelope beta := by
  calc
    (∑ d ∈ aggregateBetaShell N beta,
      (N : ℝ) * aggregateBetaRelativeError beta *
        primeProductUpperConstant * buchstabInvMulLog d) ≤
        (N : ℝ) * aggregateBetaRelativeError beta *
          primeProductUpperConstant *
            (Real.log 3 + Real.log (8 * (beta + 1 : ℕ))) :=
      aggregateBetaShell_relativeErrorSum_le hbeta
    _ ≤ (N : ℝ) * aggregateShellEnvelope beta := by
      unfold aggregateShellEnvelope
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hlogBeta : 0 ≤ Real.log (8 * (beta + 1 : ℕ)) :=
        Real.log_nonneg (by exact_mod_cast
          (show 1 ≤ 8 * (beta + 1) by omega))
      have hbracket : 0 ≤
          Real.log 3 + Real.log (8 * (beta + 1 : ℕ)) :=
        add_nonneg hlog3 hlogBeta
      have hN : 0 ≤ (N : ℝ) := by positivity
      have hP : 0 ≤ primeProductUpperConstant :=
        primeProductUpperConstant_pos.le
      have h1 := mul_le_mul_of_nonneg_left hgeometric hN
      have h2 := mul_le_mul_of_nonneg_right h1 hP
      have h3 := mul_le_mul_of_nonneg_right h2 hbracket
      simpa only [mul_assoc] using h3

/-- Every finite shifted sum of the shell envelope is bounded by its full
convergent series. -/
theorem aggregateShellEnvelope_shifted_sum_le_tsum
    (beta k : ℕ) :
    (∑ j ∈ Finset.range k, aggregateShellEnvelope (beta + j)) ≤
      ∑' b : ℕ, aggregateShellEnvelope b := by
  let S : Finset ℕ := (Finset.range k).image (fun j ↦ beta + j)
  have hinj : Set.InjOn (fun j : ℕ ↦ beta + j) (Finset.range k) := by
    intro a _ b _ hab
    exact Nat.add_left_cancel hab
  have hsum : (∑ j ∈ Finset.range k,
      aggregateShellEnvelope (beta + j)) =
      ∑ b ∈ S, aggregateShellEnvelope b := by
    dsimp [S]
    rw [Finset.sum_image hinj]
  rw [hsum]
  exact summable_aggregateShellEnvelope.sum_le_tsum S
    (fun b _ ↦ aggregateShellEnvelope_nonneg b)

/-- The sum of all relative sieve errors on a beta core is at most an
absolute convergent-series constant times `N`. -/
theorem aggregateBetaShell_totalRelativeError_le
    {N beta0 : ℕ} (hbeta0 : 2 ≤ beta0)
    (hgeometric : ∀ beta : ℕ, beta0 ≤ beta →
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        (N : ℝ) * aggregateBetaRelativeError (beta0 + j) *
          primeProductUpperConstant * buchstabInvMulLog d) ≤
      (N : ℝ) * ∑' beta : ℕ, aggregateShellEnvelope beta := by
  calc
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        (N : ℝ) * aggregateBetaRelativeError (beta0 + j) *
          primeProductUpperConstant * buchstabInvMulLog d) ≤
        ∑ j ∈ Finset.range (N + 1),
          (N : ℝ) * aggregateShellEnvelope (beta0 + j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact aggregateBetaShell_relativeErrorSum_le_envelope
        (by omega) (hgeometric (beta0 + j) (by omega))
    _ = (N : ℝ) *
        ∑ j ∈ Finset.range (N + 1), aggregateShellEnvelope (beta0 + j) := by
      rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * ∑' beta : ℕ, aggregateShellEnvelope beta :=
      mul_le_mul_of_nonneg_left
        (aggregateShellEnvelope_shifted_sum_le_tsum beta0 (N + 1))
        (by positivity)

/-- The reciprocal mass of any beta core is bounded by the ordinary harmonic
sum up to `N`. -/
theorem sum_inv_aggregateBetaCore_le_one_add_log (N beta : ℕ) :
    (∑ d ∈ aggregateBetaCore N beta, (d : ℝ)⁻¹) ≤
      1 + Real.log N := by
  calc
    (∑ d ∈ aggregateBetaCore N beta, (d : ℝ)⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have hd' := mem_aggregateBetaCore.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, (hd'.2.1.trans (Nat.div_le_self N 2))⟩
      · intro d _ _
        positivity
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

/-- Pointwise, the CRT endpoint error on a valid core is bounded by a common
square-root harmonic weight. -/
theorem aggregateBetaAdditiveError_div_le
    {N beta d : ℕ} (hd : d ∈ aggregateBetaCore N beta) :
    aggregateBetaAdditiveError d beta / (d : ℝ) ≤
      Real.sqrt N * (1 + Real.log N) / (d : ℝ) := by
  have hd' := mem_aggregateBetaCore.mp hd
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpowpos : 0 < (d : ℝ) ^ (2 * beta) := pow_pos hdpos _
  have hNnat : 1 ≤ N := by
    have hdN := hd'.2.1
    omega
  have hNspos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hsquare : ((d : ℝ) ^ (2 * beta)) ^ 2 ≤ (N : ℝ) := by
    rw [← pow_mul, show (2 * beta) * 2 = 4 * beta by omega]
    exact_mod_cast hd'.2.2.2
  have hsqrt : (d : ℝ) ^ (2 * beta) ≤ Real.sqrt N :=
    (Real.le_sqrt hpowpos.le hNspos.le).2 hsquare
  have hpowNnat : d ^ (2 * beta) ≤ N := by
    have hexp : 2 * beta ≤ 4 * beta := by omega
    exact (pow_le_pow_right' (show 1 ≤ d by omega) hexp).trans hd'.2.2.2
  have hpowN : (d : ℝ) ^ (2 * beta) ≤ (N : ℝ) := by
    exact_mod_cast hpowNnat
  have hlog : Real.log ((d : ℝ) ^ (2 * beta)) ≤ Real.log N :=
    (Real.log_le_log_iff hpowpos hNspos).2 hpowN
  have hlognonneg : 0 ≤
      1 + Real.log ((d : ℝ) ^ (2 * beta)) := by
    have hpOne : (1 : ℝ) ≤ (d : ℝ) ^ (2 * beta) := by
      exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
    have := Real.log_nonneg hpOne
    linarith
  have hlogNnonneg : 0 ≤ 1 + Real.log N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
    have := Real.log_nonneg this
    linarith
  unfold aggregateBetaAdditiveError
  simp only [Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ hdpos.le
  exact mul_le_mul hsqrt (by linarith) hlognonneg (Real.sqrt_nonneg _)

/-- Summing all shellwise CRT endpoint errors gives the explicit
`sqrt N * (1 + log N)^2` bound. -/
theorem aggregateBetaShell_totalAdditiveError_le
    (N beta0 : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        aggregateBetaAdditiveError d (beta0 + j) / (d : ℝ)) ≤
      Real.sqrt N * (1 + Real.log N) ^ 2 := by
  let C : ℝ := Real.sqrt N * (1 + Real.log N)
  calc
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        aggregateBetaAdditiveError d (beta0 + j) / (d : ℝ)) ≤
        ∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            C / (d : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro d hd
      exact aggregateBetaAdditiveError_div_le
        (mem_aggregateBetaShell.mp hd).1
    _ = C * (∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j), (d : ℝ)⁻¹) := by
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
    _ = C * (∑ d ∈ aggregateBetaCore N beta0, (d : ℝ)⁻¹) := by
      rw [aggregateBetaCore_sum_eq_sum_shells]
    _ ≤ C * (1 + Real.log N) := by
      have hC : 0 ≤ C := by
        dsimp [C]
        have hlog : 0 ≤ 1 + Real.log N := by
          by_cases hN : N = 0
          · subst N
            simp
          · have hN1 : (1 : ℝ) ≤ N := by
              exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
            exact add_nonneg (by norm_num) (Real.log_nonneg hN1)
        positivity
      exact mul_le_mul_of_nonneg_left
        (sum_inv_aggregateBetaCore_le_one_add_log N beta0) hC
    _ = Real.sqrt N * (1 + Real.log N) ^ 2 := by
      dsimp [C]
      ring

/-- Eventually the total CRT endpoint budget is itself at most `N`. -/
theorem eventually_aggregateBetaShell_totalAdditiveError_le_linear :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ beta0 : ℕ,
      (∑ j ∈ Finset.range (N + 1),
        ∑ d ∈ aggregateBetaShell N (beta0 + j),
          aggregateBetaAdditiveError d (beta0 + j) / (d : ℝ)) ≤ N := by
  obtain ⟨N₀, hN₀⟩ := eventually_sqrt_mul_one_add_log_sq_le_nat
  refine ⟨N₀, ?_⟩
  intro N hN beta0
  exact (aggregateBetaShell_totalAdditiveError_le N beta0).trans (hN₀ N hN)

/-- The sum of the prime-product endpoint terms over any core is at most
`N`. -/
theorem sum_primeMertensProduct_aggregateBetaCore_le
    (N beta : ℕ) :
    (∑ d ∈ aggregateBetaCore N beta, primeMertensProduct d) ≤ N := by
  calc
    (∑ d ∈ aggregateBetaCore N beta, primeMertensProduct d) ≤
        ∑ _d ∈ aggregateBetaCore N beta, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact primeMertensProduct_le_one_all d
    _ = ((aggregateBetaCore N beta).card : ℝ) := by simp
    _ ≤ (N : ℝ) := by
      have hcard := Finset.card_le_card (show aggregateBetaCore N beta ⊆
          Finset.range N by
        intro d hd
        have hd' := mem_aggregateBetaCore.mp hd
        exact Finset.mem_range.mpr (by
          have hNpos : 0 < N := by omega
          exact hd'.2.1.trans_lt (Nat.div_lt_self hNpos (by norm_num))))
      simpa only [Finset.card_range, Nat.cast_le] using hcard

/-- The shellwise prime-product endpoint budget is at most `N`. -/
theorem aggregateBetaShell_totalPrimeProduct_le
    (N beta0 : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        primeMertensProduct d) ≤ N := by
  rw [← aggregateBetaCore_sum_eq_sum_shells]
  exact sum_primeMertensProduct_aggregateBetaCore_le N beta0

/-- The signed difference between the exact weighted rough count at distance
`d` and its common Mertens-product model. -/
noncomputable def aggregateRoughErrorTerm (N d : ℕ) : ℝ :=
  (roughCount (N - d) d : ℝ) / (d : ℝ) -
    (N : ℝ) * primeMertensProduct d / (d : ℝ)

/-- Total absolute pointwise error over all shells of a fixed initial core. -/
theorem aggregateBetaShell_totalPointwiseError_le
    {N beta0 : ℕ} (hbeta0 : 2 ≤ beta0)
    (hratio : ∀ beta : ℕ, beta0 ≤ beta →
      2 * longBetaStopRatio beta (beta - 1) ≤ 1)
    (hgeometric : ∀ beta : ℕ, beta0 ≤ beta →
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        |aggregateRoughErrorTerm N d|) ≤
      (N : ℝ) * (∑' beta : ℕ, aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N := by
  calc
    (∑ j ∈ Finset.range (N + 1),
      ∑ d ∈ aggregateBetaShell N (beta0 + j),
        |aggregateRoughErrorTerm N d|) ≤
        ∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            ((N : ℝ) * aggregateBetaRelativeError (beta0 + j) *
                primeProductUpperConstant * buchstabInvMulLog d +
              aggregateBetaAdditiveError d (beta0 + j) / (d : ℝ) +
              primeMertensProduct d) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro d hd
      unfold aggregateRoughErrorTerm
      exact roughCount_core_pointwise_error (by omega)
        (hratio (beta0 + j) (by omega))
        (mem_aggregateBetaShell.mp hd).1
    _ =
        (∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            (N : ℝ) * aggregateBetaRelativeError (beta0 + j) *
              primeProductUpperConstant * buchstabInvMulLog d) +
        (∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            aggregateBetaAdditiveError d (beta0 + j) / (d : ℝ)) +
        (∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            primeMertensProduct d) := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ (N : ℝ) * (∑' beta : ℕ, aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N := by
      exact add_le_add
        (add_le_add
          (aggregateBetaShell_totalRelativeError_le hbeta0 hgeometric)
          (aggregateBetaShell_totalAdditiveError_le N beta0))
        (aggregateBetaShell_totalPrimeProduct_le N beta0)

/-- Quantitative aggregate sieve discrepancy on the complete multiscale core. -/
theorem aggregateBetaCore_discrepancy_le
    {N beta0 : ℕ} (hbeta0 : 2 ≤ beta0)
    (hratio : ∀ beta : ℕ, beta0 ≤ beta →
      2 * longBetaStopRatio beta (beta - 1) ≤ 1)
    (hgeometric : ∀ beta : ℕ, beta0 ≤ beta →
      aggregateBetaRelativeError beta ≤
        4 * dimensionTwoEulerConstant * (1 / 4 : ℝ) ^ (beta - 1)) :
    |(∑ d ∈ aggregateBetaCore N beta0,
        (roughCount (N - d) d : ℝ) / (d : ℝ)) -
      (N : ℝ) * ∑ d ∈ aggregateBetaCore N beta0,
        primeMertensProduct d / (d : ℝ)| ≤
      (N : ℝ) * (∑' beta : ℕ, aggregateShellEnvelope beta) +
        Real.sqrt N * (1 + Real.log N) ^ 2 + N := by
  have hrearrange :
      (∑ d ∈ aggregateBetaCore N beta0,
          (roughCount (N - d) d : ℝ) / (d : ℝ)) -
        (N : ℝ) * ∑ d ∈ aggregateBetaCore N beta0,
          primeMertensProduct d / (d : ℝ) =
      ∑ d ∈ aggregateBetaCore N beta0, aggregateRoughErrorTerm N d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    unfold aggregateRoughErrorTerm
    ring
  rw [hrearrange, aggregateBetaCore_sum_eq_sum_shells]
  calc
    |∑ j ∈ Finset.range (N + 1),
        ∑ d ∈ aggregateBetaShell N (beta0 + j),
          aggregateRoughErrorTerm N d| ≤
        ∑ j ∈ Finset.range (N + 1),
          |∑ d ∈ aggregateBetaShell N (beta0 + j),
            aggregateRoughErrorTerm N d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N + 1),
          ∑ d ∈ aggregateBetaShell N (beta0 + j),
            |aggregateRoughErrorTerm N d| := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := aggregateBetaShell_totalPointwiseError_le
      hbeta0 hratio hgeometric

end

end ErdosAverageCertificates
