module
public import ErdosAverageCertificates.Analytic.RoughSieveBridge
public import Mathlib.Tactic

@[expose] public section


/-!
# Uniform rough-number asymptotics

This module specializes the constructed long beta-sieve weights to the
one-class system forbidding zero modulo every small prime. It proves the
paper's uniform large-parameter rough-number asymptotic without installing an
external sieve theorem as an axiom.
-/

open scoped BigOperators Topology
open Filter

namespace ErdosAverageCertificates

noncomputable section

/-- The half-open prime interval `[2,y+1)` is exactly the set of primes at
most `y`. -/
theorem dimensionPrimeRange_two_succ (y : ℕ) :
    dimensionPrimeRange 2 (y + 1) = primesUpTo y := by
  ext p
  rw [mem_dimensionPrimeRange, mem_primesUpTo]
  constructor
  · rintro ⟨hp, -, hpy⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hpy⟩
    exact ⟨hp, hp.two_le, by omega⟩

private theorem succ_pow_lt_even_pow {y beta : ℕ}
    (hbeta : 2 ≤ beta) (hy : 2 ^ (2 * beta - 1) < y) :
    (y + 1) ^ ((beta - 1) + beta) < y ^ (2 * beta) := by
  have hy0 : 0 < y :=
    (pow_pos (by norm_num : 0 < (2 : ℕ)) _).trans hy
  have hsucc : y + 1 ≤ 2 * y := by omega
  have hexp : (beta - 1) + beta = 2 * beta - 1 := by omega
  rw [hexp]
  calc
    (y + 1) ^ (2 * beta - 1) ≤ (2 * y) ^ (2 * beta - 1) :=
      Nat.pow_le_pow_left hsucc _
    _ = 2 ^ (2 * beta - 1) * y ^ (2 * beta - 1) := by rw [Nat.mul_pow]
    _ < y * y ^ (2 * beta - 1) :=
      Nat.mul_lt_mul_of_pos_right hy (pow_pos hy0 _)
    _ = y ^ (2 * beta) := by
      calc
        y * y ^ (2 * beta - 1) = y ^ (2 * beta - 1) * y := by ac_rfl
        _ = y ^ ((2 * beta - 1) + 1) := (pow_succ _ _).symm
        _ = y ^ (2 * beta) := by
          have heq : (2 * beta - 1) + 1 = 2 * beta := by omega
          rw [heq]

private theorem beta_log_succ_le_even_pow_log {y beta : ℕ}
    (hbeta : 2 ≤ beta) (hy : 2 ≤ y) :
    (beta : ℝ) * Real.log (y + 1 : ℕ) ≤
      Real.log (y ^ (2 * beta) : ℕ) := by
  have hy0 : (0 : ℝ) < y := by positivity
  have h2y0 : (0 : ℝ) < 2 * y := by positivity
  have hsucc : ((y + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
    exact_mod_cast (show y + 1 ≤ 2 * y by omega)
  have hlogsucc : Real.log (y + 1 : ℕ) ≤ Real.log (2 * (y : ℝ)) :=
    Real.log_le_log (by positivity) hsucc
  have hlog2le : Real.log (2 : ℝ) ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hlogsucc2 : Real.log (y + 1 : ℕ) ≤ 2 * Real.log (y : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy0.ne'] at hlogsucc
    linarith
  rw [Nat.cast_pow, Real.log_pow]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have hbeta0 : (0 : ℝ) ≤ beta := by positivity
  nlinarith

/-- Finite one-class specialization of the constructed beta sieve. -/
theorem interval_beta_geometric_bound (start : ℤ)
    (x y beta : ℕ) (hbeta : 2 ≤ beta)
    (hy : 2 ^ (2 * beta - 1) < y)
    (hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1) :
    |((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - (x : ℝ) * primeMertensProduct y| ≤
      (x : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta (beta - 1)) ^ (beta - 1)) *
          primeMertensProduct y +
        (y ^ (2 * beta) : ℝ) *
          (1 + Real.log (y ^ (2 * beta) : ℕ)) := by
  let D := y ^ (2 * beta)
  let z := y + 1
  let K := beta - 1
  have hy2 : 2 ≤ y := by
    have : 1 < 2 ^ (2 * beta - 1) := by
      apply one_lt_pow₀ (by norm_num : 1 < (2 : ℕ))
      omega
    omega
  have hD : 1 < D := by
    dsimp [D]
    exact one_lt_pow₀ (by omega) (by omega)
  have hz : 2 ≤ z := by omega
  have hzD : z ≤ D := by
    have hpow := succ_pow_lt_even_pow hbeta hy
    dsimp [z, D]
    exact (Nat.le_pow (a := y + 1) (b := (beta - 1) + beta)
      (by omega)).trans hpow.le
  have hlog := beta_log_succ_le_even_pow_log hbeta hy2
  have hpow := succ_pow_lt_even_pow hbeta hy
  have hcanonical :
      IsCanonicalResidueSystem (dimensionPrimeRange 2 z)
        zeroForbiddenResidues := by
    apply zeroForbiddenResidues_canonical
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).1.pos
  have hνlt : ∀ p ∈ dimensionPrimeRange 2 z,
      (zeroForbiddenResidues p).card < p := by
    intro p hp
    simp only [zeroForbiddenResidues, Finset.card_singleton]
    exact (mem_dimensionPrimeRange.mp hp).1.one_lt
  have hνtwo : ∀ p ∈ dimensionPrimeRange 2 z,
      (zeroForbiddenResidues p).card ≤ 2 := by
    intro p hp
    simp [zeroForbiddenResidues]
  have hsieve := long_interval_twoClass_beta_sieve_geometric
    start x D beta z K zeroForbiddenResidues hD hbeta hz hzD hlog hpow
      hcanonical hνlt hνtwo (by dsimp [K]; omega) hratio
  rw [dimensionPrimeRange_two_succ] at hsieve
  rw [oneClass_longSieveDensityQ_eq] at hsieve
  simpa [D, z, K] using hsieve

/-- Finite one-class specialization of the constructed beta sieve. -/
theorem roughCount_beta_geometric_bound
    (x y beta : ℕ) (hbeta : 2 ≤ beta)
    (hy : 2 ^ (2 * beta - 1) < y)
    (hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1) :
    |(roughCount x y : ℝ) - (x : ℝ) * primeMertensProduct y| ≤
      (x : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta (beta - 1)) ^ (beta - 1)) *
          primeMertensProduct y +
        (y ^ (2 * beta) : ℝ) *
          (1 + Real.log (y ^ (2 * beta) : ℕ)) := by
  rw [roughCount_eq_card_directLongSiftedInterval]
  exact interval_beta_geometric_bound 1 x y beta hbeta hy hratio

/-- The exact third-Mertens formula gives the normalized prime-product
limit along natural cutoffs. -/
theorem tendsto_primeMertensProduct_mul_log :
    Tendsto (fun y : ℕ ↦
      primeMertensProduct y * Real.log (y : ℝ)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hEReal : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hE : Tendsto (fun y : ℕ ↦ Mertens.E₃ (y : ℝ)) atTop (𝓝 0) :=
    hEReal.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun y : ℕ ↦ Real.exp (Mertens.E₃ (y : ℝ)))
      atTop (𝓝 1) := by
    convert Real.continuous_exp.continuousAt.tendsto.comp hE using 1 <;>
      simp [Function.comp_def]
  have hmain : Tendsto (fun y : ℕ ↦
      Real.exp (-Real.eulerMascheroniConstant) *
        Real.exp (Mertens.E₃ (y : ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    simpa using hexp.const_mul (Real.exp (-Real.eulerMascheroniConstant))
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with y hy
  rw [primeMertensProduct_eq_exp_error hy]
  have hlog : Real.log (y : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < y by omega))).ne'
  field_simp

/-- The explicit diagonal Rosser error tends to zero, including its growing
shell exponent. -/
theorem tendsto_longBetaGeometricError_diagonal :
    Tendsto (fun n : ℕ ↦
      4 * dimensionTwoEulerConstant *
        (longBetaStopRatio (n + 2) (n + 1)) ^ (n + 1))
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n ↦ longBetaStopRatio (n + 2) (n + 1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_longBetaStopRatio_diagonal
  obtain ⟨n₀, hn₀⟩ :=
    (Metric.tendsto_atTop.mp hr) (1 / 2) (by norm_num)
  have hrSmall : ∀ᶠ n in atTop, |r n - 0| < (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simpa [Real.dist_eq] using hn₀ n hn
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [pow_succ] using h.mul_const (1 / 2 : ℝ)
  have hrpow : Tendsto (fun n : ℕ ↦ (r n) ^ (n + 1))
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards with n
      exact pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _
    · filter_upwards [hrSmall] with n hn
      have hr0 : 0 ≤ r n := by
        dsimp [r]
        exact longBetaStopRatio_nonneg (by omega) (by omega)
      have hrle : r n ≤ (1 / 2 : ℝ) := by
        rw [sub_zero, abs_of_nonneg hr0] at hn
        exact hn.le
      exact pow_le_pow_left₀ hr0 hrle (n + 1)
    · exact hhalf
  have hmul := hrpow.const_mul (4 * dimensionTwoEulerConstant)
  simpa [r] using hmul

/-- For fixed sieve parameters, the explicit logarithmic remainder is
uniformly negligible once `x` is at least `y^(2*beta+3)`. -/
theorem exists_roughBeta_additive_threshold (beta : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      (y ^ (2 * beta) : ℝ) *
          (1 + Real.log (y ^ (2 * beta) : ℕ)) ≤
        η * (y ^ (2 * beta + 3) : ℝ) / Real.log (y : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((2 * (beta : ℝ) + 1) / η)
  refine ⟨max 2 m, fun y hy ↦ ?_⟩
  have hy2 : 2 ≤ y := (le_max_left 2 m).trans hy
  have hmy : m ≤ y := (le_max_right 2 m).trans hy
  have hY1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hY0 : (0 : ℝ) < y := by positivity
  have hL : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hLle : Real.log (y : ℝ) ≤ (y : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hY0
    linarith
  have hcoeff : 2 * (beta : ℝ) + 1 ≤ η * (y : ℝ) := by
    have hmY : (m : ℝ) ≤ (y : ℝ) := by exact_mod_cast hmy
    have hratio : (2 * (beta : ℝ) + 1) / η < (y : ℝ) := hm.trans_le hmY
    rw [div_lt_iff₀ hη] at hratio
    simpa [mul_comm] using hratio.le
  have hfac :
      1 + 2 * (beta : ℝ) * Real.log (y : ℝ) ≤
        1 + 2 * (beta : ℝ) * (y : ℝ) := by
    gcongr
  have hfirst :
      (1 + 2 * (beta : ℝ) * Real.log (y : ℝ)) *
          Real.log (y : ℝ) ≤
        (1 + 2 * (beta : ℝ) * (y : ℝ)) * (y : ℝ) :=
    mul_le_mul hfac hLle hL.le (by positivity)
  have hYY : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
  have hsecond :
      (1 + 2 * (beta : ℝ) * (y : ℝ)) * (y : ℝ) ≤
        (2 * (beta : ℝ) + 1) * (y : ℝ) ^ 2 := by
    nlinarith
  have hthird :
      (2 * (beta : ℝ) + 1) * (y : ℝ) ^ 2 ≤
        η * (y : ℝ) ^ 3 := by
    calc
      (2 * (beta : ℝ) + 1) * (y : ℝ) ^ 2 ≤
          (η * (y : ℝ)) * (y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = η * (y : ℝ) ^ 3 := by ring
  have hcore :
      (1 + 2 * (beta : ℝ) * Real.log (y : ℝ)) *
          Real.log (y : ℝ) ≤ η * (y : ℝ) ^ 3 :=
    hfirst.trans (hsecond.trans hthird)
  simp only [Nat.cast_pow]
  rw [Real.log_pow]
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [le_div_iff₀ hL]
  have hpow0 : 0 ≤ (y : ℝ) ^ (2 * beta) := pow_nonneg hY0.le _
  have hmul := mul_le_mul_of_nonneg_left hcore hpow0
  calc
    ((y : ℝ) ^ (2 * beta) *
        (1 + (2 * (beta : ℝ)) * Real.log (y : ℝ))) *
          Real.log (y : ℝ) ≤
      (y : ℝ) ^ (2 * beta) * (η * (y : ℝ) ^ 3) := by
        simpa only [mul_assoc] using hmul
    _ = η * (y : ℝ) ^ ((2 * beta) + 3) := by rw [pow_add]; ring

/-- Exact quantifier form of part (i) of the paper's rough-number lemma. -/
def RoughNumberAsymptoticStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ U₀ y₀ : ℕ, ∀ x y : ℕ,
      y₀ ≤ y → y ^ U₀ ≤ x →
        (Real.exp (-Real.eulerMascheroniConstant) - ε) *
              (x : ℝ) / Real.log (y : ℝ) ≤
            (roughCount x y : ℝ) ∧
          (roughCount x y : ℝ) ≤
            (Real.exp (-Real.eulerMascheroniConstant) + ε) *
              (x : ℝ) / Real.log (y : ℝ)

/-- The length and cutoff thresholds are uniform in the initial integer. -/
theorem translatedRoughAsymptotic :
    ∀ ε : ℝ, 0 < ε →
    ∃ U₀ y₀ : ℕ, ∀ (start : ℤ) (x y : ℕ),
      y₀ ≤ y → y ^ U₀ ≤ x →
        (Real.exp (-Real.eulerMascheroniConstant) - ε) *
              (x : ℝ) / Real.log (y : ℝ) ≤
            ((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) ∧
          ((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) ≤
            (Real.exp (-Real.eulerMascheroniConstant) + ε) *
              (x : ℝ) / Real.log (y : ℝ) := by
  intro ε hε
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := by dsimp [c]; positivity
  let B : ℝ := c + 1
  have hB : 0 < B := by dsimp [B]; linarith
  let geom : ℕ → ℝ := fun n ↦
    4 * dimensionTwoEulerConstant *
      (longBetaStopRatio (n + 2) (n + 1)) ^ (n + 1)
  have hgeom : Tendsto geom atTop (𝓝 0) := by
    simpa [geom] using tendsto_longBetaGeometricError_diagonal
  obtain ⟨ng, hng⟩ := (Metric.tendsto_atTop.mp hgeom)
    (ε / (3 * B)) (div_pos hε (mul_pos (by norm_num) hB))
  obtain ⟨nr, hnr⟩ :=
    (Metric.tendsto_atTop.mp tendsto_longBetaStopRatio_diagonal)
      (1 / 2) (by norm_num)
  let n := max ng nr
  let beta := n + 2
  have hngn : ng ≤ n := le_max_left _ _
  have hnrn : nr ≤ n := le_max_right _ _
  have hgeomNonneg : 0 ≤ geom n := by
    dsimp [geom]
    exact mul_nonneg
      (mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le)
      (pow_nonneg (longBetaStopRatio_nonneg (by omega) (by omega)) _)
  have hgeomSmall : geom n < ε / (3 * B) := by
    have hdist := hng n hngn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgeomNonneg] at hdist
    exact hdist
  have hgeomB : geom n * B ≤ ε / 3 := by
    have := mul_lt_mul_of_pos_right hgeomSmall hB
    have hBne : B ≠ 0 := hB.ne'
    exact (show geom n * B < ε / 3 by
      calc
      geom n * B < (ε / (3 * B)) * B := this
      _ = ε / 3 := by field_simp
      ).le
  have hratioNonneg : 0 ≤ longBetaStopRatio beta (beta - 1) := by
    apply longBetaStopRatio_nonneg <;> dsimp [beta, n] <;> omega
  have hratioHalf : longBetaStopRatio beta (beta - 1) < 1 / 2 := by
    have hdist := hnr n hnrn
    change dist (longBetaStopRatio (n + 2) (n + 1)) 0 < 1 / 2 at hdist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (longBetaStopRatio_nonneg (by omega) (by omega))] at hdist
    simpa [beta] using hdist
  have hratio : 2 * longBetaStopRatio beta (beta - 1) ≤ 1 := by
    linarith
  have hgeomBeta :
      4 * dimensionTwoEulerConstant *
          (longBetaStopRatio beta (beta - 1)) ^ (beta - 1) = geom n := by
    simp [geom, beta]
  obtain ⟨ya, hya⟩ :=
    exists_roughBeta_additive_threshold beta (η := ε / 3)
      (div_pos hε (by norm_num))
  obtain ⟨ym, hym⟩ :=
    (Metric.tendsto_atTop.mp tendsto_primeMertensProduct_mul_log)
      (ε / 3) (div_pos hε (by norm_num))
  obtain ⟨yb, hyb⟩ :=
    (Metric.tendsto_atTop.mp tendsto_primeMertensProduct_mul_log)
      1 zero_lt_one
  let y₀ := max (2 ^ (2 * beta - 1) + 1) (max ya (max ym yb))
  refine ⟨2 * beta + 3, y₀, fun start x y hy hxy ↦ ?_⟩
  have hypow : 2 ^ (2 * beta - 1) < y := by
    have hleft : 2 ^ (2 * beta - 1) + 1 ≤ y₀ := le_max_left _ _
    omega
  have hy2 : 2 ≤ y := by
    have hpowPos : 0 < 2 ^ (2 * beta - 1) := pow_pos (by norm_num) _
    omega
  have hyaY : ya ≤ y := by
    have : ya ≤ y₀ :=
      (le_max_left ya (max ym yb)).trans (le_max_right _ _)
    exact this.trans hy
  have hymY : ym ≤ y := by
    have : ym ≤ y₀ :=
      ((le_max_left ym yb).trans (le_max_right ya _)).trans
        (le_max_right _ _)
    exact this.trans hy
  have hybY : yb ≤ y := by
    have : yb ≤ y₀ :=
      ((le_max_right ym yb).trans (le_max_right ya _)).trans
        (le_max_right _ _)
    exact this.trans hy
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hX0 : (0 : ℝ) ≤ x := by positivity
  have hV0 : 0 ≤ primeMertensProduct y := by
    have hq := longSieveDensityQ_nonneg
      (P := primesUpTo y) (Ω := zeroForbiddenResidues)
      (fun p hp ↦ (mem_primesUpTo.mp hp).1)
      (zeroForbiddenResidues_primesUpTo_canonical y)
    have hr : (0 : ℝ) ≤
        (longSieveDensityQ (primesUpTo y) zeroForbiddenResidues : ℚ) := by
      exact_mod_cast hq
    simpa [oneClass_longSieveDensityQ_eq] using hr
  have hmertens :
      |primeMertensProduct y * Real.log (y : ℝ) - c| ≤ ε / 3 := by
    have hd := hym y hymY
    simpa [Real.dist_eq, c] using hd.le
  have hVlogB : primeMertensProduct y * Real.log (y : ℝ) ≤ B := by
    have hd := hyb y hybY
    have habs :
        |primeMertensProduct y * Real.log (y : ℝ) - c| < 1 := by
      simpa [Real.dist_eq, c] using hd
    have := (abs_lt.mp habs).2
    dsimp [B]
    linarith
  have hfinite := interval_beta_geometric_bound start x y beta
    (by dsimp [beta]; omega) hypow hratio
  have haddBase := hya y hyaY
  have hpowXY : ((y ^ (2 * beta + 3) : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hxy
  have hpowXY' : (y : ℝ) ^ (2 * beta + 3) ≤ (x : ℝ) := by
    simpa only [Nat.cast_pow] using hpowXY
  have hadd :
      (y ^ (2 * beta) : ℝ) *
          (1 + Real.log (y ^ (2 * beta) : ℕ)) ≤
        (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by
    exact haddBase.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpowXY' (by positivity)) hlog.le
  have hrelCore :
      geom n * primeMertensProduct y ≤
        (ε / 3) / Real.log (y : ℝ) := by
    rw [le_div_iff₀ hlog]
    calc
      geom n * primeMertensProduct y * Real.log (y : ℝ) =
          geom n * (primeMertensProduct y * Real.log (y : ℝ)) := by ring
      _ ≤ geom n * B := by
        exact mul_le_mul_of_nonneg_left hVlogB hgeomNonneg
      _ ≤ ε / 3 := hgeomB
  have hrel :
      (x : ℝ) * geom n * primeMertensProduct y ≤
        (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by
    calc
      (x : ℝ) * geom n * primeMertensProduct y =
          (x : ℝ) * (geom n * primeMertensProduct y) := by ring
      _ ≤ (x : ℝ) * ((ε / 3) / Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hrelCore hX0
      _ = (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by ring
  rw [hgeomBeta] at hfinite
  have hsieve :
      |((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - (x : ℝ) * primeMertensProduct y| ≤
        (2 * ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by
    calc
      |((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - (x : ℝ) * primeMertensProduct y| ≤
          (x : ℝ) * geom n * primeMertensProduct y +
            (y ^ (2 * beta) : ℝ) *
              (1 + Real.log (y ^ (2 * beta) : ℕ)) := hfinite
      _ ≤ (ε / 3) * (x : ℝ) / Real.log (y : ℝ) +
          (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := add_le_add hrel hadd
      _ = (2 * ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by ring
  have hmainIdentity :
      (x : ℝ) * primeMertensProduct y - c * (x : ℝ) / Real.log (y : ℝ) =
        ((x : ℝ) / Real.log (y : ℝ)) *
          (primeMertensProduct y * Real.log (y : ℝ) - c) := by
    field_simp [hlog.ne']
  have hscale0 : 0 ≤ (x : ℝ) / Real.log (y : ℝ) :=
    div_nonneg hX0 hlog.le
  have hmain :
      |(x : ℝ) * primeMertensProduct y -
          c * (x : ℝ) / Real.log (y : ℝ)| ≤
        (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by
    rw [hmainIdentity, abs_mul, abs_of_nonneg hscale0]
    calc
      (x : ℝ) / Real.log (y : ℝ) *
          |primeMertensProduct y * Real.log (y : ℝ) - c| ≤
        (x : ℝ) / Real.log (y : ℝ) * (ε / 3) :=
          mul_le_mul_of_nonneg_left hmertens hscale0
      _ = (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := by ring
  have htotal :
      |((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - c * (x : ℝ) / Real.log (y : ℝ)| ≤
        ε * (x : ℝ) / Real.log (y : ℝ) := by
    have hsplit :
        ((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - c * (x : ℝ) / Real.log (y : ℝ) =
          (((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - (x : ℝ) * primeMertensProduct y) +
            ((x : ℝ) * primeMertensProduct y -
              c * (x : ℝ) / Real.log (y : ℝ)) := by ring
    rw [hsplit]
    calc
      |_ + _| ≤
          |((directLongSiftedInterval start x (primesUpTo y) zeroForbiddenResidues).card : ℝ) - (x : ℝ) * primeMertensProduct y| +
            |(x : ℝ) * primeMertensProduct y -
              c * (x : ℝ) / Real.log (y : ℝ)| := abs_add_le _ _
      _ ≤ (2 * ε / 3) * (x : ℝ) / Real.log (y : ℝ) +
          (ε / 3) * (x : ℝ) / Real.log (y : ℝ) := add_le_add hsieve hmain
      _ = ε * (x : ℝ) / Real.log (y : ℝ) := by ring
  rw [abs_le] at htotal
  constructor
  · have := htotal.1
    dsimp [c] at this ⊢
    have hden := hlog.ne'
    field_simp [hden] at this ⊢
    nlinarith
  · have := htotal.2
    dsimp [c] at this ⊢
    have hden := hlog.ne'
    field_simp [hden] at this ⊢
    nlinarith


/-- Unconditional Buchstab--de Bruijn large-`u` rough-number asymptotic,
proved here through the constructed one-class beta weights. -/
theorem roughNumberAsymptotic : RoughNumberAsymptoticStatement := by
  intro ε hε
  obtain ⟨U,Y,h⟩ := translatedRoughAsymptotic ε hε
  refine ⟨U,Y,fun x y hy hxy => ?_⟩
  rw [roughCount_eq_card_directLongSiftedInterval]
  exact h 1 x y hy hxy

end

end ErdosAverageCertificates
