module
public import ErdosAverageCertificates.Foundations.FiniteVariance
public import ErdosAverageCertificates.Certificates.ShiftedPrimeTail

@[expose] public section


/-!
# Conditional full variance criterion

This file formalizes `prop:conditional-full-variance`.  Its three analytic
inputs are explicit propositions supplied as theorem arguments: a fixed-power
bound, a transition-band bound, and a shifted-prime-tail bound.  None is an
ambient assumption.

All cutoffs are natural.  The paper's `sqrt (2N)` is represented exactly by
`Nat.sqrt (2 * N)`.  The possible shifted value `1` is retained as its own
endpoint function and bounded explicitly.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The low rough-distance piece `d ≤ Y₀`. -/
noncomputable def fixedPowerPieceQ (Y₀ n : ℕ) : ℚ :=
  ∑ d ∈ Finset.Ioc 0 Y₀, roughIndicatorQ n d / (d : ℚ)

/-- The low rough-distance piece, cast to the reals for variance estimates. -/
noncomputable def fixedPowerPieceR (Y₀ n : ℕ) : ℝ :=
  fixedPowerPieceQ Y₀ n

/-- The transition piece `Y₀ < d ≤ Z`. -/
noncomputable def transitionPieceQ (Y₀ Z n : ℕ) : ℚ :=
  ∑ d ∈ Finset.Ioc Y₀ Z, roughIndicatorQ n d / (d : ℚ)

/-- The transition rough-distance piece, cast to the reals. -/
noncomputable def transitionPieceR (Y₀ Z n : ℕ) : ℝ :=
  transitionPieceQ Y₀ Z n

/-- The full self-rough sum in its distance-coordinate form. -/
noncomputable def fullRoughSumR (n : ℕ) : ℝ :=
  roughTailQ n 0

/-- The finite set of positive distances contributing to the full rough sum. -/
noncomputable def fullRoughDistances (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 n).filter fun d ↦ IsRough (n - d) d

@[simp]
theorem mem_fullRoughDistances {n d : ℕ} :
    d ∈ fullRoughDistances n ↔ 0 < d ∧ d < n ∧ IsRough (n - d) d := by
  classical
  simp [fullRoughDistances, and_assoc]

theorem fullRoughDistances_eq_image (n : ℕ) :
    fullRoughDistances n = (selfRoughSet n).image (n - ·) := by
  classical
  ext d
  rw [mem_fullRoughDistances, Finset.mem_image]
  constructor
  · rintro ⟨hd0, hdn, hrough⟩
    refine ⟨n - d, ?_, Nat.sub_sub_self hdn.le⟩
    rw [selfRoughSet, Finset.mem_filter]
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.sub_sub_self hdn.le] using hrough
  · rintro ⟨a, ha, rfl⟩
    have ha_data := Finset.mem_filter.mp ha
    have ha_bounds := Finset.mem_Ico.mp ha_data.1
    refine ⟨by omega, by omega, ?_⟩
    simpa [Nat.sub_sub_self ha_bounds.2.le] using ha_data.2

theorem roughTailQ_zero_eq_sum_fullRoughDistances (n : ℕ) :
    roughTailQ n 0 = ∑ d ∈ fullRoughDistances n, 1 / (d : ℚ) := by
  classical
  rw [roughTailQ, fullRoughDistances, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [roughIndicatorQ]
  by_cases hrough : IsRough (n - d) d <;> simp [hrough]

/-- The distance-coordinate full sum is exactly the paper's canonical
`selfRoughSumQ`. -/
theorem roughTailQ_zero_eq_selfRoughSumQ (n : ℕ) :
    roughTailQ n 0 = selfRoughSumQ n := by
  classical
  rw [roughTailQ_zero_eq_sum_fullRoughDistances, fullRoughDistances_eq_image,
    selfRoughSumQ, shiftedWeightQ]
  apply Finset.sum_image
  intro a ha b hb hab
  have ha_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
  have hb_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
  change n - a = n - b at hab
  omega

theorem fullRoughSumR_eq_selfRoughSumQ (n : ℕ) :
    fullRoughSumR n = (selfRoughSumQ n : ℝ) := by
  rw [fullRoughSumR, roughTailQ_zero_eq_selfRoughSumQ]

/-- The shifted-prime part above the exact square-root cutoff. -/
noncomputable def squareRootPrimeTailR (N n : ℕ) : ℝ :=
  shiftedPrimeTailQ n (Nat.sqrt (2 * N))

/-- The exact possible `m=1`, `d=n-1` endpoint contribution. -/
noncomputable def squareRootEndpointR (N n : ℕ) : ℝ :=
  if Nat.sqrt (2 * N) < n - 1 then 1 / ((n - 1 : ℕ) : ℝ) else 0

/-- Exact three-range partition of the full distance sum. -/
theorem roughTailQ_zero_eq_threePieces {n Y₀ Z : ℕ} (hY₀Z : Y₀ ≤ Z)
    (hZn : Z < n) :
    roughTailQ n 0 =
      fixedPowerPieceQ Y₀ n + transitionPieceQ Y₀ Z n + roughTailQ n Z := by
  let f : ℕ → ℚ := fun d ↦ roughIndicatorQ n d / (d : ℚ)
  have htop : Finset.Ioo 0 n = Finset.Ioc 0 (n - 1) := by
    ext d
    simp
    omega
  have htail : Finset.Ioo Z n = Finset.Ioc Z (n - 1) := by
    ext d
    simp
    omega
  have hZn' : Z ≤ n - 1 := by omega
  simp only [roughTailQ, fixedPowerPieceQ, transitionPieceQ]
  rw [htop, htail]
  change (∑ d ∈ Finset.Ioc 0 (n - 1), f d) =
    (∑ d ∈ Finset.Ioc 0 Y₀, f d) +
      (∑ d ∈ Finset.Ioc Y₀ Z, f d) +
        ∑ d ∈ Finset.Ioc Z (n - 1), f d
  rw [Finset.sum_Ioc_consecutive f (Nat.zero_le Y₀) hY₀Z,
    Finset.sum_Ioc_consecutive f (Nat.zero_le Z) hZn']

theorem sqrt_two_mul_lt_succ (N : ℕ) : Nat.sqrt (2 * N) < N + 1 := by
  rw [Nat.sqrt_lt']
  nlinarith

/-- Pointwise decomposition on the dyadic interval into the fixed-power,
transition, shifted-prime, and explicit endpoint contributions. -/
theorem fullRoughSumR_eq_pieces_on_dyadic {N Y₀ n : ℕ}
    (hY₀ : Y₀ ≤ Nat.sqrt (2 * N)) (hn : n ∈ dyadicInterval N) :
    fullRoughSumR n = fixedPowerPieceR Y₀ n +
      transitionPieceR Y₀ (Nat.sqrt (2 * N)) n +
      (squareRootPrimeTailR N n + squareRootEndpointR N n) := by
  have hn_data := Finset.mem_Ioc.mp hn
  have hZ_lt_n : Nat.sqrt (2 * N) < n :=
    (sqrt_two_mul_lt_succ N).trans_le hn_data.1
  have hsplit := roughTailQ_zero_eq_threePieces hY₀ hZ_lt_n
  have htail := shiftedPrimeTail_identity_sqrt hn_data.1 hn_data.2
  have hcastSplit := congrArg (fun q : ℚ ↦ (q : ℝ)) hsplit
  have hcastTail := congrArg (fun q : ℚ ↦ (q : ℝ)) htail
  simp only [Rat.cast_add] at hcastSplit hcastTail
  rw [fullRoughSumR, fixedPowerPieceR, transitionPieceR,
    squareRootPrimeTailR, squareRootEndpointR]
  calc
    (roughTailQ n 0 : ℝ) =
        (fixedPowerPieceQ Y₀ n : ℝ) +
          (transitionPieceQ Y₀ (Nat.sqrt (2 * N)) n : ℝ) +
          (roughTailQ n (Nat.sqrt (2 * N)) : ℝ) := hcastSplit
    _ = (fixedPowerPieceQ Y₀ n : ℝ) +
          (transitionPieceQ Y₀ (Nat.sqrt (2 * N)) n : ℝ) +
          ((if Nat.sqrt (2 * N) < n - 1 then
              1 / ((n - 1 : ℕ) : ℚ) else 0 : ℚ) : ℝ) +
            (shiftedPrimeTailQ n (Nat.sqrt (2 * N)) : ℝ) := by
      rw [hcastTail]
      ring
    _ = (fixedPowerPieceQ Y₀ n : ℝ) +
          (transitionPieceQ Y₀ (Nat.sqrt (2 * N)) n : ℝ) +
          ((shiftedPrimeTailQ n (Nat.sqrt (2 * N)) : ℝ) +
            ((if Nat.sqrt (2 * N) < n - 1 then
              1 / ((n - 1 : ℕ) : ℚ) else 0 : ℚ) : ℝ)) := by ring
    _ = _ := by
      by_cases hcut : Nat.sqrt (2 * N) < n - 1 <;> simp [hcut]

/-- The paper's sharp fixed-power input, with an explicit finite constant. -/
def FixedPowerVarianceInput (N Y₀ : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧
    dyadicVariance N (fixedPowerPieceR Y₀) ≤ C * N

/-- The separate transition-range input, with an explicit finite constant. -/
def TransitionVarianceInput (N Y₀ : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧
    dyadicVariance N (transitionPieceR Y₀ (Nat.sqrt (2 * N))) ≤ C * N

/-- The shifted-prime second-moment input, with an explicit finite constant. -/
def ShiftedPrimeVarianceInput (N : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧
    dyadicVariance N (squareRootPrimeTailR N) ≤ C * N

theorem sq_add_two_le (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

/-- Two-piece finite variance inequality, used only to adjoin the explicit
endpoint term to the shifted-prime tail. -/
theorem dyadicVariance_add_two_le (N : ℕ) (f g : ℕ → ℝ) :
    dyadicVariance N (fun n ↦ f n + g n) ≤
      2 * (dyadicVariance N f + dyadicVariance N g) := by
  rw [dyadicVariance, dyadicVariance, dyadicVariance, dyadicMean_add]
  calc
    (∑ n ∈ dyadicInterval N,
        (f n + g n - (dyadicMean N f + dyadicMean N g)) ^ 2) ≤
        ∑ n ∈ dyadicInterval N,
          2 * ((f n - dyadicMean N f) ^ 2 +
            (g n - dyadicMean N g) ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      calc
        (f n + g n - (dyadicMean N f + dyadicMean N g)) ^ 2 =
            ((f n - dyadicMean N f) + (g n - dyadicMean N g)) ^ 2 := by ring
        _ ≤ 2 * ((f n - dyadicMean N f) ^ 2 +
            (g n - dyadicMean N g) ^ 2) :=
          sq_add_two_le (f n - dyadicMean N f) (g n - dyadicMean N g)
    _ = 2 * ((∑ n ∈ dyadicInterval N, (f n - dyadicMean N f) ^ 2) +
          ∑ n ∈ dyadicInterval N, (g n - dyadicMean N g) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem dyadicMean_mem_Icc_of_mem_Icc {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℝ} {c : ℝ} (_hc : 0 ≤ c)
    (hf : ∀ n ∈ dyadicInterval N, 0 ≤ f n ∧ f n ≤ c) :
    0 ≤ dyadicMean N f ∧ dyadicMean N f ≤ c := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_nonneg : 0 ≤ ∑ n ∈ dyadicInterval N, f n :=
    Finset.sum_nonneg fun n hn ↦ (hf n hn).1
  have hsum_le : (∑ n ∈ dyadicInterval N, f n) ≤ (N : ℝ) * c := by
    calc
      (∑ n ∈ dyadicInterval N, f n) ≤
          ∑ _n ∈ dyadicInterval N, c :=
        Finset.sum_le_sum fun n hn ↦ (hf n hn).2
      _ = (N : ℝ) * c := by simp [card_dyadicInterval, nsmul_eq_mul]
  constructor
  · rw [dyadicMean]
    exact div_nonneg hsum_nonneg hNreal.le
  · rw [dyadicMean]
    exact (div_le_iff₀ hNreal).2 (by simpa [mul_comm] using hsum_le)

theorem squareRootEndpoint_nonneg_le {N n : ℕ} (hN : 0 < N)
    (hn : n ∈ dyadicInterval N) :
    0 ≤ squareRootEndpointR N n ∧ squareRootEndpointR N n ≤ 1 / (N : ℝ) := by
  have hn_data := Finset.mem_Ioc.mp hn
  have hN_le : N ≤ n - 1 := by omega
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [squareRootEndpointR]
  split_ifs
  · constructor
    · positivity
    · apply one_div_le_one_div_of_le hNreal
      exact_mod_cast hN_le
  · exact ⟨le_rfl, by positivity⟩

/-- The deterministic `1/(n-1)` endpoint has a precise finite variance bound
`1/N` on `(N,2N]`. -/
theorem squareRootEndpoint_variance_le {N : ℕ} (hN : 0 < N) :
    dyadicVariance N (squareRootEndpointR N) ≤ 1 / (N : ℝ) := by
  let c : ℝ := 1 / (N : ℝ)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 ≤ c := by positivity
  have hpoint : ∀ n ∈ dyadicInterval N,
      0 ≤ squareRootEndpointR N n ∧ squareRootEndpointR N n ≤ c := by
    intro n hn
    exact squareRootEndpoint_nonneg_le hN hn
  have hmean := dyadicMean_mem_Icc_of_mem_Icc hN hc hpoint
  rw [dyadicVariance]
  calc
    (∑ n ∈ dyadicInterval N,
        (squareRootEndpointR N n - dyadicMean N (squareRootEndpointR N)) ^ 2) ≤
        ∑ _n ∈ dyadicInterval N, c ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply sq_le_sq'
      · linarith [(hpoint n hn).1]
      · linarith [(hpoint n hn).2]
    _ = (N : ℝ) * c ^ 2 := by simp [card_dyadicInterval, nsmul_eq_mul]
    _ = 1 / (N : ℝ) := by
      dsimp [c]
      field_simp

/-- Exact finite constant combination behind
`prop:conditional-full-variance`.  The additive `6/N` is the fully exposed
contribution of the possible `1/(n-1)` endpoint. -/
theorem conditionalFullVariance_explicit {N Y₀ : ℕ} {Cfix Ctr Cprime : ℝ}
    (hN : 0 < N) (hY₀ : Y₀ ≤ Nat.sqrt (2 * N))
    (hfix : FixedPowerVarianceInput N Y₀ Cfix)
    (htr : TransitionVarianceInput N Y₀ Ctr)
    (hprime : ShiftedPrimeVarianceInput N Cprime) :
    dyadicVariance N fullRoughSumR ≤
      (3 * Cfix + 3 * Ctr + 6 * Cprime) * N + 6 / (N : ℝ) := by
  have hdecomp : ∀ n ∈ dyadicInterval N,
      fullRoughSumR n = fixedPowerPieceR Y₀ n +
        transitionPieceR Y₀ (Nat.sqrt (2 * N)) n +
        (squareRootPrimeTailR N n + squareRootEndpointR N n) :=
    fun n hn ↦ fullRoughSumR_eq_pieces_on_dyadic hY₀ hn
  have hvariance_congr :
      dyadicVariance N fullRoughSumR =
        dyadicVariance N (fun n ↦ fixedPowerPieceR Y₀ n +
          transitionPieceR Y₀ (Nat.sqrt (2 * N)) n +
          (squareRootPrimeTailR N n + squareRootEndpointR N n)) := by
    rw [dyadicVariance, dyadicVariance]
    have hmean : dyadicMean N fullRoughSumR =
        dyadicMean N (fun n ↦ fixedPowerPieceR Y₀ n +
          transitionPieceR Y₀ (Nat.sqrt (2 * N)) n +
          (squareRootPrimeTailR N n + squareRootEndpointR N n)) := by
      rw [dyadicMean, dyadicMean]
      congr 1
      apply Finset.sum_congr rfl
      exact hdecomp
    rw [hmean]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hdecomp n hn]
  rw [hvariance_congr]
  calc
    dyadicVariance N (fun n ↦ fixedPowerPieceR Y₀ n +
        transitionPieceR Y₀ (Nat.sqrt (2 * N)) n +
        (squareRootPrimeTailR N n + squareRootEndpointR N n)) ≤
        3 * (dyadicVariance N (fixedPowerPieceR Y₀) +
          dyadicVariance N (transitionPieceR Y₀ (Nat.sqrt (2 * N))) +
          dyadicVariance N
            (fun n ↦ squareRootPrimeTailR N n + squareRootEndpointR N n)) :=
      dyadicVariance_add_three_le N _ _ _
    _ ≤ 3 * (Cfix * N + Ctr * N +
          2 * (Cprime * N + 1 / (N : ℝ))) := by
      gcongr
      · exact hfix.2
      · exact htr.2
      · exact (dyadicVariance_add_two_le N _ _).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add hprime.2 (squareRootEndpoint_variance_le hN)) (by norm_num))
    _ = (3 * Cfix + 3 * Ctr + 6 * Cprime) * N + 6 / (N : ℝ) := by ring

/-- Pure `K*N` form of the same conditional criterion. -/
theorem conditionalFullVariance {N Y₀ : ℕ} {Cfix Ctr Cprime : ℝ}
    (hN : 0 < N) (hY₀ : Y₀ ≤ Nat.sqrt (2 * N))
    (hfix : FixedPowerVarianceInput N Y₀ Cfix)
    (htr : TransitionVarianceInput N Y₀ Ctr)
    (hprime : ShiftedPrimeVarianceInput N Cprime) :
    dyadicVariance N fullRoughSumR ≤
      (3 * Cfix + 3 * Ctr + 6 * Cprime + 6) * N := by
  have hbase := conditionalFullVariance_explicit hN hY₀ hfix htr hprime
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 1 / (N : ℝ) ≤ N := by
    calc
      1 / (N : ℝ) ≤ 1 := by
        simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hNreal
      _ ≤ N := hNreal
  calc
    dyadicVariance N fullRoughSumR ≤
        (3 * Cfix + 3 * Ctr + 6 * Cprime) * N + 6 / (N : ℝ) := hbase
    _ ≤ (3 * Cfix + 3 * Ctr + 6 * Cprime) * N + 6 * N := by
      have h6 : 6 / (N : ℝ) ≤ 6 * N := by
        calc
          6 / (N : ℝ) = 6 * (1 / (N : ℝ)) := by ring
          _ ≤ 6 * N := mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith
    _ = (3 * Cfix + 3 * Ctr + 6 * Cprime + 6) * N := by ring

/-- Canonical `L(n)` form of the conditional full-variance criterion. -/
theorem conditionalFullVariance_selfRoughSum {N Y₀ : ℕ}
    {Cfix Ctr Cprime : ℝ} (hN : 0 < N)
    (hY₀ : Y₀ ≤ Nat.sqrt (2 * N))
    (hfix : FixedPowerVarianceInput N Y₀ Cfix)
    (htr : TransitionVarianceInput N Y₀ Ctr)
    (hprime : ShiftedPrimeVarianceInput N Cprime) :
    dyadicVariance N (fun n ↦ (selfRoughSumQ n : ℝ)) ≤
      (3 * Cfix + 3 * Ctr + 6 * Cprime + 6) * N := by
  have hfun : (fun n ↦ (selfRoughSumQ n : ℝ)) = fullRoughSumR := by
    funext n
    exact (fullRoughSumR_eq_selfRoughSumQ n).symm
  rw [hfun]
  exact conditionalFullVariance hN hY₀ hfix htr hprime

end ErdosAverageCertificates
