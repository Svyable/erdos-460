module
public import ErdosAverageCertificates.Main.AlmostAllReduction
public import ErdosAverageCertificates.Analytic.MertensBridge

@[expose] public section


/-!
# Finite assembly of the average-order theorem

This module isolates the final sandwich argument for `thm:main`.  Its analytic
inputs are explicit eventual linear-error statements for the self-rough and
upper-residual means.  Once those two estimates are proved, the exact
extremal average follows with a concrete combined constant.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- Partial sum of the exact extremal quantity over `1 ≤ n ≤ N`. -/
noncomputable def extremalPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, extremal n

/-- Partial sum of the self-rough lower model. -/
noncomputable def selfRoughPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, selfRoughSum n

/-- Partial sum of the bounded-dual residual. -/
noncomputable def upperResidualPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, upperResidual n

/-- A function has eventual additive error at most a constant times `N`
relative to a specified main term. -/
def HasLinearError (f mainTerm : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |f N - mainTerm N| ≤ C * N

/-- The exact main term in the paper's average-order theorem. -/
noncomputable def erdosAverageMainTerm (N : ℕ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) * N *
    Real.log (Real.log N)

theorem boundedDualConstant_nonneg : 0 ≤ boundedDualConstant := by
  norm_num [boundedDualConstant]

/-- Summing the unconditional pointwise lower sandwich. -/
theorem selfRoughPartialSum_le_extremalPartialSum (N : ℕ) :
    selfRoughPartialSum N ≤ extremalPartialSum N := by
  unfold selfRoughPartialSum extremalPartialSum
  apply Finset.sum_le_sum
  intro n _hn
  exact selfRoughSum_le_extremal n

/-- Summing the unconditional bounded-dual upper sandwich. -/
theorem extremalPartialSum_le_dual (N : ℕ) :
    extremalPartialSum N ≤
      (N : ℝ) * boundedDualConstant + upperResidualPartialSum N := by
  unfold extremalPartialSum upperResidualPartialSum
  calc
    (∑ n ∈ Finset.Icc 1 N, extremal n) ≤
        ∑ n ∈ Finset.Icc 1 N,
          (boundedDualConstant + upperResidual n) := by
      apply Finset.sum_le_sum
      intro n _hn
      exact extremal_le_boundedDual_all n
    _ = (N : ℝ) * boundedDualConstant +
        ∑ n ∈ Finset.Icc 1 N, upperResidual n := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp

theorem linearError_lower {f mainTerm : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (h : |f N - mainTerm N| ≤ C * N) :
    mainTerm N - C * N ≤ f N := by
  have hneg := (abs_le.mp h).1
  linarith

theorem linearError_upper {f mainTerm : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (h : |f N - mainTerm N| ≤ C * N) :
    f N ≤ mainTerm N + C * N := by
  have hpos := (abs_le.mp h).2
  linarith

/-- Exact finite form of the final average-order sandwich. -/
theorem extremalPartialSum_error_le
    {mainTerm : ℕ → ℝ} {Cₗ Cᵤ : ℝ} (hCₗ : 0 ≤ Cₗ) (hCᵤ : 0 ≤ Cᵤ)
    {N : ℕ}
    (hLower : |selfRoughPartialSum N - mainTerm N| ≤ Cₗ * N)
    (hUpper : |upperResidualPartialSum N - mainTerm N| ≤ Cᵤ * N) :
    |extremalPartialSum N - mainTerm N| ≤
      (boundedDualConstant + Cₗ + Cᵤ) * N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hC0 := boundedDualConstant_nonneg
  have hlower : mainTerm N - Cₗ * N ≤ extremalPartialSum N :=
    (linearError_lower hLower).trans (selfRoughPartialSum_le_extremalPartialSum N)
  have hupper : extremalPartialSum N ≤
      (N : ℝ) * boundedDualConstant + mainTerm N + Cᵤ * N :=
    (extremalPartialSum_le_dual N).trans (by
      have hu := linearError_upper hUpper
      linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- `thm:main` follows formally from the two model mean estimates. -/
theorem averageOrder_of_model_linearErrors {mainTerm : ℕ → ℝ}
    (hLower : HasLinearError selfRoughPartialSum mainTerm)
    (hUpper : HasLinearError upperResidualPartialSum mainTerm) :
    HasLinearError extremalPartialSum mainTerm := by
  rcases hLower with ⟨Cₗ, hCₗ, Nₗ, hLower⟩
  rcases hUpper with ⟨Cᵤ, hCᵤ, Nᵤ, hUpper⟩
  refine ⟨boundedDualConstant + Cₗ + Cᵤ, ?_, max Nₗ Nᵤ, ?_⟩
  · exact add_nonneg (add_nonneg boundedDualConstant_nonneg hCₗ) hCᵤ
  · intro N hN
    exact extremalPartialSum_error_le hCₗ hCᵤ
      (hLower N ((le_max_left _ _).trans hN))
      (hUpper N ((le_max_right _ _).trans hN))

/-- Paper-main-term specialization of the average-order assembly. -/
theorem erdos_averageOrder_of_model_linearErrors
    (hLower : HasLinearError selfRoughPartialSum erdosAverageMainTerm)
    (hUpper : HasLinearError upperResidualPartialSum erdosAverageMainTerm) :
    HasLinearError extremalPartialSum erdosAverageMainTerm :=
  averageOrder_of_model_linearErrors hLower hUpper

theorem hasLinearError_zero (f : ℕ → ℝ) : HasLinearError f f := by
  exact ⟨0, le_rfl, 0, fun N _ ↦ by simp⟩

theorem HasLinearError.const_mul {f mainTerm : ℕ → ℝ}
    (h : HasLinearError f mainTerm) (c : ℝ) :
    HasLinearError (fun N ↦ c * f N) (fun N ↦ c * mainTerm N) := by
  rcases h with ⟨C, hC, N₀, h⟩
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, N₀, ?_⟩
  intro N hN
  rw [show c * f N - c * mainTerm N = c * (f N - mainTerm N) by ring,
    abs_mul]
  calc
    |c| * |f N - mainTerm N| ≤ |c| * (C * N) :=
      mul_le_mul_of_nonneg_left (h N hN) (abs_nonneg _)
    _ = (|c| * C) * N := by ring

theorem HasLinearError.trans_main {f g h : ℕ → ℝ}
    (hfg : HasLinearError f g) (hgh : HasLinearError g h) :
    HasLinearError f h := by
  rcases hfg with ⟨C₁, hC₁, N₁, hfg⟩
  rcases hgh with ⟨C₂, hC₂, N₂, hgh⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro N hN
  have h₁ := hfg N ((le_max_left _ _).trans hN)
  have h₂ := hgh N ((le_max_right _ _).trans hN)
  calc
    |f N - h N| = |(f N - g N) + (g N - h N)| := by ring_nf
    _ ≤ |f N - g N| + |g N - h N| := abs_add_le _ _
    _ ≤ C₁ * N + C₂ * N := add_le_add h₁ h₂
    _ = (C₁ + C₂) * N := by ring

theorem HasLinearError.symm {f g : ℕ → ℝ} (h : HasLinearError f g) :
    HasLinearError g f := by
  rcases h with ⟨C, hC, N₀, h⟩
  exact ⟨C, hC, N₀, fun N hN ↦ by simpa only [abs_sub_comm] using h N hN⟩

/-! ## The averaged prime-harmonic benchmark -/

/-- The pointwise Erdős prime benchmark containing exactly the primes below `n`. -/
noncomputable def primeBenchmark (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesBelow, 1 / (p : ℝ)

/-- Average of the prime benchmark over `1 ≤ n ≤ N`. -/
noncomputable def primeBenchmarkPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, primeBenchmark n

theorem primesBelow_eq_ambient_filter {N n : ℕ} (hn : n ≤ N) :
    n.primesBelow = N.primesBelow.filter (· < n) := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter]
  constructor
  · rintro ⟨hpn, hp⟩
    exact ⟨⟨hpn.trans_le hn, hp⟩, hpn⟩
  · rintro ⟨⟨_hpN, hp⟩, hpn⟩
    exact ⟨hpn, hp⟩

theorem primeBenchmark_eq_ambient {N n : ℕ} (hn : n ≤ N) :
    primeBenchmark n =
      ∑ p ∈ N.primesBelow, if p < n then 1 / (p : ℝ) else 0 := by
  unfold primeBenchmark
  rw [primesBelow_eq_ambient_filter hn, Finset.sum_filter]

theorem primeBenchmarkPartialSum_eq_weighted (N : ℕ) :
    primeBenchmarkPartialSum N =
      ∑ p ∈ N.primesBelow, ((N - p : ℕ) : ℝ) / p := by
  unfold primeBenchmarkPartialSum
  calc
    (∑ n ∈ Finset.Icc 1 N, primeBenchmark n) =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ N.primesBelow, if p < n then 1 / (p : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact primeBenchmark_eq_ambient (Finset.mem_Icc.mp hn).2
    _ = ∑ p ∈ N.primesBelow,
          ∑ n ∈ Finset.Icc 1 N, if p < n then 1 / (p : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ p ∈ N.primesBelow, ((N - p : ℕ) : ℝ) / p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      have hfilter : (Finset.Icc 1 N).filter (p < ·) = Finset.Ioc p N := by
        ext n
        have hp2 := Nat.two_le_of_mem_primesBelow hp
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hfilter]
      simp [div_eq_mul_inv]

theorem primesBelow_subset_primesUpTo (N : ℕ) :
    N.primesBelow ⊆ primesUpTo N := by
  intro p hp
  exact mem_primesUpTo.mpr
    ⟨Nat.prime_of_mem_primesBelow hp, (Nat.lt_of_mem_primesBelow hp).le⟩

theorem primeWeighted_sum_extend (N : ℕ) :
    (∑ p ∈ N.primesBelow, ((N - p : ℕ) : ℝ) / p) =
      ∑ p ∈ primesUpTo N, ((N - p : ℕ) : ℝ) / p := by
  apply Finset.sum_subset (primesBelow_subset_primesUpTo N)
  intro p hpUp hpBelow
  have hp' := mem_primesUpTo.mp hpUp
  have hnotlt : ¬p < N := by
    intro hpN
    exact hpBelow (Nat.mem_primesBelow.mpr ⟨hpN, hp'.1⟩)
  have : p = N := by omega
  subst p
  simp

theorem primeBenchmarkPartialSum_exact (N : ℕ) :
    primeBenchmarkPartialSum N =
      (N : ℝ) * primeReciprocalSum N - primeCount N := by
  rw [primeBenchmarkPartialSum_eq_weighted, primeWeighted_sum_extend]
  unfold primeReciprocalSum primeCount
  rw [Finset.mul_sum]
  have hcard : ((primesUpTo N).card : ℝ) =
      ∑ _p ∈ primesUpTo N, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := mem_primesUpTo.mp hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.1.ne_zero
  have hcast : ((N - p : ℕ) : ℝ) = (N : ℝ) - p := by
    exact_mod_cast Nat.cast_sub hp'.2
  rw [hcast]
  field_simp

/-- The averaged prime benchmark is `N log log N + O(N)`, derived from the
proved prime-reciprocal Mertens theorem and the trivial prime-count bound. -/
theorem primeBenchmark_hasLinearError :
    HasLinearError primeBenchmarkPartialSum
      (fun N ↦ (N : ℝ) * Real.log (Real.log N)) := by
  obtain ⟨C, hC⟩ := primeReciprocalSum_loglog_bounded
  have hC0 : 0 ≤ C :=
    (abs_nonneg (primeReciprocalSum 2 - Real.log (Real.log (2 : ℝ)))).trans
      (hC 2 (by norm_num))
  refine ⟨C + 1, by positivity, 2, ?_⟩
  intro N hN
  rw [primeBenchmarkPartialSum_exact]
  have hM := hC N hN
  have hpiNat := primeCount_le N
  have hpi0 : (0 : ℝ) ≤ primeCount N := by positivity
  have hpi : (primeCount N : ℝ) ≤ N := by exact_mod_cast hpiNat
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc
    |(N : ℝ) * primeReciprocalSum N - primeCount N -
        (N : ℝ) * Real.log (Real.log N)| =
        |(N : ℝ) *
          (primeReciprocalSum N - Real.log (Real.log N)) - primeCount N| := by
      congr 1
      ring
    _ ≤ |(N : ℝ) *
          (primeReciprocalSum N - Real.log (Real.log N))| +
          |(primeCount N : ℝ)| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using
        (abs_add_le ((N : ℝ) *
          (primeReciprocalSum N - Real.log (Real.log N)))
          (-(primeCount N : ℝ)))
    _ ≤ (N : ℝ) * C + N := by
      rw [abs_mul, abs_of_nonneg hNR, abs_of_nonneg hpi0]
      exact add_le_add (mul_le_mul_of_nonneg_left hM hNR) hpi
    _ = (C + 1) * N := by ring

/-- The coefficient `e⁻γ` is strictly between zero and one. -/
theorem erdosAverageCoefficient_mem_Ioo :
    Real.exp (-Real.eulerMascheroniConstant) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  have hγ : 0 < Real.eulerMascheroniConstant :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans
      Real.one_half_lt_eulerMascheroniConstant
  exact neg_lt_zero.mpr hγ

/-- Main scale of the averaged prime benchmark. -/
noncomputable def primeBenchmarkMainTerm (N : ℕ) : ℝ :=
  (N : ℝ) * Real.log (Real.log N)

theorem erdosAverageMainTerm_eq (N : ℕ) :
    erdosAverageMainTerm N =
      Real.exp (-Real.eulerMascheroniConstant) * primeBenchmarkMainTerm N := by
  simp only [erdosAverageMainTerm, primeBenchmarkMainTerm]
  ring

/-- The first assertion of `cor:average-saving` is a formal consequence of
`thm:main` and the proved averaged prime Mertens estimate. -/
theorem erdos_averageSaving_of_averageOrder
    (hMain : HasLinearError extremalPartialSum erdosAverageMainTerm) :
    HasLinearError extremalPartialSum
      (fun N ↦ Real.exp (-Real.eulerMascheroniConstant) *
        primeBenchmarkPartialSum N) := by
  have htermEq : erdosAverageMainTerm =
      (fun N ↦ Real.exp (-Real.eulerMascheroniConstant) *
        primeBenchmarkMainTerm N) := by
    funext N
    exact erdosAverageMainTerm_eq N
  have hMain' : HasLinearError extremalPartialSum
      (fun N ↦ Real.exp (-Real.eulerMascheroniConstant) *
        primeBenchmarkMainTerm N) := by
    rwa [← htermEq]
  have hPrime : HasLinearError primeBenchmarkPartialSum primeBenchmarkMainTerm := by
    change HasLinearError primeBenchmarkPartialSum
      (fun N ↦ (N : ℝ) * Real.log (Real.log N))
    exact primeBenchmark_hasLinearError
  exact hMain'.trans_main (hPrime.const_mul
    (Real.exp (-Real.eulerMascheroniConstant))).symm

/-- The second assertion of `cor:average-saving`: once the average-order
theorem is known, the extremal average falls below the averaged prime
benchmark by the explicit positive proportion `1 - e⁻ᵞ` of its main
scale, up to a linear error. -/
theorem erdos_averageSaving_inequality_of_averageOrder
    (hMain : HasLinearError extremalPartialSum erdosAverageMainTerm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      extremalPartialSum N ≤ primeBenchmarkPartialSum N -
        (1 - Real.exp (-Real.eulerMascheroniConstant)) *
          primeBenchmarkMainTerm N + C * N := by
  rcases hMain with ⟨C₁, hC₁, N₁, hMain⟩
  rcases primeBenchmark_hasLinearError with ⟨C₂, hC₂, N₂, hPrime⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro N hN
  have hMainUpper := linearError_upper
    (hMain N ((le_max_left N₁ N₂).trans hN))
  have hPrimeLower :
      primeBenchmarkMainTerm N - C₂ * N ≤ primeBenchmarkPartialSum N := by
    apply linearError_lower
    change |primeBenchmarkPartialSum N -
      ((N : ℝ) * Real.log (Real.log N))| ≤ C₂ * N
    exact hPrime N ((le_max_right N₁ N₂).trans hN)
  rw [erdosAverageMainTerm_eq] at hMainUpper
  linarith

end

end ErdosAverageCertificates
