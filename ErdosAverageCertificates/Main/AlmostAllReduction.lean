module
public import ErdosAverageCertificates.Certificates.SelfRough
public import ErdosAverageCertificates.Main.UpperMeanIdentity

@[expose] public section


/-!
# Finite almost-all reduction

This file isolates the finite Markov argument underlying `thm:almost-all`.
The combinatorial sandwich is unconditional.  The paper-facing exceptional
set estimates take the lower and upper first-moment bounds as explicit
hypotheses; no analytic asymptotic is asserted here.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- File-local classical decidability for exceptional-set predicates. -/
local instance classicalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The nonnegative pointwise gap reduced in `thm:almost-all`. -/
noncomputable def extremalGap (n : ℕ) : ℝ :=
  extremal n - selfRoughSum n

/-- The fixed-scale exceptional set
`{1 ≤ n ≤ N | M(n)-L(n) > η L}`. -/
noncomputable def extremalExceptionalSet (N : ℕ) (η L : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n ↦ η * L < extremalGap n

@[simp]
theorem mem_extremalExceptionalSet {N n : ℕ} {η L : ℝ} :
    n ∈ extremalExceptionalSet N η L ↔
      1 ≤ n ∧ n ≤ N ∧ η * L < extremalGap n := by
  classical
  simp [extremalExceptionalSet, and_assoc]

/-- The bounded-dual upper estimate actually holds for every natural `n`;
the paper states it only on the asymptotic domain `n ≥ 3`. -/
theorem extremal_le_boundedDual_all (n : ℕ) :
    extremal n ≤ boundedDualConstant + upperResidual n := by
  obtain ⟨A, hA, hweight⟩ := exists_extremizer n
  change ((extremalQ n : ℚ) : ℝ) ≤ boundedDualConstant + upperResidual n
  rw [← hweight, cast_shiftedWeightQ]
  simpa only [boundedDualConstant] using
    shiftedWeightR_le_seventy_add_upperResidual hA

/-- The unconditional pointwise sandwich `L(n) ≤ M(n) ≤ C₀+U(n)`. -/
theorem pointwise_extremal_sandwich (n : ℕ) :
    selfRoughSum n ≤ extremal n ∧
      extremal n ≤ boundedDualConstant + upperResidual n :=
  ⟨selfRoughSum_le_extremal n, extremal_le_boundedDual_all n⟩

theorem extremalGap_nonneg (n : ℕ) : 0 ≤ extremalGap n := by
  unfold extremalGap
  exact sub_nonneg.mpr (selfRoughSum_le_extremal n)

/-- The pointwise upper estimate for the nonnegative gap. -/
theorem extremalGap_le_dualGap (n : ℕ) :
    extremalGap n ≤
      boundedDualConstant + upperResidual n - selfRoughSum n := by
  unfold extremalGap
  linarith [extremal_le_boundedDual_all n]

/-- A finite Markov inequality for a nonnegative real-valued function. -/
theorem card_filter_lt_le_sum_div {α : Type*}
    (s : Finset α) (f : α → ℝ) {t : ℝ} (ht : 0 < t)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ((s.filter fun i ↦ t < f i).card : ℝ) ≤
      (∑ i ∈ s, f i) / t := by
  rw [le_div_iff₀ ht]
  calc
    ((s.filter fun i ↦ t < f i).card : ℝ) * t =
        ∑ i ∈ s.filter (fun i ↦ t < f i), t := by simp
    _ ≤ ∑ i ∈ s.filter (fun i ↦ t < f i), f i := by
      apply Finset.sum_le_sum
      intro i hi
      exact ((Finset.mem_filter.mp hi).2).le
    _ ≤ ∑ i ∈ s, f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      exact hf i hi

/-- Markov bound for the exact extremal gap, given any finite upper bound on
its first moment. -/
theorem card_extremalExceptionalSet_le_of_gap_sum {N : ℕ} {η L B : ℝ}
    (hη : 0 < η) (hL : 0 < L)
    (hgap : ∑ n ∈ Finset.Icc 1 N, extremalGap n ≤ B) :
    ((extremalExceptionalSet N η L).card : ℝ) ≤ B / (η * L) := by
  have hmarkov := card_filter_lt_le_sum_div
    (Finset.Icc 1 N) extremalGap (mul_pos hη hL)
    (fun n _ ↦ extremalGap_nonneg n)
  rw [extremalExceptionalSet]
  exact hmarkov.trans (div_le_div_of_nonneg_right hgap (mul_pos hη hL).le)

/-- Cancellation of a common main term in lower and upper first-moment
bounds.  The errors remain explicit finite parameters. -/
theorem sum_extremalGap_le_of_mean_errors {N : ℕ}
    {mainTerm lowerError upperError : ℝ}
    (hLower : mainTerm - lowerError ≤
      ∑ n ∈ Finset.Icc 1 N, selfRoughSum n)
    (hUpper : (∑ n ∈ Finset.Icc 1 N, upperResidual n) ≤
      mainTerm + upperError) :
    ∑ n ∈ Finset.Icc 1 N, extremalGap n ≤
      (N : ℝ) * boundedDualConstant + lowerError + upperError := by
  calc
    ∑ n ∈ Finset.Icc 1 N, extremalGap n ≤
        ∑ n ∈ Finset.Icc 1 N,
          (boundedDualConstant + upperResidual n - selfRoughSum n) := by
      apply Finset.sum_le_sum
      intro n _
      exact extremalGap_le_dualGap n
    _ = (N : ℝ) * boundedDualConstant +
          (∑ n ∈ Finset.Icc 1 N, upperResidual n) -
          ∑ n ∈ Finset.Icc 1 N, selfRoughSum n := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      simp
    _ ≤ (N : ℝ) * boundedDualConstant + lowerError + upperError := by
      linarith

/-- Concrete exceptional-set estimate from explicit finite lower and upper
mean errors. -/
theorem card_extremalExceptionalSet_le_of_mean_errors {N : ℕ}
    {η L mainTerm lowerError upperError : ℝ}
    (hη : 0 < η) (hL : 0 < L)
    (hLower : mainTerm - lowerError ≤
      ∑ n ∈ Finset.Icc 1 N, selfRoughSum n)
    (hUpper : (∑ n ∈ Finset.Icc 1 N, upperResidual n) ≤
      mainTerm + upperError) :
    ((extremalExceptionalSet N η L).card : ℝ) ≤
      ((N : ℝ) * boundedDualConstant + lowerError + upperError) /
        (η * L) := by
  exact card_extremalExceptionalSet_le_of_gap_sum hη hL
    (sum_extremalGap_le_of_mean_errors hLower hUpper)

/-- Paper-facing finite reduction with linear first-moment error constants.

This is ready to instantiate after proving the paper's lower and upper mean
estimates.  Those analytic estimates are hypotheses here, so this theorem
does not claim their asymptotic content unconditionally. -/
theorem finite_almostAll_reduction {N : ℕ}
    {η L mainTerm lowerConstant upperConstant : ℝ}
    (hη : 0 < η) (hL : 0 < L)
    (hLower : mainTerm - lowerConstant * N ≤
      ∑ n ∈ Finset.Icc 1 N, selfRoughSum n)
    (hUpper : (∑ n ∈ Finset.Icc 1 N, upperResidual n) ≤
      mainTerm + upperConstant * N) :
    (∀ n ∈ Finset.Icc 1 N,
      selfRoughSum n ≤ extremal n ∧
        extremal n ≤ boundedDualConstant + upperResidual n) ∧
    ((extremalExceptionalSet N η L).card : ℝ) ≤
      ((boundedDualConstant + lowerConstant + upperConstant) * N) /
        (η * L) := by
  constructor
  · intro n _
    exact pointwise_extremal_sandwich n
  · have h := card_extremalExceptionalSet_le_of_mean_errors hη hL hLower hUpper
    convert h using 1
    ring

/-- Exceptional set for a variable pointwise scale. -/
noncomputable def scaledExtremalExceptionalSet
    (N : ℕ) (η : ℝ) (scale : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n ↦ η * scale n < extremalGap n

@[simp]
theorem mem_scaledExtremalExceptionalSet {N n : ℕ} {η : ℝ}
    {scale : ℕ → ℝ} :
    n ∈ scaledExtremalExceptionalSet N η scale ↔
      1 ≤ n ∧ n ≤ N ∧ η * scale n < extremalGap n := by
  classical
  simp [scaledExtremalExceptionalSet, and_assoc]

/-- Discarding the first `K` integers converts a variable scale to a fixed
scale whenever `scale n ≥ cL` above `K`.  The factor `c` is explicit. -/
theorem scaled_exceptional_card_le_fixed {N K : ℕ} {η c L : ℝ}
    {scale : ℕ → ℝ} (hη : 0 ≤ η)
    (hcompare : ∀ n ∈ Finset.Icc 1 N, K < n → c * L ≤ scale n) :
    (scaledExtremalExceptionalSet N η scale).card ≤
      K + (extremalExceptionalSet N (η * c) L).card := by
  classical
  have hsubset : scaledExtremalExceptionalSet N η scale ⊆
      Finset.Icc 1 K ∪ extremalExceptionalSet N (η * c) L := by
    intro n hn
    have hn' := mem_scaledExtremalExceptionalSet.mp hn
    by_cases hnK : n ≤ K
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn'.1, hnK⟩)
    · apply Finset.mem_union_right
      apply mem_extremalExceptionalSet.mpr
      refine ⟨hn'.1, hn'.2.1, ?_⟩
      have hscale := hcompare n (Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.1⟩) (by omega)
      have hthreshold : (η * c) * L ≤ η * scale n := by
        calc
          (η * c) * L = η * (c * L) := by ring
          _ ≤ η * scale n := mul_le_mul_of_nonneg_left hscale hη
      exact hthreshold.trans_lt hn'.2.2
  calc
    (scaledExtremalExceptionalSet N η scale).card ≤
        (Finset.Icc 1 K ∪ extremalExceptionalSet N (η * c) L).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.Icc 1 K).card +
        (extremalExceptionalSet N (η * c) L).card :=
      Finset.card_union_le _ _
    _ = K + (extremalExceptionalSet N (η * c) L).card := by simp

/-- The paper's variable normalization `log log n`. -/
noncomputable def logLogScale (n : ℕ) : ℝ :=
  Real.log (Real.log n)

/-- Above the natural square-root cutoff, the paper's factor `1/2`
comparison follows from the explicit numerical assumption `4 ≤ log N`. -/
theorem half_logLogScale_le_of_sqrt_lt {N n : ℕ}
    (hN : (4 : ℝ) ≤ Real.log N) (hsqrt : N.sqrt < n) :
    (1 / 2 : ℝ) * logLogScale N ≤ logLogScale n := by
  have hNposNat : 0 < N := by
    by_contra h
    have hzero : N = 0 := Nat.eq_zero_of_not_pos h
    subst N
    norm_num at hN
  have hnsqNat : N ≤ n ^ 2 := (Nat.sqrt_lt'.mp hsqrt).le
  have hnposNat : 0 < n := by
    by_contra h
    have hzero : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp at hnsqNat
    omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  have hlogNsq : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := by
    exact Real.log_le_log hNpos (by exact_mod_cast hnsqNat)
  rw [Real.log_pow] at hlogNsq
  norm_num at hlogNsq
  have hAB : Real.log N / 2 ≤ Real.log n := by
    nlinarith
  have hApos : 0 < Real.log N := by linarith
  have hBpos : 0 < Real.log n := by nlinarith
  have hlogdiv : Real.log (Real.log N / 2) ≤ Real.log (Real.log n) :=
    Real.log_le_log (div_pos hApos (by norm_num)) hAB
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hloglog : Real.log 4 ≤ Real.log (Real.log N) :=
    Real.log_le_log (by norm_num) hN
  have hhalf : (1 / 2 : ℝ) * Real.log (Real.log N) ≤
      Real.log (Real.log N) - Real.log 2 := by
    rw [hlog4] at hloglog
    nlinarith
  have hdivEq : Real.log (Real.log N / 2) =
      Real.log (Real.log N) - Real.log 2 := by
    rw [Real.log_div hApos.ne' (by norm_num)]
  unfold logLogScale
  rw [hdivEq] at hlogdiv
  linarith

/-- The exceptional set at the pointwise `η log log n` threshold. -/
noncomputable def logLogExceptionalSet (N : ℕ) (η : ℝ) : Finset ℕ :=
  scaledExtremalExceptionalSet N η logLogScale

/-- The exact small-integer threshold conversion used in the paper.  If
`log log n ≥ (1/2) log log N` above `K`, then only the first `K` integers and
the fixed-scale exceptional set with parameter `η/2` can remain. -/
theorem logLog_exceptional_card_le_fixed {N K : ℕ} {η : ℝ}
    (hη : 0 ≤ η)
    (hcompare : ∀ n ∈ Finset.Icc 1 N, K < n →
      (1 / 2 : ℝ) * logLogScale N ≤ logLogScale n) :
    (logLogExceptionalSet N η).card ≤
      K + (extremalExceptionalSet N (η / 2) (logLogScale N)).card := by
  simpa [logLogExceptionalSet, div_eq_mul_inv] using
    (scaled_exceptional_card_le_fixed (N := N) (K := K)
      (η := η) (c := (1 / 2 : ℝ)) (L := logLogScale N)
      (scale := logLogScale) hη hcompare)

/-- The paper's stated conversion after discarding `n ≤ √N`, now with the
explicit sufficient threshold `4 ≤ log N`. -/
theorem logLog_exceptional_card_le_sqrt {N : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hN : (4 : ℝ) ≤ Real.log N) :
    (logLogExceptionalSet N η).card ≤
      N.sqrt +
        (extremalExceptionalSet N (η / 2) (logLogScale N)).card := by
  apply logLog_exceptional_card_le_fixed hη
  intro n _hn hsqrt
  exact half_logLogScale_le_of_sqrt_lt hN hsqrt

/-- Quantitative log-log version of the finite reduction.  The comparison
above the discarded range and both analytic first-moment bounds remain
explicit hypotheses. -/
theorem finite_almostAll_logLog_reduction {N K : ℕ}
    {η mainTerm lowerError upperError : ℝ}
    (hη : 0 < η) (hlog : 0 < logLogScale N)
    (hcompare : ∀ n ∈ Finset.Icc 1 N, K < n →
      (1 / 2 : ℝ) * logLogScale N ≤ logLogScale n)
    (hLower : mainTerm - lowerError ≤
      ∑ n ∈ Finset.Icc 1 N, selfRoughSum n)
    (hUpper : (∑ n ∈ Finset.Icc 1 N, upperResidual n) ≤
      mainTerm + upperError) :
    ((logLogExceptionalSet N η).card : ℝ) ≤
      (K : ℝ) +
        ((N : ℝ) * boundedDualConstant + lowerError + upperError) /
          ((η / 2) * logLogScale N) := by
  have hcard := logLog_exceptional_card_le_fixed hη.le hcompare
  have hcardReal : ((logLogExceptionalSet N η).card : ℝ) ≤
      (K : ℝ) +
        ((extremalExceptionalSet N (η / 2) (logLogScale N)).card : ℝ) := by
    exact_mod_cast hcard
  have hfixed := card_extremalExceptionalSet_le_of_mean_errors
    (N := N) (η := η / 2) (L := logLogScale N)
    (by positivity) hlog hLower hUpper
  exact hcardReal.trans (add_le_add le_rfl hfixed)

/-- Square-root-cutoff specialization of the quantitative log-log reduction.
The sole size assumption `4 ≤ log N` both supplies the factor-`1/2`
comparison and makes `log log N` positive. -/
theorem finite_almostAll_logLog_reduction_sqrt {N : ℕ}
    {η mainTerm lowerError upperError : ℝ}
    (hη : 0 < η) (hN : (4 : ℝ) ≤ Real.log N)
    (hLower : mainTerm - lowerError ≤
      ∑ n ∈ Finset.Icc 1 N, selfRoughSum n)
    (hUpper : (∑ n ∈ Finset.Icc 1 N, upperResidual n) ≤
      mainTerm + upperError) :
    ((logLogExceptionalSet N η).card : ℝ) ≤
      (N.sqrt : ℝ) +
        ((N : ℝ) * boundedDualConstant + lowerError + upperError) /
          ((η / 2) * logLogScale N) := by
  have hlog : 0 < logLogScale N := by
    unfold logLogScale
    exact Real.log_pos (by linarith)
  exact finite_almostAll_logLog_reduction
    (N := N) (K := N.sqrt) hη hlog
    (fun n _hn hsqrt ↦ half_logLogScale_le_of_sqrt_lt hN hsqrt)
    hLower hUpper

end

end ErdosAverageCertificates
