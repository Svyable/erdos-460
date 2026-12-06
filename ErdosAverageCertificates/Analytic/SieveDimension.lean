module
public import ErdosAverageCertificates.Analytic.MertensBridge
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

@[expose] public section


/-!
# A uniform dimension-two Euler-product bound

This file supplies the explicit Euler-product growth condition used by the
two-class beta sieve.  The prime interval is literally half-open `[w,z)` and
the local multiplicities may vary arbitrarily between zero and two, subject
only to the necessary admissibility condition `ν(p) < p`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- Primes in the half-open natural interval `[w,z)`. -/
def dimensionPrimeRange (w z : ℕ) : Finset ℕ :=
  (primesUpTo (z - 1)).filter fun p ↦ w ≤ p

@[simp]
theorem mem_dimensionPrimeRange {w z p : ℕ} :
    p ∈ dimensionPrimeRange w z ↔ p.Prime ∧ w ≤ p ∧ p < z := by
  simp only [dimensionPrimeRange, Finset.mem_filter, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp, hpz⟩, hwp⟩
    exact ⟨hp, hwp, by have := hp.pos; omega⟩
  · rintro ⟨hp, hwp, hpz⟩
    exact ⟨⟨hp, by omega⟩, hwp⟩

/-- A fixed global error constant for the weak prime-harmonic Mertens theorem. -/
noncomputable def primeReciprocalErrorConstant : ℝ :=
  Classical.choose primeReciprocalSum_loglog_bounded

theorem primeReciprocalErrorConstant_spec {N : ℕ} (hN : 2 ≤ N) :
    |primeReciprocalSum N - Real.log (Real.log (N : ℝ))| ≤
      primeReciprocalErrorConstant :=
  Classical.choose_spec primeReciprocalSum_loglog_bounded N hN

theorem primeReciprocalErrorConstant_nonneg :
    0 ≤ primeReciprocalErrorConstant := by
  exact (abs_nonneg
    (primeReciprocalSum 2 - Real.log (Real.log (2 : ℝ)))).trans
      (primeReciprocalErrorConstant_spec (N := 2) (by norm_num))

/-- The explicit absolute multiplier in the dimension-two product bound. -/
noncomputable def dimensionTwoEulerConstant : ℝ :=
  Real.exp (4 * primeReciprocalErrorConstant + 25)

theorem dimensionTwoEulerConstant_pos : 0 < dimensionTwoEulerConstant := by
  exact Real.exp_pos _

private theorem primesUpTo_mono {w z : ℕ} (hwz : w ≤ z) :
    primesUpTo w ⊆ primesUpTo z := by
  intro p hp
  have hp' := mem_primesUpTo.mp hp
  exact mem_primesUpTo.mpr ⟨hp'.1, hp'.2.trans hwz⟩

private theorem dimensionPrimeRange_subset_augmented {w z : ℕ} :
    dimensionPrimeRange w z ⊆
      (primesUpTo z \ primesUpTo w) ∪ {w} := by
  intro p hp
  have hp' := mem_dimensionPrimeRange.mp hp
  by_cases hpw : p = w
  · exact Finset.mem_union_right _ (by simp [hpw])
  · apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr
      ⟨mem_primesUpTo.mpr ⟨hp'.1, hp'.2.2.le⟩, by
        intro hpSmall
        have hpLe := (mem_primesUpTo.mp hpSmall).2
        omega⟩

/-- The reciprocal-prime mass of `[w,z)` has the expected logarithmic
difference, with one explicit endpoint allowance. -/
theorem sum_dimensionPrimeRange_inv_le {w z : ℕ}
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) +
        2 * primeReciprocalErrorConstant + 1 / 2 := by
  have hz : 2 ≤ z := hw.trans hwz
  have hsubset := dimensionPrimeRange_subset_augmented (w := w) (z := z)
  have hnonneg : ∀ p ∈ (primesUpTo z \ primesUpTo w) ∪ {w},
      0 ≤ 1 / (p : ℝ) := by
    intro p _
    positivity
  have hsumSubset :
      (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ)) ≤
        ∑ p ∈ (primesUpTo z \ primesUpTo w) ∪ {w}, 1 / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun p hp _ ↦ hnonneg p hp)
  have hdisj : Disjoint (primesUpTo z \ primesUpTo w) ({w} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro p hpDiff hpw
    have hpEq : p = w := by simpa using hpw
    subst p
    exact (Finset.mem_sdiff.mp hpDiff).2
      (mem_primesUpTo.mpr ⟨(Finset.mem_sdiff.mp hpDiff).1 |> mem_primesUpTo.mp |>.1,
        le_rfl⟩)
  have hsumDiff :
      (∑ p ∈ primesUpTo z \ primesUpTo w, 1 / (p : ℝ)) =
        primeReciprocalSum z - primeReciprocalSum w := by
    have hprod := Finset.sum_sdiff (f := fun p : ℕ ↦ 1 / (p : ℝ))
      (primesUpTo_mono hwz)
    unfold primeReciprocalSum
    linarith
  have hzErr := primeReciprocalErrorConstant_spec hz
  have hwErr := primeReciprocalErrorConstant_spec hw
  have hmain : primeReciprocalSum z - primeReciprocalSum w ≤
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) +
        2 * primeReciprocalErrorConstant := by
    rw [abs_le] at hzErr hwErr
    linarith
  have hhalf : 1 / (w : ℝ) ≤ (1 / 2 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw)
  calc
    (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ)) ≤
        ∑ p ∈ (primesUpTo z \ primesUpTo w) ∪ {w}, 1 / (p : ℝ) := hsumSubset
    _ = (primeReciprocalSum z - primeReciprocalSum w) + 1 / (w : ℝ) := by
      rw [Finset.sum_union hdisj, hsumDiff]
      simp
    _ ≤ (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) +
        2 * primeReciprocalErrorConstant) + 1 / 2 :=
      add_le_add hmain hhalf
    _ = Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) +
        2 * primeReciprocalErrorConstant + 1 / 2 := by ring

/-- Explicit dimension-two reciprocal mass on the half-open prime interval
`[w,z)`.  This is the additive form used to bound each shell in the stopped
Rosser-chain expansion. -/
theorem sum_nu_div_prime_le_loglog (ν : ℕ → ℕ) {w z : ℕ}
    (hw : 2 ≤ w) (hwz : w ≤ z)
    (hνtwo : ∀ p ∈ dimensionPrimeRange w z, ν p ≤ 2) :
    (∑ p ∈ dimensionPrimeRange w z, (ν p : ℝ) / (p : ℝ)) ≤
      2 * (Real.log (Real.log (z : ℝ)) -
        Real.log (Real.log (w : ℝ)) +
          2 * primeReciprocalErrorConstant + 1 / 2) := by
  have hpoint : ∀ p ∈ dimensionPrimeRange w z,
      (ν p : ℝ) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by
      exact_mod_cast (mem_dimensionPrimeRange.mp hp).1.pos
    have hνtwoR : (ν p : ℝ) ≤ 2 := by
      exact_mod_cast hνtwo p hp
    calc
      (ν p : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) :=
        div_le_div_of_nonneg_right hνtwoR hp0.le
      _ = 2 * (1 / (p : ℝ)) := by ring
  calc
    (∑ p ∈ dimensionPrimeRange w z, (ν p : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ dimensionPrimeRange w z, 2 * (1 / (p : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = 2 * ∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (Real.log (Real.log (z : ℝ)) -
        Real.log (Real.log (w : ℝ)) +
          2 * primeReciprocalErrorConstant + 1 / 2) :=
      mul_le_mul_of_nonneg_left (sum_dimensionPrimeRange_inv_le hw hwz)
        (by norm_num)

/-- The square correction in the local Euler factors is uniformly summable. -/
theorem sum_dimensionPrimeRange_inv_sq_le {w z : ℕ} :
    (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ) ^ 2) ≤ 2 := by
  have hsubset : dimensionPrimeRange w z ⊆ Finset.Ioo 0 z := by
    intro p hp
    have hp' := mem_dimensionPrimeRange.mp hp
    exact Finset.mem_Ioo.mpr ⟨hp'.1.pos, hp'.2.2⟩
  calc
    (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ) ^ 2) ≤
        ∑ p ∈ Finset.Ioo 0 z, 1 / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p _ _
      positivity
    _ = ∑ p ∈ Finset.Ioo 0 z, ((p ^ 2 : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [one_div]
    _ ≤ 2 / ((0 : ℕ) + 1) := by
      simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_add] using
        (sum_Ioo_inv_sq_le (α := ℝ) 0 z)
    _ = 2 := by norm_num

private theorem inv_one_sub_local_le_exp {p k : ℕ}
    (hp : p.Prime) (hklt : k < p) (hk : k ≤ 2) :
    (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
  have hx1 : (k : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp0]
    exact_mod_cast hklt
  have hden : 0 < 1 - (k : ℝ) / (p : ℝ) := sub_pos.mpr hx1
  have hpkNat : p ≠ k := Nat.ne_of_gt hklt
  have hpk : (p : ℝ) - (k : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hpkNat)
  have hinv :
      (1 - (k : ℝ) / (p : ℝ))⁻¹ =
        ((k : ℝ) / (p : ℝ)) / (1 - (k : ℝ) / (p : ℝ)) + 1 := by
    field_simp [hp0.ne', hpk]
    ring
  have hbasic :
      (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
        Real.exp (((k : ℝ) / (p : ℝ)) /
          (1 - (k : ℝ) / (p : ℝ))) := by
    rw [hinv]
    exact Real.add_one_le_exp _
  have hratio :
      ((k : ℝ) / (p : ℝ)) / (1 - (k : ℝ) / (p : ℝ)) ≤
        2 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
    interval_cases k
    · norm_num
      positivity
    · norm_num only [Nat.cast_one] at *
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp1sub : 0 < (p : ℝ) - 1 := by linarith
      have hlhs : ((1 : ℝ) / p) / (1 - (1 : ℝ) / p) =
          1 / ((p : ℝ) - 1) := by
        field_simp [hp0.ne', hp1sub.ne']
      have hrhs : 2 / (p : ℝ) + 12 / (p : ℝ) ^ 2 =
          (2 * (p : ℝ) + 12) / (p : ℝ) ^ 2 := by
        field_simp [hp0.ne']
      rw [hlhs, hrhs]
      rw [div_le_div_iff₀ hp1sub (sq_pos_of_pos hp0)]
      nlinarith
    · norm_num only [Nat.cast_ofNat] at *
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have hp2sub : 0 < (p : ℝ) - 2 := by linarith
      have hlhs : ((2 : ℝ) / p) / (1 - (2 : ℝ) / p) =
          2 / ((p : ℝ) - 2) := by
        field_simp [hp0.ne', hp2sub.ne']
      have hrhs : 2 / (p : ℝ) + 12 / (p : ℝ) ^ 2 =
          (2 * (p : ℝ) + 12) / (p : ℝ) ^ 2 := by
        field_simp [hp0.ne']
      rw [hlhs, hrhs]
      rw [div_le_div_iff₀ hp2sub (sq_pos_of_pos hp0)]
      nlinarith
  exact hbasic.trans (Real.exp_le_exp.mpr hratio)

/-- Uniform dimension-two Euler-product condition for arbitrary admissible
local multiplicities `ν(p) ≤ 2` on the exact half-open prime interval
`[w,z)`.  Every factor is positive, and the constant is independent of
`w`, `z`, and `ν`. -/
theorem dimensionTwoEulerProduct_le (ν : ℕ → ℕ) {w z : ℕ}
    (hw : 2 ≤ w) (hwz : w ≤ z)
    (hνlt : ∀ p ∈ dimensionPrimeRange w z, ν p < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange w z, ν p ≤ 2) :
    (∏ p ∈ dimensionPrimeRange w z,
        (1 - (ν p : ℝ) / (p : ℝ))⁻¹) ≤
      dimensionTwoEulerConstant *
        (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ 2 := by
  let S := dimensionPrimeRange w z
  have hlocal : ∀ p ∈ S,
      (1 - (ν p : ℝ) / (p : ℝ))⁻¹ ≤
        Real.exp (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := by
    intro p hpS
    exact inv_one_sub_local_le_exp (mem_dimensionPrimeRange.mp hpS).1
      (hνlt p hpS) (hνtwo p hpS)
  have hfactor0 : ∀ p ∈ S, 0 ≤ (1 - (ν p : ℝ) / (p : ℝ))⁻¹ := by
    intro p hpS
    have hp0 : (0 : ℝ) < p := by
      exact_mod_cast (mem_dimensionPrimeRange.mp hpS).1.pos
    have hlt : (ν p : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp0]
      exact_mod_cast hνlt p hpS
    exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hprod :
      (∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))⁻¹) ≤
        Real.exp (∑ p ∈ S, (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := by
    calc
      (∏ p ∈ S, (1 - (ν p : ℝ) / (p : ℝ))⁻¹) ≤
          ∏ p ∈ S, Real.exp (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := by
        exact Finset.prod_le_prod₀ hfactor0 hlocal
      _ = Real.exp (∑ p ∈ S,
          (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := by
        rw [Real.exp_sum]
  have hsumInv := sum_dimensionPrimeRange_inv_le hw hwz
  have hsumSq := sum_dimensionPrimeRange_inv_sq_le (w := w) (z := z)
  have hsum :
      (∑ p ∈ S, (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) ≤
        2 * (Real.log (Real.log (z : ℝ)) -
            Real.log (Real.log (w : ℝ))) +
          4 * primeReciprocalErrorConstant + 25 := by
    dsimp [S] at hsumInv hsumSq ⊢
    calc
      (∑ p ∈ dimensionPrimeRange w z,
          (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) =
          2 * (∑ p ∈ dimensionPrimeRange w z, 1 / (p : ℝ)) +
            12 * (∑ p ∈ dimensionPrimeRange w z,
              1 / (p : ℝ) ^ 2) := by
        simp only [div_eq_mul_inv, one_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (Real.log (Real.log (z : ℝ)) -
            Real.log (Real.log (w : ℝ))) +
          4 * primeReciprocalErrorConstant + 25 := by
        linarith
  have hzlog : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hwlog : 0 < Real.log (w : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  calc
    (∏ p ∈ dimensionPrimeRange w z,
        (1 - (ν p : ℝ) / (p : ℝ))⁻¹) ≤
        Real.exp (∑ p ∈ S,
          (2 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := hprod
    _ ≤ Real.exp
        (2 * (Real.log (Real.log (z : ℝ)) -
            Real.log (Real.log (w : ℝ))) +
          4 * primeReciprocalErrorConstant + 25) :=
      Real.exp_le_exp.mpr hsum
    _ = dimensionTwoEulerConstant *
        (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ 2 := by
      change Real.exp
          (2 * (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ))) +
            4 * primeReciprocalErrorConstant + 25) =
        Real.exp (4 * primeReciprocalErrorConstant + 25) *
          (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ 2
      calc
        Real.exp
            (2 * (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ))) +
              4 * primeReciprocalErrorConstant + 25) =
            Real.exp (4 * primeReciprocalErrorConstant + 25) *
              Real.exp (Real.log (Real.log (z : ℝ)) -
                Real.log (Real.log (w : ℝ))) ^ 2 := by
          rw [show
            2 * (Real.log (Real.log (z : ℝ)) -
                Real.log (Real.log (w : ℝ))) +
                4 * primeReciprocalErrorConstant + 25 =
              (4 * primeReciprocalErrorConstant + 25) +
                (Real.log (Real.log (z : ℝ)) -
                  Real.log (Real.log (w : ℝ))) +
                (Real.log (Real.log (z : ℝ)) -
                  Real.log (Real.log (w : ℝ))) by ring,
            Real.exp_add]
          rw [Real.exp_add]
          ring
        _ = Real.exp (4 * primeReciprocalErrorConstant + 25) *
            (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ 2 := by
          rw [Real.exp_sub, Real.exp_log hzlog, Real.exp_log hwlog]

end

end ErdosAverageCertificates
