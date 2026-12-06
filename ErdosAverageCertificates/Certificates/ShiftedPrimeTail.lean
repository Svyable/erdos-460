module
public import ErdosAverageCertificates.Foundations.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section


/-!
# The shifted-prime form of the prime tail

This file formalizes Proposition `prop:shifted-prime-tail`.  The cutoff is a
natural number `Z`; the exact condition ensuring that every integer `d > Z`
also satisfies `d > sqrt (2N)` is `2 * N < (Z + 1)^2`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The rational-valued indicator `I_d(n)` from the paper. -/
noncomputable def roughIndicatorQ (n d : ℕ) : ℚ := by
  classical
  exact if IsRough (n - d) d then 1 else 0

/-- The high-level rough tail with strict natural cutoff `Z < d < n`. -/
noncomputable def roughTailQ (n Z : ℕ) : ℚ :=
  ∑ d ∈ Finset.Ioo Z n, roughIndicatorQ n d / (d : ℚ)

/-- Distances whose shifted value is a prime larger than the distance. -/
def primeDistanceIndices (n Z : ℕ) : Finset ℕ :=
  (Finset.Ioo Z n).filter fun d ↦ (n - d).Prime ∧ d < n - d

/-- The primes in the shifted interval from the paper. -/
def shiftedPrimeIndices (n Z : ℕ) : Finset ℕ :=
  (Finset.Ioo (n / 2) (n - Z)).filter Nat.Prime

/-- The shifted-prime sum on the right side of the tail identity. -/
def shiftedPrimeTailQ (n Z : ℕ) : ℚ :=
  ∑ p ∈ shiftedPrimeIndices n Z, 1 / ((n - p : ℕ) : ℚ)

/-- Above the square-root cutoff, a rough shifted value is either `1`, or a
prime larger than its complementary distance. -/
theorem isRough_sub_iff_one_or_prime {N n Z d : ℕ}
    (hn2N : n ≤ 2 * N) (hcut : 2 * N < (Z + 1) ^ 2)
    (hZd : Z < d) (hdn : d < n) :
    IsRough (n - d) d ↔
      n - d = 1 ∨ ((n - d).Prime ∧ d < n - d) := by
  have hmpos : 0 < n - d := Nat.sub_pos_of_lt hdn
  constructor
  · intro hrough
    by_cases hm_one : n - d = 1
    · exact Or.inl hm_one
    · right
      have hmin : d < (n - d).minFac := minFac_lt_of_isRough hm_one hrough
      have hprime : (n - d).Prime := by
        by_contra hnotprime
        have hmin_sq_le : (n - d).minFac ^ 2 ≤ n - d :=
          Nat.minFac_sq_le_self hmpos hnotprime
        have hd_sq_lt_min_sq : d ^ 2 < (n - d).minFac ^ 2 :=
          Nat.pow_lt_pow_left hmin (by norm_num)
        have hm_lt_d_sq : n - d < d ^ 2 := by
          calc
            n - d < n := by omega
            _ ≤ 2 * N := hn2N
            _ < (Z + 1) ^ 2 := hcut
            _ ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact lt_asymm (hd_sq_lt_min_sq.trans_le hmin_sq_le) hm_lt_d_sq
      refine ⟨hprime, ?_⟩
      simpa [hprime.minFac_eq] using hmin
  · rintro (hm_one | ⟨hprime, hdlt⟩)
    · rw [hm_one]
      exact one_isRough d
    · apply isRough_of_minFac_lt
      simpa [hprime.minFac_eq] using hdlt

/-- Pointwise separation of a high-tail term into the `m = 1` case and the
prime case. -/
theorem roughIndicator_div_eq_one_add_prime {N n Z d : ℕ}
    (hn2N : n ≤ 2 * N) (hcut : 2 * N < (Z + 1) ^ 2)
    (hZd : Z < d) (hdn : d < n) :
    roughIndicatorQ n d / (d : ℚ) =
      (if n - d = 1 then 1 / (d : ℚ) else 0) +
        (if (n - d).Prime ∧ d < n - d then 1 / (d : ℚ) else 0) := by
  rw [roughIndicatorQ, isRough_sub_iff_one_or_prime hn2N hcut hZd hdn]
  by_cases hm_one : n - d = 1
  · simp [hm_one]
  · by_cases hprime : (n - d).Prime ∧ d < n - d
    · simp [hm_one, hprime]
    · simp [hm_one, hprime]

/-- The full rough tail splits into the possible shifted value `1` and prime
shifted values. -/
theorem roughTailQ_eq_oneDistance_add_primeDistance {N n Z : ℕ}
    (hn2N : n ≤ 2 * N) (hcut : 2 * N < (Z + 1) ^ 2) :
    roughTailQ n Z =
      (∑ d ∈ Finset.Ioo Z n,
        if n - d = 1 then 1 / (d : ℚ) else 0) +
      ∑ d ∈ Finset.Ioo Z n,
        if (n - d).Prime ∧ d < n - d then 1 / (d : ℚ) else 0 := by
  rw [roughTailQ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  exact roughIndicator_div_eq_one_add_prime hn2N hcut
    (Finset.mem_Ioo.mp hd).1 (Finset.mem_Ioo.mp hd).2

/-- The shifted value `1` occurs only at the distance `d = n - 1`. -/
theorem oneDistanceSumQ (n Z : ℕ) :
    (∑ d ∈ Finset.Ioo Z n,
      if n - d = 1 then 1 / (d : ℚ) else 0) =
      if Z < n - 1 then 1 / ((n - 1 : ℕ) : ℚ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.Ioo Z n).filter (fun d ↦ n - d = 1) =
        if Z < n - 1 then {n - 1} else ∅ := by
    ext d
    by_cases hZ : Z < n - 1 <;> simp [hZ] <;> omega
  rw [hfilter]
  by_cases hZ : Z < n - 1 <;> simp [hZ]

/-- Complementation `p = n - d` bijects prime distances with the shifted
prime interval `n / 2 < p < n - Z`. -/
theorem primeDistanceSumQ_eq_shiftedPrimeTailQ (n Z : ℕ) :
    (∑ d ∈ primeDistanceIndices n Z, 1 / (d : ℚ)) =
      shiftedPrimeTailQ n Z := by
  unfold shiftedPrimeTailQ
  refine Finset.sum_bij (fun d _ ↦ n - d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [primeDistanceIndices, shiftedPrimeIndices, Finset.mem_filter,
      Finset.mem_Ioo] at hd ⊢
    rcases hd with ⟨⟨hZd, hdn⟩, hprime, hdlt⟩
    exact ⟨⟨by omega, by omega⟩, hprime⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [primeDistanceIndices, Finset.mem_filter, Finset.mem_Ioo] at hd₁ hd₂
    omega
  · intro p hp
    simp only [shiftedPrimeIndices, Finset.mem_filter, Finset.mem_Ioo] at hp
    rcases hp with ⟨⟨hhalf, hupper⟩, hprime⟩
    have hpn : p < n := by omega
    refine ⟨n - p, ?_, Nat.sub_sub_self hpn.le⟩
    simp only [primeDistanceIndices, Finset.mem_filter, Finset.mem_Ioo]
    rw [Nat.sub_sub_self hpn.le]
    exact ⟨⟨by omega, by omega⟩, hprime, by omega⟩
  · intro d hd
    simp only [primeDistanceIndices, Finset.mem_filter, Finset.mem_Ioo] at hd
    rw [Nat.sub_sub_self hd.1.2.le]

/-- The prime-case sum written as an indicator over distances. -/
theorem primeIndicatorDistanceSumQ_eq_shiftedPrimeTailQ (n Z : ℕ) :
    (∑ d ∈ Finset.Ioo Z n,
      if (n - d).Prime ∧ d < n - d then 1 / (d : ℚ) else 0) =
      shiftedPrimeTailQ n Z := by
  rw [← Finset.sum_filter]
  exact primeDistanceSumQ_eq_shiftedPrimeTailQ n Z

/-- Natural-cutoff form of `prop:shifted-prime-tail`.

The hypothesis `2N < (Z+1)^2` is the exact integer condition needed to infer
`d > sqrt(2N)` from the strict cutoff `d > Z`.
-/
theorem shiftedPrimeTail_identity_nat {N n Z : ℕ}
    (_hNn : N < n) (hn2N : n ≤ 2 * N) (hcut : 2 * N < (Z + 1) ^ 2) :
    roughTailQ n Z =
      (if Z < n - 1 then 1 / ((n - 1 : ℕ) : ℚ) else 0) +
        shiftedPrimeTailQ n Z := by
  rw [roughTailQ_eq_oneDistance_add_primeDistance hn2N hcut,
    oneDistanceSumQ, primeIndicatorDistanceSumQ_eq_shiftedPrimeTailQ]

/-- The general form under the direct natural analogue `Z^2 ≥ 2N` of
`Z ≥ sqrt(2N)`. -/
theorem shiftedPrimeTail_identity_of_sq_le {N n Z : ℕ}
    (hNn : N < n) (hn2N : n ≤ 2 * N) (hZ : 2 * N ≤ Z ^ 2) :
    roughTailQ n Z =
      (if Z < n - 1 then 1 / ((n - 1 : ℕ) : ℚ) else 0) +
        shiftedPrimeTailQ n Z := by
  apply shiftedPrimeTail_identity_nat hNn hn2N
  exact hZ.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self Z) (by norm_num))

/-- The exact integer endpoint corresponding to the paper's cutoff
`sqrt(2N) < d`. -/
theorem shiftedPrimeTail_identity_sqrt {N n : ℕ}
    (hNn : N < n) (hn2N : n ≤ 2 * N) :
    roughTailQ n (Nat.sqrt (2 * N)) =
      (if Nat.sqrt (2 * N) < n - 1 then
        1 / ((n - 1 : ℕ) : ℚ) else 0) +
      shiftedPrimeTailQ n (Nat.sqrt (2 * N)) := by
  apply shiftedPrimeTail_identity_nat hNn hn2N
  simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (2 * N)

/-- The general identity with all finite sums exposed exactly as in the paper. -/
theorem shiftedPrimeTail_identity_explicit {N n Z : ℕ}
    (hNn : N < n) (hn2N : n ≤ 2 * N) (hZ : 2 * N ≤ Z ^ 2) :
    (∑ d ∈ Finset.Ioo Z n, roughIndicatorQ n d / (d : ℚ)) =
      (if Z < n - 1 then 1 / ((n - 1 : ℕ) : ℚ) else 0) +
      ∑ p ∈ Finset.Ioo (n / 2) (n - Z) with p.Prime,
        1 / ((n - p : ℕ) : ℚ) := by
  simpa [roughTailQ, shiftedPrimeTailQ, shiftedPrimeIndices] using
    shiftedPrimeTail_identity_of_sq_le hNn hn2N hZ

/-- The square-root-cutoff identity with all finite sums exposed. -/
theorem shiftedPrimeTail_identity_sqrt_explicit {N n : ℕ}
    (hNn : N < n) (hn2N : n ≤ 2 * N) :
    (∑ d ∈ Finset.Ioo (Nat.sqrt (2 * N)) n,
      roughIndicatorQ n d / (d : ℚ)) =
      (if Nat.sqrt (2 * N) < n - 1 then
        1 / ((n - 1 : ℕ) : ℚ) else 0) +
      ∑ p ∈ Finset.Ioo (n / 2) (n - Nat.sqrt (2 * N)) with p.Prime,
        1 / ((n - p : ℕ) : ℚ) := by
  simpa [roughTailQ, shiftedPrimeTailQ, shiftedPrimeIndices] using
    shiftedPrimeTail_identity_sqrt hNn hn2N

end ErdosAverageCertificates
