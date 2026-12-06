module
public import ErdosAverageCertificates.Foundations.Definitions
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic

@[expose] public section


/-!
# Finite partial summation for shifted reciprocal weights

This file formalizes `lem:partial-summation` from the paper.  All counts use
the paper's endpoints: `windowCount n A m` counts `A ∩ [n-m,n)`, and the
prime comparator contains exactly the primes `p < n`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- The exact finite window count `B_{A,n}(m) = |A ∩ [n-m,n)|`. -/
noncomputable def windowCount (n : ℕ) (A : Finset ℕ) (m : ℕ) : ℕ := by
  classical
  exact (A ∩ Finset.Ico (n - m) n).card

/-- The primes at most `m`, used for the paper's `π(m)`. -/
noncomputable def primesUpTo (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 m).filter Nat.Prime

/-- The exact finite prime-counting comparator `π(m)`. -/
noncomputable def primeCount (m : ℕ) : ℕ :=
  (primesUpTo m).card

/-- The rational prime harmonic comparator containing exactly the primes below `n`. -/
noncomputable def primeHarmonicQ (n : ℕ) : ℚ :=
  ∑ p ∈ primesUpTo (n - 1), 1 / (p : ℚ)

@[simp]
theorem mem_primesUpTo {p m : ℕ} : p ∈ primesUpTo m ↔ p.Prime ∧ p ≤ m := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpm⟩, hp⟩
    exact ⟨hp, hpm⟩
  · rintro ⟨hp, hpm⟩
    exact ⟨⟨hp.one_le, hpm⟩, hp⟩

/-- Distances `n-a` associated to the selected elements. -/
noncomputable def shiftedDistances (n : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.image (n - ·)

/-- The cumulative count of members of `D` at most `m`. -/
noncomputable def cumulativeCount (D : Finset ℕ) (m : ℕ) : ℕ := by
  classical
  exact (D.filter (· ≤ m)).card

/-- Finite summation by parts for reciprocal weights.  The lower endpoint is
`1`, so the hypothesis `g 0 = 0` removes the artificial zeroth term in the
library's range-based partial sums. -/
theorem reciprocal_sum_by_parts (N : ℕ) (hN : 0 < N) (g : ℕ → ℚ) (hg0 : g 0 = 0) :
    ∑ d ∈ Finset.Ioc 0 N, (1 / (d : ℚ)) * g d =
      (1 / (N : ℚ)) * ∑ d ∈ Finset.Ioc 0 N, g d +
        ∑ m ∈ Finset.Ico 1 N,
          (1 / ((m : ℚ) * (m + 1 : ℕ))) * ∑ d ∈ Finset.Ioc 0 m, g d := by
  have h := Finset.sum_Ioc_by_parts (fun d : ℕ ↦ (1 / (d : ℚ))) g hN
  have hpartial (k : ℕ) :
      (∑ d ∈ Finset.range (k + 1), g d) = ∑ d ∈ Finset.Ioc 0 k, g d := by
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Ioc 0 k) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hrange, Finset.sum_insert (by simp), hg0, zero_add]
  simp only [smul_eq_mul] at h
  simp_rw [hpartial] at h
  simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero, zero_add] at h
  have hindex : Finset.Ioc 0 (N - 1) = Finset.Ico 1 N := by
    ext m
    simp
    omega
  rw [hindex] at h
  have hcoeff (m : ℕ) (hm : m ∈ Finset.Ico 1 N) :
      1 / ((m + 1 : ℕ) : ℚ) - 1 / (m : ℚ) =
        -(1 / ((m : ℚ) * (m + 1 : ℕ))) := by
    have hm0 : (m : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
    have hms0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    norm_num
  have hsum :
      (∑ m ∈ Finset.Ico 1 N,
          (1 / ((m + 1 : ℕ) : ℚ) - 1 / (m : ℚ)) *
            ∑ d ∈ Finset.Ioc 0 m, g d) =
        -(∑ m ∈ Finset.Ico 1 N,
          (1 / ((m : ℚ) * (m + 1 : ℕ))) *
            ∑ d ∈ Finset.Ioc 0 m, g d) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hcoeff m hm]
    ring
  rw [hsum] at h
  simpa only [one_div, sub_neg_eq_add] using h

/-- Partial summation for a finite set of positive distances bounded by `N`. -/
theorem sum_reciprocals_eq_cumulative (D : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hD : D ⊆ Finset.Icc 1 N) :
    ∑ d ∈ D, 1 / (d : ℚ) =
      (D.card : ℚ) / N +
        ∑ m ∈ Finset.Ico 1 N,
          ((D.filter (· ≤ m)).card : ℚ) / ((m : ℚ) * (m + 1 : ℕ)) := by
  classical
  let g : ℕ → ℚ := fun d ↦ if d ∈ D then 1 else 0
  have hzero : 0 ∉ D := by
    intro h0
    have h := Finset.mem_Icc.mp (hD h0)
    omega
  have hg0 : g 0 = 0 := by
    simp [g, hzero]
  have hparts := reciprocal_sum_by_parts N hN g hg0
  have hDN : D ⊆ Finset.Ioc 0 N := by
    intro d hd
    have h := Finset.mem_Icc.mp (hD hd)
    exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
  have hweighted :
      (∑ d ∈ Finset.Ioc 0 N, (1 / (d : ℚ)) * g d) =
        ∑ d ∈ D, 1 / (d : ℚ) := by
    calc
      (∑ d ∈ Finset.Ioc 0 N, (1 / (d : ℚ)) * g d) =
          ∑ d ∈ D, (1 / (d : ℚ)) * g d := by
        symm
        apply Finset.sum_subset hDN
        intro d hdI hdD
        simp [g, hdD]
      _ = ∑ d ∈ D, 1 / (d : ℚ) := by simp [g]
  have hcum (m : ℕ) :
      (∑ d ∈ Finset.Ioc 0 m, g d) = ((D.filter (· ≤ m)).card : ℚ) := by
    have hfilter :
        (Finset.Ioc 0 m).filter (· ∈ D) = D.filter (· ≤ m) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hdm⟩, hdD⟩
        exact ⟨hdD, hdm⟩
      · rintro ⟨hdD, hdm⟩
        have hd1 := (Finset.mem_Icc.mp (hD hdD)).1
        exact ⟨⟨by omega, hdm⟩, hdD⟩
    simp only [g, Finset.sum_boole, hfilter]
  rw [hweighted, hcum N] at hparts
  simp_rw [hcum] at hparts
  have hfilterN : D.filter (· ≤ N) = D := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    exact (Finset.mem_Icc.mp (hD hd)).2
  simpa only [hfilterN, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hparts

theorem shiftedDistance_injOn {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) : Set.InjOn (n - ·) A := by
  intro a ha b hb hab
  have ha_lt := (Finset.mem_Ico.mp (hA ha)).2
  have hb_lt := (Finset.mem_Ico.mp (hA hb)).2
  change n - a = n - b at hab
  omega

theorem shiftedDistances_subset {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    shiftedDistances n A ⊆ Finset.Icc 1 (n - 1) := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  have haI := Finset.mem_Ico.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Cumulative distance counts are exactly the paper's window counts. -/
theorem shiftedDistances_filter_card_eq_windowCount {n m : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    ((shiftedDistances n A).filter (· ≤ m)).card = windowCount n A m := by
  classical
  have heq :
      (shiftedDistances n A).filter (· ≤ m) =
        (A ∩ Finset.Ico (n - m) n).image (n - ·) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, shiftedDistances, Finset.mem_inter,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hle⟩
      have ha_lt := (Finset.mem_Ico.mp (hA ha)).2
      refine ⟨a, ⟨ha, ?_, ha_lt⟩, rfl⟩
      omega
    · rintro ⟨a, ⟨ha, hlow, ha_lt⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by omega⟩
  rw [heq, Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb hab
    have ha_lt := (Finset.mem_Ico.mp (Finset.mem_inter.mp ha).2).2
    have hb_lt := (Finset.mem_Ico.mp (Finset.mem_inter.mp hb).2).2
    change n - a = n - b at hab
    omega

theorem shiftedWeightQ_eq_distance_reciprocals {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    shiftedWeightQ n A = ∑ d ∈ shiftedDistances n A, 1 / (d : ℚ) := by
  classical
  simp only [shiftedWeightQ, shiftedDistances]
  rw [Finset.sum_image (shiftedDistance_injOn hA)]

/-- The selected-set half of `lem:partial-summation`, with `N = n - 1`. -/
theorem shiftedWeightQ_eq_windowCount {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    shiftedWeightQ n A =
      (windowCount n A (n - 1) : ℚ) / (n - 1 : ℕ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          (windowCount n A m : ℚ) / ((m : ℚ) * (m + 1 : ℕ)) := by
  rw [shiftedWeightQ_eq_distance_reciprocals hA]
  have hN : 0 < n - 1 := by omega
  rw [sum_reciprocals_eq_cumulative (shiftedDistances n A) (n - 1) hN
    (shiftedDistances_subset hA)]
  have hcard : (shiftedDistances n A).card = windowCount n A (n - 1) := by
    rw [← shiftedDistances_filter_card_eq_windowCount hA]
    congr 1
    symm
    apply Finset.filter_eq_self.mpr
    intro d hd
    exact (Finset.mem_Icc.mp (shiftedDistances_subset hA hd)).2
  rw [hcard]
  simp_rw [shiftedDistances_filter_card_eq_windowCount hA]

theorem primesUpTo_subset_Icc (N : ℕ) : primesUpTo N ⊆ Finset.Icc 1 N := by
  intro p hp
  have hp' := mem_primesUpTo.mp hp
  exact Finset.mem_Icc.mpr ⟨hp'.1.one_le, hp'.2⟩

theorem primesUpTo_filter_le {m N : ℕ} (hmN : m ≤ N) :
    (primesUpTo N).filter (· ≤ m) = primesUpTo m := by
  ext p
  simp only [Finset.mem_filter, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp, _⟩, hpm⟩
    exact ⟨hp, hpm⟩
  · rintro ⟨hp, hpm⟩
    exact ⟨⟨hp, hpm.trans hmN⟩, hpm⟩

/-- Partial summation for the prime harmonic comparator, with primes exactly below `n`. -/
theorem primeHarmonicQ_eq_primeCount {n : ℕ} (hn : 2 ≤ n) :
    primeHarmonicQ n =
      (primeCount (n - 1) : ℚ) / (n - 1 : ℕ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          (primeCount m : ℚ) / ((m : ℚ) * (m + 1 : ℕ)) := by
  have hN : 0 < n - 1 := by omega
  rw [primeHarmonicQ,
    sum_reciprocals_eq_cumulative (primesUpTo (n - 1)) (n - 1) hN
      (primesUpTo_subset_Icc (n - 1))]
  simp only [primeCount]
  apply congrArg (fun x : ℚ ↦ ((primesUpTo (n - 1)).card : ℚ) / (n - 1 : ℕ) + x)
  apply Finset.sum_congr rfl
  intro m hm
  rw [primesUpTo_filter_le (m := m) (N := n - 1)
    (Nat.le_of_lt (Finset.mem_Ico.mp hm).2)]

/-- `lem:partial-summation`: the exact defect between a shifted reciprocal
sum and its prime harmonic comparator. -/
theorem partial_summation_defect_Q {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    shiftedWeightQ n A - primeHarmonicQ n =
      ((windowCount n A (n - 1) : ℚ) - primeCount (n - 1)) / (n - 1 : ℕ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount n A m : ℚ) - primeCount m) / ((m : ℚ) * (m + 1 : ℕ)) := by
  rw [shiftedWeightQ_eq_windowCount hn hA, primeHarmonicQ_eq_primeCount hn]
  calc
    ((windowCount n A (n - 1) : ℚ) / (n - 1 : ℕ) +
          ∑ m ∈ Finset.Ico 1 (n - 1),
            (windowCount n A m : ℚ) / ((m : ℚ) * (m + 1 : ℕ))) -
        ((primeCount (n - 1) : ℚ) / (n - 1 : ℕ) +
          ∑ m ∈ Finset.Ico 1 (n - 1),
            (primeCount m : ℚ) / ((m : ℚ) * (m + 1 : ℕ))) =
        ((windowCount n A (n - 1) : ℚ) - primeCount (n - 1)) / (n - 1 : ℕ) +
          ((∑ m ∈ Finset.Ico 1 (n - 1),
              (windowCount n A m : ℚ) / ((m : ℚ) * (m + 1 : ℕ))) -
            ∑ m ∈ Finset.Ico 1 (n - 1),
              (primeCount m : ℚ) / ((m : ℚ) * (m + 1 : ℕ))) := by ring
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply congrArg (fun x : ℚ ↦
        ((windowCount n A (n - 1) : ℚ) - primeCount (n - 1)) / (n - 1 : ℕ) + x)
      apply Finset.sum_congr rfl
      intro m _
      ring

/-- The paper-facing form of `lem:partial-summation`.  Pairwise coprimality is
part of `Admissible`, although the identity itself only uses containment in
`[1,n)`. -/
theorem partial_summation_defect {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : Admissible n A) :
    shiftedWeightQ n A - primeHarmonicQ n =
      ((windowCount n A (n - 1) : ℚ) - primeCount (n - 1)) / (n - 1 : ℕ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount n A m : ℚ) - primeCount m) / ((m : ℚ) * (m + 1 : ℕ)) :=
  partial_summation_defect_Q hn hA.1

theorem windowCount_top_eq_card {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) : windowCount n A (n - 1) = A.card := by
  have hsub : n - (n - 1) = 1 := by omega
  simp only [windowCount, hsub]
  rw [Finset.inter_eq_left.mpr hA]

theorem windowCount_top_le {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) : windowCount n A (n - 1) ≤ n - 1 := by
  rw [windowCount_top_eq_card hn hA]
  have hcard := Finset.card_le_card hA
  simpa using hcard

theorem primeCount_le (N : ℕ) : primeCount N ≤ N := by
  have hcard := Finset.card_le_card (primesUpTo_subset_Icc N)
  simpa [primeCount] using hcard

/-- The boundary term in `lem:partial-summation` is uniformly bounded.  The
constant `2` is sufficient for the paper's `O(1)` assertion. -/
theorem abs_partial_summation_boundary_le_two {n : ℕ} (hn : 2 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    |((windowCount n A (n - 1) : ℚ) - primeCount (n - 1)) / (n - 1 : ℕ)| ≤ 2 := by
  have hN : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hx0 : (0 : ℚ) ≤ windowCount n A (n - 1) := by positivity
  have hy0 : (0 : ℚ) ≤ primeCount (n - 1) := by positivity
  have hxN : (windowCount n A (n - 1) : ℚ) ≤ (n - 1 : ℕ) := by
    exact_mod_cast windowCount_top_le hn hA
  have hyN : (primeCount (n - 1) : ℚ) ≤ (n - 1 : ℕ) := by
    exact_mod_cast primeCount_le (n - 1)
  rw [abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  have habs :
      |(windowCount n A (n - 1) : ℚ) - primeCount (n - 1)| ≤
        |(windowCount n A (n - 1) : ℚ)| + |(primeCount (n - 1) : ℚ)| :=
    abs_sub _ _
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at habs
  linarith

end ErdosAverageCertificates
