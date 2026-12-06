module
public import ErdosAverageCertificates.Main.BoundedDual

@[expose] public section


/-!
# Exact mean identity for the bounded-dual residual

This file proves the finite change of variables behind the paper's average
upper bound.  It contains no asymptotic estimate.  The cutoff is always the
literal real number `r / (2 * log r)` from `dualCutoff`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- File-local classical decidability for real-cutoff roughness indicators. -/
local instance upperMeanClassicalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The canonical rough-number count at a real cutoff.  It counts exactly
the integers `m` in `[1,x]` whose prime divisors are all strictly greater
than `y`, with `m = 1` included by the paper's `P⁻(1)=∞` convention. -/
noncomputable def realRoughCount (x : ℕ) (y : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun m ↦ IsRoughReal m y).card

theorem mem_realRoughCountSet {x m : ℕ} {y : ℝ} :
    m ∈ (Finset.Icc 1 x).filter (fun k ↦ IsRoughReal k y) ↔
      1 ≤ m ∧ m ≤ x ∧ IsRoughReal m y := by
  classical
  simp [and_assoc]

/-- Occurrences of a residual term with fixed distance `r` among
`1 ≤ n ≤ N`. -/
noncomputable def upperRoughOccurrences (N r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n ↦
    r < n ∧ IsRoughReal (n - r) (dualCutoff r)

@[simp]
theorem mem_upperRoughOccurrences {N r n : ℕ} :
    n ∈ upperRoughOccurrences N r ↔
      1 ≤ n ∧ n ≤ N ∧ r < n ∧
        IsRoughReal (n - r) (dualCutoff r) := by
  classical
  simp [upperRoughOccurrences, and_assoc]

/-- Extend the inner residual sum to the common cutoff `r < N`, adding an
explicit occurrence indicator. -/
theorem upperResidual_eq_common_distance_sum {N n : ℕ} (hn : n ≤ N) :
    upperResidual n =
      ∑ r ∈ Finset.Ico 16 N,
        if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
          1 / (r : ℝ)
        else 0 := by
  classical
  rw [upperResidual]
  have hfilter :
      (Finset.Ico 16 N).filter
          (fun r ↦ r < n ∧ IsRoughReal (n - r) (dualCutoff r)) =
        (Finset.Ico 16 n).filter
          (fun r ↦ IsRoughReal (n - r) (dualCutoff r)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hr16, _hrN⟩, hrn, hrough⟩
      exact ⟨⟨hr16, hrn⟩, hrough⟩
    · rintro ⟨⟨hr16, hrn⟩, hrough⟩
      exact ⟨⟨hr16, hrn.trans_le hn⟩, hrn, hrough⟩
  calc
    (∑ r ∈ Finset.Ico 16 n,
        if IsRoughReal (n - r) (dualCutoff r) then 1 / (r : ℝ) else 0) =
        ∑ r ∈ (Finset.Ico 16 n).filter
          (fun r ↦ IsRoughReal (n - r) (dualCutoff r)), 1 / (r : ℝ) := by
      rw [Finset.sum_filter]
    _ = ∑ r ∈ (Finset.Ico 16 N).filter
          (fun r ↦ r < n ∧ IsRoughReal (n - r) (dualCutoff r)),
          1 / (r : ℝ) := by rw [hfilter]
    _ = ∑ r ∈ Finset.Ico 16 N,
        if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
          1 / (r : ℝ)
        else 0 := by
      rw [Finset.sum_filter]

/-- Subtraction by `r` maps the occurrence set bijectively onto the rough
integers `m` with `1 ≤ m ≤ N-r`. -/
theorem image_upperRoughOccurrences_sub (N r : ℕ) :
    (upperRoughOccurrences N r).image (fun n ↦ n - r) =
      (Finset.Icc 1 (N - r)).filter
        (fun m ↦ IsRoughReal m (dualCutoff r)) := by
  classical
  ext m
  simp only [Finset.mem_image, mem_upperRoughOccurrences,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨hn1, hnN, hrn, hrough⟩, hnm⟩
    rw [← hnm]
    exact ⟨⟨by omega, by omega⟩, hrough⟩
  · rintro ⟨⟨hm1, hmN⟩, hrough⟩
    refine ⟨m + r, ?_, by omega⟩
    exact ⟨by omega, by omega, by omega, by simpa using hrough⟩

/-- Subtraction by `r` is injective on the occurrence set. -/
theorem sub_injOn_upperRoughOccurrences (N r : ℕ) :
    Set.InjOn (fun n ↦ n - r) (upperRoughOccurrences N r) := by
  intro n hn m hm heq
  have hrn := (mem_upperRoughOccurrences.mp hn).2.2.1
  have hrm := (mem_upperRoughOccurrences.mp hm).2.2.1
  change n - r = m - r at heq
  calc
    n = (n - r) + r := (Nat.sub_add_cancel hrn.le).symm
    _ = (m - r) + r := by rw [heq]
    _ = m := Nat.sub_add_cancel hrm.le

/-- The exact occurrence count after the change of variables `m=n-r`. -/
theorem card_upperRoughOccurrences (N r : ℕ) :
    (upperRoughOccurrences N r).card =
      realRoughCount (N - r) (dualCutoff r) := by
  classical
  calc
    (upperRoughOccurrences N r).card =
        ((upperRoughOccurrences N r).image (fun n ↦ n - r)).card :=
      (Finset.card_image_of_injOn
        (sub_injOn_upperRoughOccurrences N r)).symm
    _ = ((Finset.Icc 1 (N - r)).filter
        (fun m ↦ IsRoughReal m (dualCutoff r))).card := by
      rw [image_upperRoughOccurrences_sub]
    _ = realRoughCount (N - r) (dualCutoff r) := rfl

/-- Summing the fixed-distance occurrence indicator gives the exact
real-cutoff rough count. -/
theorem sum_upperRoughOccurrence_indicator (N r : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
          (1 : ℝ)
        else 0) =
      (realRoughCount (N - r) (dualCutoff r) : ℝ) := by
  classical
  rw [← card_upperRoughOccurrences N r]
  simp [upperRoughOccurrences]

/-- Exact finite identity behind the reindexing step in `prop:upper`:

`∑_{1≤n≤N} U(n) = ∑_{16≤r<N} (1/r) R(N-r, r/(2 log r))`,

where the right-hand rough count uses the literal real cutoff and counts
exactly `1 ≤ m ≤ N-r`. -/
theorem upperResidual_mean_exact (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, upperResidual n =
      ∑ r ∈ Finset.Ico 16 N,
        (1 / (r : ℝ)) * realRoughCount (N - r) (dualCutoff r) := by
  classical
  calc
    ∑ n ∈ Finset.Icc 1 N, upperResidual n =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ r ∈ Finset.Ico 16 N,
            if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
              1 / (r : ℝ)
            else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact upperResidual_eq_common_distance_sum (Finset.mem_Icc.mp hn).2
    _ = ∑ r ∈ Finset.Ico 16 N,
          ∑ n ∈ Finset.Icc 1 N,
            if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
              1 / (r : ℝ)
            else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.Ico 16 N,
        (1 / (r : ℝ)) * realRoughCount (N - r) (dualCutoff r) := by
      apply Finset.sum_congr rfl
      intro r _hr
      calc
        (∑ n ∈ Finset.Icc 1 N,
            if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
              1 / (r : ℝ)
            else 0) =
            (1 / (r : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N,
                if r < n ∧ IsRoughReal (n - r) (dualCutoff r) then
                  (1 : ℝ)
                else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          by_cases h : r < n ∧ IsRoughReal (n - r) (dualCutoff r) <;>
            simp [h]
        _ = (1 / (r : ℝ)) *
            realRoughCount (N - r) (dualCutoff r) := by
          rw [sum_upperRoughOccurrence_indicator]

end

end ErdosAverageCertificates
