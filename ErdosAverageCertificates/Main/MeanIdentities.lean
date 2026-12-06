module
public import ErdosAverageCertificates.Main.ConditionalFullVariance

@[expose] public section


/-!
# Exact mean identities

These finite identities are the change-of-variables cores of the paper's
average lower and upper bounds.  They contain no asymptotics.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- File-local classical decidability for roughness indicators. -/
local instance meanClassicalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Occurrences of a rough distance `d` among `1 ≤ n ≤ N`. -/
noncomputable def roughOccurrences (N d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n ↦ d < n ∧ IsRough (n - d) d

@[simp]
theorem mem_roughOccurrences {N d n : ℕ} :
    n ∈ roughOccurrences N d ↔ 1 ≤ n ∧ n ≤ N ∧ d < n ∧ IsRough (n - d) d := by
  classical
  simp [roughOccurrences, and_assoc]

/-- Distance coordinates for the canonical self-rough sum. -/
theorem selfRoughSumQ_eq_distance_sum (n : ℕ) :
    selfRoughSumQ n =
      ∑ d ∈ Finset.Ico 1 n,
        if IsRough (n - d) d then 1 / (d : ℚ) else 0 := by
  classical
  rw [← roughTailQ_zero_eq_selfRoughSumQ, roughTailQ]
  have hinterval : Finset.Ioo 0 n = Finset.Ico 1 n := by
    ext d
    simp
    omega
  rw [hinterval]
  apply Finset.sum_congr rfl
  intro d _
  rw [roughIndicatorQ]
  by_cases h : IsRough (n - d) d <;> simp [h]

/-- An inner distance sum can be extended to a common outer cutoff by adding
an explicit occurrence indicator. -/
theorem selfRoughSumQ_eq_common_distance_sum {N n : ℕ} (hn : n ≤ N) :
    selfRoughSumQ n =
      ∑ d ∈ Finset.Ico 1 N,
        if d < n ∧ IsRough (n - d) d then 1 / (d : ℚ) else 0 := by
  classical
  rw [selfRoughSumQ_eq_distance_sum]
  have hfilter :
      (Finset.Ico 1 N).filter (fun d ↦ d < n ∧ IsRough (n - d) d) =
        (Finset.Ico 1 n).filter (fun d ↦ IsRough (n - d) d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd1, _hdN⟩, hdn, hrough⟩
      exact ⟨⟨hd1, hdn⟩, hrough⟩
    · rintro ⟨⟨hd1, hdn⟩, hrough⟩
      exact ⟨⟨hd1, by omega⟩, hdn, hrough⟩
  calc
    (∑ d ∈ Finset.Ico 1 n,
        if IsRough (n - d) d then 1 / (d : ℚ) else 0) =
        ∑ d ∈ (Finset.Ico 1 n).filter (fun d ↦ IsRough (n - d) d),
          1 / (d : ℚ) := by rw [Finset.sum_filter]
    _ = ∑ d ∈ (Finset.Ico 1 N).filter
        (fun d ↦ d < n ∧ IsRough (n - d) d), 1 / (d : ℚ) := by rw [hfilter]
    _ = ∑ d ∈ Finset.Ico 1 N,
        if d < n ∧ IsRough (n - d) d then 1 / (d : ℚ) else 0 := by
      rw [Finset.sum_filter]

/-- Subtracting `d` maps rough occurrences bijectively onto rough integers up
to `N-d`. -/
theorem image_roughOccurrences_sub (N d : ℕ) :
    (roughOccurrences N d).image (fun n ↦ n - d) =
      (Finset.Icc 1 (N - d)).filter fun m ↦ IsRough m d := by
  classical
  ext m
  simp only [Finset.mem_image, mem_roughOccurrences, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨hn1, hnN, hdn, hrough⟩, hnm⟩
    rw [← hnm]
    exact ⟨⟨by omega, by omega⟩, hrough⟩
  · rintro ⟨⟨hm1, hmN⟩, hrough⟩
    refine ⟨m + d, ?_, by omega⟩
    exact ⟨by omega, by omega, by omega, by simpa using hrough⟩

theorem sub_injOn_roughOccurrences (N d : ℕ) :
    Set.InjOn (fun n ↦ n - d) (roughOccurrences N d) := by
  intro n hn m hm heq
  have hdn := (mem_roughOccurrences.mp hn).2.2.1
  have hdm := (mem_roughOccurrences.mp hm).2.2.1
  change n - d = m - d at heq
  calc
    n = (n - d) + d := (Nat.sub_add_cancel hdn.le).symm
    _ = (m - d) + d := by rw [heq]
    _ = m := Nat.sub_add_cancel hdm.le

/-- Exact occurrence count in terms of the paper's rough-number function. -/
theorem card_roughOccurrences (N d : ℕ) :
    (roughOccurrences N d).card = roughCount (N - d) d := by
  classical
  calc
    (roughOccurrences N d).card =
        ((roughOccurrences N d).image (fun n ↦ n - d)).card :=
      (Finset.card_image_of_injOn (sub_injOn_roughOccurrences N d)).symm
    _ = ((Finset.Icc 1 (N - d)).filter fun m ↦ IsRough m d).card := by
      rw [image_roughOccurrences_sub]
    _ = roughCount (N - d) d := rfl

/-- Summing an occurrence indicator gives the rough count. -/
theorem sum_roughOccurrence_indicator (N d : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (if d < n ∧ IsRough (n - d) d then (1 : ℚ) else 0) =
      roughCount (N - d) d := by
  classical
  rw [← card_roughOccurrences N d]
  simp [roughOccurrences]

/-- Exact finite identity behind `prop:lower`:
`∑_{n≤N} L(n) = ∑_{d<N} R(N-d,d)/d`. -/
theorem selfRough_mean_exact (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, selfRoughSumQ n =
      ∑ d ∈ Finset.Ico 1 N,
        (roughCount (N - d) d : ℚ) / (d : ℚ) := by
  classical
  calc
    ∑ n ∈ Finset.Icc 1 N, selfRoughSumQ n =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ d ∈ Finset.Ico 1 N,
            if d < n ∧ IsRough (n - d) d then 1 / (d : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact selfRoughSumQ_eq_common_distance_sum (Finset.mem_Icc.mp hn).2
    _ = ∑ d ∈ Finset.Ico 1 N,
          ∑ n ∈ Finset.Icc 1 N,
            if d < n ∧ IsRough (n - d) d then 1 / (d : ℚ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.Ico 1 N,
        (roughCount (N - d) d : ℚ) / (d : ℚ) := by
      apply Finset.sum_congr rfl
      intro d hd
      calc
        (∑ n ∈ Finset.Icc 1 N,
            if d < n ∧ IsRough (n - d) d then 1 / (d : ℚ) else 0) =
            (1 / (d : ℚ)) *
              ∑ n ∈ Finset.Icc 1 N,
                if d < n ∧ IsRough (n - d) d then (1 : ℚ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          by_cases h : d < n ∧ IsRough (n - d) d <;> simp [h]
        _ = (1 / (d : ℚ)) * roughCount (N - d) d := by
          rw [sum_roughOccurrence_indicator]
        _ = (roughCount (N - d) d : ℚ) / (d : ℚ) := by ring

end

end ErdosAverageCertificates
