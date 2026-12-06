module
public import ErdosAverageCertificates.Foundations.Extremal

@[expose] public section


/-!
# The self-rough construction

Formalization of `lem:self-rough` from the paper.
-/

namespace ErdosAverageCertificates

theorem selfRoughSet_subset (n : ℕ) : selfRoughSet n ⊆ Finset.Ico 1 n := by
  classical
  intro a ha
  exact (Finset.mem_filter.mp ha).1

theorem selfRoughSet_pairwiseCoprime (n : ℕ) : PairwiseCoprime (selfRoughSet n) := by
  classical
  intro a ha b hb hab
  by_contra hcoprime
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcoprime
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have ha_lt : a < n := (Finset.mem_Ico.mp ha_mem.1).2
  have hb_lt : b < n := (Finset.mem_Ico.mp hb_mem.1).2
  have ha_rough : IsRough a (n - a) := ha_mem.2
  have hb_rough : IsRough b (n - b) := hb_mem.2
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · have hp_gap : p ∣ b - a := by
      exact Nat.dvd_sub hpb hpa
    have hp_le_gap : p ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab_lt) hp_gap
    have hgap_lt : b - a < n - a := Nat.sub_lt_sub_right hab_lt.le hb_lt
    have hp_lt_cutoff : p < n - a := hp_le_gap.trans_lt hgap_lt
    rcases ha_rough with ha_one | ha_divisors
    · subst a
      exact hp.not_dvd_one hpa
    · exact (Nat.lt_asymm hp_lt_cutoff (ha_divisors p hp hpa))
  · have hp_gap : p ∣ a - b := by
      exact Nat.dvd_sub hpa hpb
    have hp_le_gap : p ≤ a - b := Nat.le_of_dvd (Nat.sub_pos_of_lt hba_lt) hp_gap
    have hgap_lt : a - b < n - b := Nat.sub_lt_sub_right hba_lt.le ha_lt
    have hp_lt_cutoff : p < n - b := hp_le_gap.trans_lt hgap_lt
    rcases hb_rough with hb_one | hb_divisors
    · subst b
      exact hp.not_dvd_one hpb
    · exact (Nat.lt_asymm hp_lt_cutoff (hb_divisors p hp hpb))

theorem selfRoughSet_admissible (n : ℕ) : Admissible n (selfRoughSet n) :=
  ⟨selfRoughSet_subset n, selfRoughSet_pairwiseCoprime n⟩

/-- The self-rough weight is bounded by the exact rational extremal value. -/
theorem selfRoughSumQ_le_extremalQ (n : ℕ) : selfRoughSumQ n ≤ extremalQ n := by
  exact shiftedWeightQ_le_extremalQ (selfRoughSet_admissible n)

/-- Real form of the self-rough lower sum. -/
noncomputable def selfRoughSum (n : ℕ) : ℝ :=
  selfRoughSumQ n

/-- The pointwise inequality `L(n) ≤ M(n)` in `lem:self-rough`. -/
theorem selfRoughSum_le_extremal (n : ℕ) : selfRoughSum n ≤ extremal n := by
  exact (Rat.cast_le (K := ℝ)).2 (selfRoughSumQ_le_extremalQ n)

end ErdosAverageCertificates
