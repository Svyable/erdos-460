/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import FC460Reference
import FrozenSourceTests460

/-!
# Erdős #460: the FC definitions against the frozen source tests

Referee step.  `fcCandidate` packages the exact Formal Conjectures definitions
(`FCReference.Erdos460`, copied verbatim from google-deepmind/formal-conjectures at
5f2098d5aa4410777edbbc2d49b5b8671eec7835).  The Boolean `fcProperB` is proved equivalent to
the FC predicate `Proper` for all inputs, so the tests speak about `Proper` itself.

* `fc_passes_frozen`: every frozen row (0 ≤ n ≤ 36, both conventions).
* `fc_passes_totals`: every frozen reciprocal total, with the source weight `1 / a`.
* `witness_*`: nondegenerate witnesses at n = 30, in the FC functions themselves.
-/

open FCReference.Erdos460

namespace Fidelity460

/-- Bounded Boolean reading of the FC part (ii) condition. -/
def fcProperB (n a : ℕ) : Bool :=
  (List.range (a + 1)).any fun p => decide (Nat.Prime p) && (n - a) % p == 0

theorem fcProperB_iff (n a : ℕ) : fcProperB n a = true ↔ Proper n a := by
  unfold fcProperB Proper
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨p, hp, hpr, hmod⟩
    exact ⟨p, hpr, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨p, hpr, hpa, hdvd⟩
    exact ⟨p, by omega, hpr, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- The exact FC definitions as a test candidate. -/
def fcCandidate : Candidate where
  sel := selected
  properB := fcProperB

/-- **Frozen tests pass.** The FC scan and part (ii) condition reproduce every row of
the source-only oracle. -/
theorem fc_passes_frozen : passes fcCandidate = true := by decide +kernel

/-- **Frozen totals pass** with the source weight `1 / a`. -/
theorem fc_passes_totals : passesTotals fcCandidate (fun _ a => (1 : ℚ) / a) = true := by
  decide +kernel

/-- `properSum` computed through the Boolean reading (any decidability instance). -/
theorem properSum_eq_B (b : Bool) (n : ℕ) :
    properSum b n =
      ∑ a ∈ (selected b n).filter (fun a => fcProperB n a = true), (1 : ℝ) / a := by
  classical
  unfold properSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, fcProperB_iff]

/-- `roughSum` computed through the Boolean reading. -/
theorem roughSum_eq_B (b : Bool) (n : ℕ) :
    roughSum b n =
      ∑ a ∈ (selected b n).filter (fun a => fcProperB n a = false), (1 : ℝ) / a := by
  classical
  unfold roughSum Rough
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, ← fcProperB_iff, Bool.not_eq_true]

/-! ### Nondegenerate witnesses (n = 30, main convention)

Degenerate inputs satisfy almost any definition.  At `n = 30` the main scan selects eight
values, part (ii) and part (iii) are both nonempty, and the two conventions differ. -/

theorem witness_selected_30 : selected true 30 = {1, 7, 11, 13, 17, 19, 23, 29} := by
  decide +kernel

theorem witness_proper_30 :
    (selected true 30).filter (fun a => fcProperB 30 a = true) = {17, 19, 23} := by
  decide +kernel

theorem witness_conventions_differ_30 : selected true 30 ≠ selected false 30 := by
  decide +kernel

theorem witness_properSum_30 : properSum true 30 = 1151 / 7429 := by
  rw [properSum_eq_B, witness_proper_30]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem witness_properSum_pos_30 : 0 < properSum true 30 := by
  rw [witness_properSum_30]; norm_num

theorem witness_rough_30 :
    (selected true 30).filter (fun a => fcProperB 30 a = false) = {1, 7, 11, 13, 29} := by
  decide +kernel

theorem witness_roughSum_30 : roughSum true 30 = 39049 / 29029 := by
  rw [roughSum_eq_B, witness_rough_30]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem witness_roughSum_pos_30 : 0 < roughSum true 30 := by
  rw [witness_roughSum_30]; norm_num

theorem witness_totalSum_30 : totalSum true 30 = 323507400 / 215656441 := by
  unfold totalSum
  rw [witness_selected_30]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- The split is exact at the witness: proper + rough = total. -/
theorem witness_split_30 : properSum true 30 + roughSum true 30 = totalSum true 30 := by
  rw [witness_properSum_30, witness_roughSum_30, witness_totalSum_30]; norm_num

end Fidelity460

#print axioms Fidelity460.fcProperB_iff
#print axioms Fidelity460.fc_passes_frozen
#print axioms Fidelity460.fc_passes_totals
#print axioms Fidelity460.properSum_eq_B
#print axioms Fidelity460.witness_selected_30
#print axioms Fidelity460.witness_proper_30
#print axioms Fidelity460.witness_conventions_differ_30
#print axioms Fidelity460.witness_properSum_30
#print axioms Fidelity460.witness_properSum_pos_30
#print axioms Fidelity460.witness_roughSum_pos_30
#print axioms Fidelity460.roughSum_eq_B
#print axioms Fidelity460.witness_roughSum_30
#print axioms Fidelity460.witness_totalSum_30
#print axioms Fidelity460.witness_split_30
