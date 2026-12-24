/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import FC460Reference

/-!
# Erdős #460: equivalent mutants and an invisible boundary

Two facts the planted-mutant step turned up, proved for all inputs.

* `selectedNoPrescribe_eq`: deleting the clause that inserts `a_1 = 1` unconditionally
  changes nothing.  The mutant is equivalent, so no test can or should catch it.
* `properLt_iff_proper_of_mem_selected_true`: in the main convention (test against
  `a_0 = 0`), the boundary case `p = a_i` of part (ii) never occurs on a selected value.
  So the `p < a_i` misreading agrees with FC's `p ≤ a_i` on every value that part (ii)
  sums (`properSum_eq_properLtSum_true`), and only rows of the [ErGr80] convention can
  catch it.  A test suite on `properSum true` alone is blind to that planted error.
-/

open FCReference.Erdos460

namespace Fidelity460

/-- The FC scan without the clause `t + 1 = 1`. -/
def greedyPrefixNoPrescribe (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefixNoPrescribe includeZero n t
      if ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

def selectedNoPrescribe (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefixNoPrescribe includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

theorem coprime_pred_self {n : ℕ} (hn : 0 < n) : Nat.Coprime (n - 1) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Nat.gcd (m + 1 - 1) (m + 1) = 1
  rw [Nat.add_sub_cancel, Nat.gcd_self_add_right, Nat.gcd_one_right]

theorem greedyPrefixNoPrescribe_eq (b : Bool) {n : ℕ} (hn : 0 < n) :
    ∀ t, greedyPrefixNoPrescribe b n t = greedyPrefix b n t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have key : t = 0 → ∀ c ∈ greedyPrefix b n t, Nat.Coprime (n - (t + 1)) (n - c) := by
      intro ht c hc
      subst ht
      cases b
      · simp [greedyPrefix] at hc
      · simp [greedyPrefix] at hc
        subst hc
        simpa using coprime_pred_self hn
    dsimp only [greedyPrefixNoPrescribe, greedyPrefix]
    rw [ih]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Or.inr h1) h2
    · rcases h2 with h2 | h2
      · exact absurd (key (by omega)) h1
      · exact absurd h2 h1
    · rfl

/-- **Equivalent mutant.** The prescribed `a_1 = 1` clause is redundant in both
conventions and at every `n`. -/
theorem selectedNoPrescribe_eq (b : Bool) (n : ℕ) :
    selectedNoPrescribe b n = selected b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext a
    simp only [selectedNoPrescribe, selected, Finset.mem_filter]
    omega
  · unfold selectedNoPrescribe selected
    rw [greedyPrefixNoPrescribe_eq b hn]

theorem zero_mem_greedyPrefix_true (n : ℕ) : ∀ t, 0 ∈ greedyPrefix true n t := by
  intro t
  induction t with
  | zero => simp [greedyPrefix]
  | succ t ih =>
    dsimp only [greedyPrefix]
    split_ifs
    · exact Finset.mem_insert_of_mem ih
    · exact ih

/-- In the main convention every selected translate is coprime to `n`. -/
theorem coprime_of_mem_greedyPrefix_true {n : ℕ} (hn : 0 < n) :
    ∀ t, ∀ a ∈ greedyPrefix true n t, 0 < a → Nat.Coprime (n - a) n := by
  intro t
  induction t with
  | zero =>
    intro a ha hpos
    simp [greedyPrefix] at ha
    omega
  | succ t ih =>
    intro a ha hpos
    dsimp only [greedyPrefix] at ha
    split_ifs at ha with h
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases h with h | h
        · rw [h]; exact coprime_pred_self hn
        · simpa using h 0 (zero_mem_greedyPrefix_true n t)
      · exact ih a ha hpos
    · exact ih a ha hpos

/-- **Invisible boundary.** On a value selected by the main scan, a prime `p ≤ a`
dividing `n - a` is automatically `< a`. -/
theorem properLt_iff_proper_of_mem_selected_true {n a : ℕ} (ha : a ∈ selected true n) :
    (∃ p, Nat.Prime p ∧ p < a ∧ p ∣ n - a) ↔ Proper n a := by
  obtain ⟨hmem, hpos, han⟩ := Finset.mem_filter.mp ha
  constructor
  · rintro ⟨p, hp, hpa, hd⟩
    exact ⟨p, hp, hpa.le, hd⟩
  · rintro ⟨p, hp, hpa, hd⟩
    rcases hpa.lt_or_eq with hlt | heq
    · exact ⟨p, hp, hlt, hd⟩
    · exfalso
      have hcop := coprime_of_mem_greedyPrefix_true (by omega) (n - 1) a hmem hpos
      have h2 : p ∣ (n - a) + a := Nat.dvd_add hd (heq ▸ dvd_refl p)
      rw [Nat.sub_add_cancel han.le] at h2
      have h3 : p ∣ Nat.gcd (n - a) n := Nat.dvd_gcd hd h2
      rw [Nat.Coprime.gcd_eq_one hcop] at h3
      exact hp.ne_one (Nat.dvd_one.mp h3)

/-- Consequence: `properSum true` is unchanged by the `p < a_i` misreading. -/
theorem properSum_eq_properLtSum_true (n : ℕ) :
    properSum true n = by
      classical
      exact ∑ a ∈ (selected true n).filter
        (fun a => ∃ p, Nat.Prime p ∧ p < a ∧ p ∣ n - a), (1 : ℝ) / a := by
  classical
  unfold properSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨ha, (properLt_iff_proper_of_mem_selected_true ha).mpr hp⟩
  · rintro ⟨ha, hp⟩
    exact ⟨ha, (properLt_iff_proper_of_mem_selected_true ha).mp hp⟩

end Fidelity460

#print axioms Fidelity460.greedyPrefixNoPrescribe_eq
#print axioms Fidelity460.selectedNoPrescribe_eq
#print axioms Fidelity460.coprime_of_mem_greedyPrefix_true
#print axioms Fidelity460.properLt_iff_proper_of_mem_selected_true
#print axioms Fidelity460.properSum_eq_properLtSum_true
