import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option warningAsError true
namespace Erdos460.OwnerReuse
open scoped BigOperators
open Classical

variable {Row Owner : Type*}

noncomputable def retired (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) : Finset Row := by
  classical
  exact rows.filter (fun r => ∃ b ∈ owners, cheap r b)

noncomputable def residual (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) : Finset Row := by
  classical
  exact rows.filter (fun r => ¬ ∃ b ∈ owners, cheap r b)

/-- Retire all rows with any cheap edge. Co-owner or cross-target reuse
does not require injectivity: incidences can overcount, never undercount. -/
theorem retired_mass_le_incidence (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) (w : Row → ℕ) :
    (∑ r ∈ retired rows owners cheap, w r) ≤
      ∑ b ∈ owners, ∑ r ∈ rows, if cheap r b then w r else 0 := by
  classical
  rw [retired, Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with h
  · obtain ⟨b,hb,he⟩ := h
    calc
      w r = (if cheap r b then w r else 0) := by simp [he]
      _ ≤ ∑ a ∈ owners, if cheap r a then w r else 0 :=
        Finset.single_le_sum (f := fun a => if cheap r a then w r else 0)
          (fun _ _ => Nat.zero_le _) hb
  · exact Nat.zero_le _

theorem mass_split (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) (w : Row → ℕ) :
    (∑ r ∈ rows, w r) =
      (∑ r ∈ retired rows owners cheap, w r) +
      ∑ r ∈ residual rows owners cheap, w r := by
  classical
  rw [retired, residual, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∃ b ∈ owners, cheap r b <;> simp [h]

/-- Every residual row lacks a cheap edge. Integer-scaled rational weights
and the budget must belong to the SAME endpoint. -/
theorem expensive_only_mass (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) (w : Row → ℕ) (D C : ℕ)
    (hsupply : D ≤ ∑ r ∈ rows, w r)
    (hcap : (∑ b ∈ owners, ∑ r ∈ rows, if cheap r b then w r else 0) ≤ C) :
    D-C ≤ ∑ r ∈ residual rows owners cheap, w r := by
  classical
  have h₁ := (retired_mass_le_incidence rows owners cheap w).trans hcap
  have h₂ := mass_split rows owners cheap w
  omega

noncomputable def forced (rows : Finset Row) (owners U : Finset Owner)
    (edge : Row → Owner → Prop) : Finset Row := by
  classical
  exact rows.filter (fun r => ∀ b ∈ owners, edge r b → b ∈ U)

/-- Necessary weighted cut inequality for a legal fractional flow after
common integer scaling. The converse is a separate written flow argument. -/
theorem forced_cut_le_capacity_add_miss
    (rows : Finset Row) (owners U : Finset Owner)
    (edge : Row → Owner → Prop) (w miss : Row → ℕ)
    (cap : Owner → ℕ) (flow : Row → Owner → ℕ)
    (hU : U ⊆ owners)
    (hlegal : ∀ r ∈ rows, ∀ b ∈ owners, ¬ edge r b → flow r b = 0)
    (hdemand : ∀ r ∈ rows, w r = miss r + ∑ b ∈ owners, flow r b)
    (hcap : ∀ b ∈ U, (∑ r ∈ rows, flow r b) ≤ cap b) :
    (∑ r ∈ forced rows owners U edge, w r) ≤
      (∑ b ∈ U, cap b) + ∑ r ∈ rows, miss r := by
  classical
  let F := forced rows owners U edge
  have hF : F ⊆ rows := by
    intro r hr
    exact (Finset.mem_filter.mp hr).1
  have hrow (r : Row) (hr : r ∈ F) :
      w r = miss r + ∑ b ∈ U, flow r b := by
    have hforced := (Finset.mem_filter.mp hr).2
    have hsum : (∑ b ∈ U, flow r b) = ∑ b ∈ owners, flow r b := by
      apply Finset.sum_subset hU
      intro b hb hnot
      apply hlegal r (hF hr) b hb
      intro he
      exact hnot (hforced b hb he)
    rw [hsum]
    exact hdemand r (hF hr)
  change (∑ r ∈ F, w r) ≤ _
  calc
    (∑ r ∈ F, w r) = ∑ r ∈ F, (miss r + ∑ b ∈ U, flow r b) :=
      Finset.sum_congr rfl hrow
    _ = (∑ r ∈ F, miss r) + ∑ b ∈ U, ∑ r ∈ F, flow r b := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := F) (t := U)]
    _ ≤ (∑ r ∈ rows, miss r) + ∑ b ∈ U, cap b := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => Nat.zero_le _)
      · apply Finset.sum_le_sum
        intro b hb
        exact (Finset.sum_le_sum_of_subset_of_nonneg hF
          (fun _ _ _ => Nat.zero_le _)).trans (hcap b hb)
    _ = _ := Nat.add_comm _ _

set_option pp.fullNames true
#print axioms retired_mass_le_incidence
#print axioms mass_split
#print axioms expensive_only_mass
#print axioms forced_cut_le_capacity_add_miss
end Erdos460.OwnerReuse
