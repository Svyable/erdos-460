import AcquisitionFixedPoint
import OwnerReuse

set_option warningAsError true

namespace Erdos460.ActualOwnerRetirement
open scoped BigOperators
open Classical
open Erdos460.Acquisition
open Erdos460.OwnerReuse

noncomputable def positiveSupport (n : ℕ) (tau : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun b => 0 < b ∧ Fresh n tau b)

/-- Exactly the positive selected offsets of the actual ledger, including
the unit mark and excluding the anchor and the sentinel. -/
theorem positiveSupport_eq_costSupport {n : ℕ} {tau : ℕ → ℕ}
    (hL : Ledger n tau) :
    positiveSupport n tau = (costSupport n tau).toFinset := by
  classical
  rw [cost_support_eq hL]
  ext b
  simp [positiveSupport, greedySupport]

noncomputable def fullCost (n : ℕ) (tau : ℕ → ℕ) : ℝ :=
  ∑ b ∈ positiveSupport n tau, 1 / (b : ℝ)

theorem prime_owner_mem {n q : ℕ} {tau : ℕ → ℕ}
    (hL : Ledger n tau) (hq : Erdos460.Acquisition.Prime q)
    (hp : 0 < tau q) (hn : tau q < n) :
    tau q ∈ positiveSupport n tau := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hn, hp, ?_⟩
  exact (fresh_iff_owner_or_unit hL hn).mpr (Or.inr ⟨q, hq, rfl⟩)

/-- A genuine earlier positive blocker always maps into this same
endpoint's full selected support. -/
theorem legal_blocker_mem {n d q : ℕ} {tau : ℕ → ℕ}
    (hL : Ledger n tau) (hq : Erdos460.Acquisition.Prime q)
    (hp : 0 < tau q) (hbefore : tau q < d) (hd : d < n) :
    tau q ∈ positiveSupport n tau :=
  prime_owner_mem hL hq hp (lt_trans hbefore hd)

variable {Row Owner : Type*}

/-- Nonnegative REAL row weights are required for the analytic normalization;
integer scaling cannot represent arbitrary logarithmic weights. -/
theorem retired_mass_le_real_incidence
    (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) (w : Row → ℝ)
    (hw : ∀ r ∈ rows, 0 ≤ w r) :
    (∑ r ∈ retired rows owners cheap, w r) ≤
      ∑ b ∈ owners, ∑ r ∈ rows, if cheap r b then w r else 0 := by
  classical
  rw [retired, Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with h
  · obtain ⟨b, hb, he⟩ := h
    calc
      w r = (if cheap r b then w r else 0) := by simp [he]
      _ ≤ ∑ a ∈ owners, if cheap r a then w r else 0 :=
        Finset.single_le_sum (f := fun a => if cheap r a then w r else 0)
          (fun a _ => by
            split_ifs
            · exact hw r hr
            · exact le_refl 0) hb
  · exact Finset.sum_nonneg (fun a _ => by
      split_ifs
      · exact hw r hr
      · exact le_refl 0)

theorem real_mass_split (rows : Finset Row) (owners : Finset Owner)
    (cheap : Row → Owner → Prop) (w : Row → ℝ) :
    (∑ r ∈ rows, w r) =
      (∑ r ∈ retired rows owners cheap, w r) +
      ∑ r ∈ Erdos460.OwnerReuse.residual rows owners cheap, w r := by
  classical
  rw [retired, Erdos460.OwnerReuse.residual, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∃ b ∈ owners, cheap r b <;> simp [h]

/-- Group labels into owners without an injectivity hypothesis.
Co-owned labels all remain charged, exactly once each. -/
theorem label_mass_by_owner (labels owners : Finset ℕ)
    (tau : ℕ → ℕ) (rate : ℕ → ℝ)
    (hmem : ∀ q ∈ labels, tau q ∈ owners) :
    (∑ q ∈ labels, rate q) =
      ∑ b ∈ owners, ∑ q ∈ labels, if tau q = b then rate q else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  symm
  rw [Finset.sum_eq_single (tau q)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (hmem q hq))

/-- Actual-ledger retirement: label incidence envelopes and their co-owner
budgets imply a loss paid by the FULL cost at the SAME n. The envelopes
are explicit hypotheses; no analytic sieve estimate is hidden here. -/
theorem actual_cheap_retirement {n : ℕ} {tau : ℕ → ℕ}
    (hL : Ledger n tau) (rows : Finset Row) (labels : Finset ℕ)
    (cheap : Row → ℕ → Prop) (w : Row → ℝ) (rate : ℕ → ℝ) (E : ℝ)
    (hw : ∀ r ∈ rows, 0 ≤ w r)
    (hlabels : ∀ q ∈ labels, Erdos460.Acquisition.Prime q ∧ 0 < tau q ∧ tau q < n)
    (hinc : ∀ q ∈ labels,
      (∑ r ∈ rows, if cheap r q then w r else 0) ≤ rate q)
    (howner : ∀ b ∈ positiveSupport n tau,
      (∑ q ∈ labels, if tau q = b then rate q else 0) ≤ E / (b : ℝ)) :
    (∑ r ∈ retired rows labels cheap, w r) ≤ E * fullCost n tau := by
  classical
  have hmem : ∀ q ∈ labels, tau q ∈ positiveSupport n tau := by
    intro q hq
    obtain ⟨hp, hpos, hn⟩ := hlabels q hq
    exact prime_owner_mem hL hp hpos hn
  calc
    (∑ r ∈ retired rows labels cheap, w r) ≤
        ∑ q ∈ labels, ∑ r ∈ rows, if cheap r q then w r else 0 :=
      retired_mass_le_real_incidence rows labels cheap w hw
    _ ≤ ∑ q ∈ labels, rate q := Finset.sum_le_sum hinc
    _ = ∑ b ∈ positiveSupport n tau,
          ∑ q ∈ labels, if tau q = b then rate q else 0 :=
      label_mass_by_owner labels (positiveSupport n tau) tau rate hmem
    _ ≤ ∑ b ∈ positiveSupport n tau, E / (b : ℝ) :=
      Finset.sum_le_sum howner
    _ = E * fullCost n tau := by
      simp only [fullCost, div_eq_mul_inv, one_mul, Finset.mul_sum]

/-- All surviving rows have NO cheap label, with exact mass subtraction.
This is valid for arbitrary nonnegative real row weights. -/
theorem actual_residual_mass {n : ℕ} {tau : ℕ → ℕ}
    (hL : Ledger n tau) (rows : Finset Row) (labels : Finset ℕ)
    (cheap : Row → ℕ → Prop) (w : Row → ℝ) (rate : ℕ → ℝ)
    (D E : ℝ)
    (hw : ∀ r ∈ rows, 0 ≤ w r)
    (hlabels : ∀ q ∈ labels, Erdos460.Acquisition.Prime q ∧ 0 < tau q ∧ tau q < n)
    (hsupply : D ≤ ∑ r ∈ rows, w r)
    (hinc : ∀ q ∈ labels,
      (∑ r ∈ rows, if cheap r q then w r else 0) ≤ rate q)
    (howner : ∀ b ∈ positiveSupport n tau,
      (∑ q ∈ labels, if tau q = b then rate q else 0) ≤ E / (b : ℝ)) :
    D - E * fullCost n tau ≤ ∑ r ∈ Erdos460.OwnerReuse.residual rows labels cheap, w r := by
  have hcap := actual_cheap_retirement hL rows labels cheap w rate E
    hw hlabels hinc howner
  have hsplit := real_mass_split rows labels cheap w
  linarith

theorem residual_has_no_cheap_label (rows : Finset Row) (labels : Finset ℕ)
    (cheap : Row → ℕ → Prop) {r : Row}
    (hr : r ∈ Erdos460.OwnerReuse.residual rows labels cheap) :
    r ∈ rows ∧ ∀ q ∈ labels, ¬ cheap r q := by
  classical
  obtain ⟨hin, hnot⟩ := Finset.mem_filter.mp hr
  exact ⟨hin, fun q hq he => hnot ⟨q, hq, he⟩⟩

set_option pp.fullNames true
#print axioms positiveSupport_eq_costSupport
#print axioms prime_owner_mem
#print axioms legal_blocker_mem
#print axioms retired_mass_le_real_incidence
#print axioms real_mass_split
#print axioms label_mass_by_owner
#print axioms actual_cheap_retirement
#print axioms actual_residual_mass
#print axioms residual_has_no_cheap_label

end Erdos460.ActualOwnerRetirement
