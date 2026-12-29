-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import AcquisitionFixedPoint
import ForcedDescent

/-!
The monotone gap idea comes from constantterm/gln, ForMathlib/Combinatorics/CardBound.lean
(Monotone.exists_gap, 9924a353, Apache-2.0). Independent proof by incidence pricing.
Indices label bands (u i, u (i+1)]. The same n and owner clock serve all bands.
-/
set_option autoImplicit false
namespace Erdos460.Threshold
open Finset Acquisition

def Inside (u : ℕ → ℕ) (i d : ℕ) : Prop := u i < d ∧ d ≤ u (i+1)

theorem unique_band {u : ℕ → ℕ} (hu : Monotone u) {i j a : ℕ}
    (hi : Inside u i a) (hj : Inside u j a) : i = j := by
  unfold Inside at *
  rcases lt_trichotomy i j with h | h | h
  · have := hu (show i+1 ≤ j from h)
    omega
  · exact h
  · have := hu (show j+1 ≤ i from h)
    omega

/-- Every lost target is charged to a label with one common threshold. -/
def Charges (I P : Finset ℕ) (u τ : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (G : ℕ → Prop) (H : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ i ∈ I, ∀ d ∈ T i, ¬ G d → ∃ p ∈ P, Inside u i (τ p) ∧ H i p d

open scoped Classical in
noncomputable def price (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → Prop) (p i : ℕ) : ℕ :=
  ∑ d ∈ T i, if H i p d then w i d else 0

open scoped Classical in
noncomputable def loss (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ)
    (G : ℕ → Prop) (i : ℕ) : ℕ :=
  ∑ d ∈ T i, if G d then 0 else w i d

variable {I P : Finset ℕ} {u τ : ℕ → ℕ} {T : ℕ → Finset ℕ}
  {G : ℕ → Prop} {H : ℕ → ℕ → ℕ → Prop}

/-- One maximum per label, even if many bands submit demands for it. -/
theorem joint_loss (hu : Monotone u) (hc : Charges I P u τ T G H) (w : ℕ → ℕ → ℕ) :
    ∑ i ∈ I, loss T w G i ≤ ∑ p ∈ P, I.sup (price T w H p) := by
  classical
  let bill := fun i p => if Inside u i (τ p) then price T w H p i else 0
  calc
    _ ≤ ∑ i ∈ I, ∑ p ∈ P, bill i p := by
      apply sum_le_sum
      intro i hi
      have eq (p : ℕ) : bill i p =
          ∑ d ∈ T i, if Inside u i (τ p) ∧ H i p d then w i d else 0 := by
        by_cases h : Inside u i (τ p) <;> simp [bill, price, h]
      simp_rw [eq]
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      by_cases hg : G d
      · simp [hg]
      obtain ⟨p,hp,ha,hh⟩ := hc i hi d hd hg
      exact le_trans (by simp [hg,ha,hh]) (single_le_sum (fun _ _ => Nat.zero_le _) hp)
    _ = ∑ p ∈ P, ∑ i ∈ I, bill i p := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      by_cases e : ∃ i ∈ I, Inside u i (τ p)
      · obtain ⟨i,hi,ha⟩ := e
        rw [sum_eq_single i]
        · simpa [bill,ha] using (le_sup (f := price T w H p) hi)
        · intro j _ hne
          exact ite_eq_right (fun h => hne (unique_band hu h ha))
        · exact fun h => (h hi).elim
      · have zero : ∀ i ∈ I, bill i p = 0 :=
          fun i hi => ite_eq_right (fun h => e ⟨i,hi,h⟩)
        rw [sum_eq_zero zero]
        exact Nat.zero_le _

/-- At most one compromised band per distinct actual owner time. -/
theorem band_budget (hu : Monotone u) (hc : Charges I P u τ T G H)
    (bad : ∀ i ∈ I, ∃ d ∈ T i, ¬ G d) : I.card ≤ (P.image τ).card := by
  classical
  have hit : ∀ i ∈ I, ∃ a ∈ P.image τ, Inside u i a := by
    intro i hi
    obtain ⟨d,hd,hg⟩ := bad i hi
    obtain ⟨p,hp,ha,_⟩ := hc i hi d hd hg
    exact ⟨_,mem_image_of_mem τ hp,ha⟩
  let f := fun i => if h : i ∈ I then (hit i h).choose else 0
  have spec (i) (hi : i ∈ I) : f i ∈ P.image τ ∧ Inside u i (f i) := by
    simpa [f,hi] using (hit i hi).choose_spec
  apply card_le_card_of_injOn f (fun i hi => (spec i hi).1)
  intro i hi j hj he
  exact unique_band hu (spec i hi).2 (he.symm ▸ (spec j hj).2 : Inside u j (f i))

theorem clean_band (hu : Monotone u) (hc : Charges I P u τ T G H)
    (few : (P.image τ).card < I.card) : ∃ i ∈ I, ∀ d ∈ T i, G d := by
  by_contra! bad
  exact Nat.not_lt_of_ge (band_budget hu hc bad) few

end Erdos460.Threshold
