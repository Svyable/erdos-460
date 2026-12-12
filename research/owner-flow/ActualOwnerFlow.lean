import WeightedHall
import OwnerCuts

/-! Exact finite cuts on the original same-endpoint legal owner graph.
The owner type includes every offset below n. No legal label is removed. -/
namespace Erdos460.ActualOwnerFlow
open Erdos460.Acquisition Erdos460.OwnerCuts Erdos460.SeedRetirement
open Erdos460.WeightedHall Finset

universe u
variable {α : Type u} [Fintype α]

def edge (n Z R : Nat) (tau : Nat → Nat) (row : α → Row)
    (a : α) (b : Fin n) : Prop :=
  ∃ q, Legal n Z R tau (row a) q ∧ tau q = b.val

noncomputable def closedRows (n Z R : Nat) (tau : Nat → Nat)
    (row : α → Row) (U : Finset (Fin n)) : Finset α := by
  classical
  exact univ.filter (fun a => ∀ q, Legal n Z R tau (row a) q → tau q ∈ U.image Fin.val)

theorem complete_neighborhoods {n Z R : Nat} {tau : Nat → Nat} {row : α → Row}
    (hvalid : ∀ a, hit n (row a).1 (row a).2 < n) (U : Finset (Fin n)) :
    forced (edge n Z R tau row) U = closedRows n Z R tau row U := by
  classical
  ext a
  simp only [mem_forced, closedRows, mem_filter, mem_univ, true_and]
  constructor
  · intro h q hq
    have hb : tau q < n := lt_trans hq.2.2.2.2.2.1 (hvalid a)
    have hu : (⟨tau q,hb⟩ : Fin n) ∈ U := h ⟨tau q,hb⟩ ⟨q,hq,rfl⟩
    exact mem_image.mpr ⟨⟨tau q,hb⟩,hu,rfl⟩
  · intro h b hb
    obtain ⟨q,hq,hbq⟩ := hb
    obtain ⟨b',hb',he⟩ := mem_image.mp (h q hq)
    have hh : b' = b := Fin.ext (he.trans hbq)
    simpa only [hh] using hb'

/-- Every retained edge lands at an actual positive selected offset. -/
theorem edge_selected {n Z R : Nat} {tau : Nat → Nat} {row : α → Row}
    (h : Ledger n tau) {a : α} {b : Fin n} (hb : edge n Z R tau row a b) :
    0 < b.val ∧ Fresh n tau b.val := by
  obtain ⟨q,hq,hbq⟩ := hb
  have ht : tau q < n := by simpa only [hbq] using b.isLt
  have hf := ((ledger_to_schedule h).owns q hq.1 (tau q) ht).mp rfl
  exact ⟨by simpa only [hbq] using hq.2.2.2.2.1, by simpa only [hbq] using hf.1⟩

/-- Sufficiency and necessity for every COMPLETE actual-label cut. -/
theorem actual_overflow_iff {n Z R : Nat} {tau : Nat → Nat} {row : α → Row}
    (hvalid : ∀ a, hit n (row a).1 (row a).2 < n)
    (w : α → Nat) (cap : Fin n → Nat) (e : Nat) :
    WithOverflow (edge n Z R tau row) w cap e ↔
      ∀ U : Finset (Fin n),
        (∑ a ∈ closedRows n Z R tau row U, w a) ≤ (∑ b ∈ U, cap b) + e := by
  rw [overflow_iff_cuts]
  unfold Cuts
  simp only [complete_neighborhoods hvalid]

theorem actual_zero_excess_iff {n Z R : Nat} {tau : Nat → Nat} {row : α → Row}
    (hvalid : ∀ a, hit n (row a).1 (row a).2 < n)
    (w : α → Nat) (cap : Fin n → Nat) :
    Split (edge n Z R tau row) w cap ↔
      ∀ U : Finset (Fin n),
        (∑ a ∈ closedRows n Z R tau row U, w a) ≤ (∑ b ∈ U, cap b) := by
  rw [split_iff_cuts]
  unfold Cuts
  simp only [complete_neighborhoods hvalid, Nat.add_zero]

/-- The exact least overflow. No small-deficit estimate is asserted. -/
theorem actual_least_overflow {n Z R : Nat} {tau : Nat → Nat} {row : α → Row}
    (w : α → Nat) (cap : Fin n → Nat) (e : Nat) :
    WithOverflow (edge n Z R tau row) w cap e ↔
      deficit (edge n Z R tau row) w cap ≤ e :=
  overflow_iff_deficit _ _ _ _

#print axioms complete_neighborhoods
#print axioms edge_selected
#print axioms actual_overflow_iff
#print axioms actual_zero_excess_iff
#print axioms actual_least_overflow
end Erdos460.ActualOwnerFlow
