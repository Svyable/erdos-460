import OwnerWheel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option warningAsError true
namespace Erdos460.HalfRough
open scoped BigOperators

/-- A normalized owner load: each row consumes a fraction of its owner's weight. -/
def load (P : ℕ → Finset ℕ) (x : ℕ → ℕ → ℚ) (b : ℕ) : ℚ :=
  ∑ p ∈ P b, x b p

def chargeMass (O : Finset ℕ) (P : ℕ → Finset ℕ)
    (u : ℕ → ℚ) (x : ℕ → ℕ → ℚ) : ℚ :=
  ∑ b ∈ O, u b * load P x b

/-- Ordered off-diagonal energy (diagonal removed). -/
def reuseEnergy (O : Finset ℕ) (P : ℕ → Finset ℕ)
    (u : ℕ → ℚ) (x : ℕ → ℕ → ℚ) : ℚ :=
  ∑ b ∈ O, u b * ((load P x b)^2 - ∑ p ∈ P b, (x b p)^2)

theorem quadratic_reuse_budget (O : Finset ℕ) (P : ℕ → Finset ℕ)
    (u : ℕ → ℚ) (x : ℕ → ℕ → ℚ)
    (hu : ∀ b ∈ O, 0 ≤ u b)
    (hx : ∀ b ∈ O, ∀ p ∈ P b, 0 ≤ x b p ∧ x b p ≤ 1/2) :
    (chargeMass O P u x)^2 ≤
      (∑ b ∈ O, u b) * (chargeMass O P u x / 2 + reuseEnergy O P u x) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (R := ℚ) O (r := fun b => u b * load P x b)
    (f := u) (g := fun b => u b * (load P x b)^2)
    hu (fun b hb => mul_nonneg (hu b hb) (sq_nonneg _))
    (fun b _ => by ring_nf; exact le_rfl)
  have hd : (∑ b ∈ O, u b * (∑ p ∈ P b, (x b p)^2)) ≤
      chargeMass O P u x / 2 := by
    unfold chargeMass load
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b hb
    have hlocal : (∑ p ∈ P b, (x b p)^2) ≤
        (∑ p ∈ P b, x b p) / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      have h := hx b hb p hp
      nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    have hm := mul_le_mul_of_nonneg_left hlocal (hu b hb)
    nlinarith only [hm]
  have he : (∑ b ∈ O, u b * (load P x b)^2) =
      (∑ b ∈ O, u b * (∑ p ∈ P b, (x b p)^2)) + reuseEnergy O P u x := by
    unfold reuseEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (show (∑ b ∈ O, u b * (∑ p ∈ P b, (x b p)^2)) + reuseEnergy O P u x ≤ chargeMass O P u x / 2 + reuseEnergy O P u x by linarith only [hd]) (Finset.sum_nonneg hu))

def ownerCost (b : ℕ) : ℚ := 1 / (b : ℚ)

def rowFraction (b p : ℕ) : ℚ := (b : ℚ) / ((b+2*p : ℕ) : ℚ)

/-- Actual positive owner geometry implies the half-owner price cap. -/
theorem row_fraction_half {b p : ℕ} (hb : 0 < b) (hhalf : 2*b < b+2*p) :
    0 ≤ rowFraction b p ∧ rowFraction b p ≤ 1/2 := by
  have hbq : (0:ℚ) < b := by exact_mod_cast hb
  have haq : (0:ℚ) < ((b+2*p : ℕ) : ℚ) := by exact_mod_cast (show 0 < b+2*p by omega)
  have hq : (2:ℚ)*(b:ℚ) < ((b+2*p : ℕ) : ℚ) := by exact_mod_cast hhalf
  unfold rowFraction
  refine ⟨div_nonneg hbq.le haq.le, ?_⟩
  apply (div_le_iff₀ haq).mpr
  linarith

theorem owner_row_price {b p : ℕ} (hb : 0 < b) :
    ownerCost b * rowFraction b p = 1 / ((b+2*p : ℕ) : ℚ) := by
  have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  unfold ownerCost rowFraction
  field_simp

/-- Actual selected owner rows satisfying the quarter-rough predecessor bound.
No injective target assignment is required for this bound on the row bill. -/
theorem greedy_reuse_budget {n : ℕ} {B : ℕ → Prop} {anchor : Bool}
    (g : Greedy anchor n B) (O : Finset ℕ) (P : ℕ → Finset ℕ)
    (hO : ∀ b ∈ O, B b)
    (hP : ∀ b ∈ O, ∀ p ∈ P b, OwnerTarget n b p ∧ 2*b < b+2*p) :
    (∑ b ∈ O, ∑ p ∈ P b, (1:ℚ) / ((b+2*p : ℕ) : ℚ))^2 ≤
      (∑ b ∈ O, ownerCost b) *
      ((∑ b ∈ O, ∑ p ∈ P b, (1:ℚ) / ((b+2*p : ℕ) : ℚ))/2 +
       reuseEnergy O P ownerCost rowFraction) := by
  have h := quadratic_reuse_budget O P ownerCost rowFraction
    (fun b _ => by unfold ownerCost; positivity)
    (fun b hb p hp => row_fraction_half ((g b).mp (hO b hb)).1 (hP b hb p hp).2)
  have he : chargeMass O P ownerCost rowFraction =
      ∑ b ∈ O, ∑ p ∈ P b, (1:ℚ) / ((b+2*p : ℕ) : ℚ) := by
    unfold chargeMass load
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact owner_row_price ((g b).mp (hO b hb)).1
  rwa [he] at h

#print axioms quadratic_reuse_budget
#print axioms row_fraction_half
#print axioms owner_row_price
#print axioms greedy_reuse_budget

/-- Expand the excess into genuine distinct-prime interactions, not a
difference of unverified aggregate bounds. -/
theorem square_sub_diagonal (P : Finset ℕ) (x : ℕ → ℚ) :
    (∑ p ∈ P, x p)^2 - (∑ p ∈ P, (x p)^2) =
      ∑ p ∈ P, ∑ q ∈ P.erase p, x p * x q := by
  rw [pow_two, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mul_sum]
  have h := Finset.sum_erase_add P x hp
  rw [← h]
  ring

theorem reuse_energy_pairs (O : Finset ℕ) (P : ℕ → Finset ℕ)
    (u : ℕ → ℚ) (x : ℕ → ℕ → ℚ) :
    reuseEnergy O P u x =
      ∑ b ∈ O, u b * (∑ p ∈ P b, ∑ q ∈ (P b).erase p, x b p * x b q) := by
  unfold reuseEnergy load
  apply Finset.sum_congr rfl
  intro b _
  rw [square_sub_diagonal]

def rowBill (O : Finset ℕ) (P : ℕ → Finset ℕ) : ℚ :=
  ∑ b ∈ O, ∑ p ∈ P b, ownerCost (b+2*p)

/-- A covering ledger can overcount rejected offsets, never undercount them. -/
theorem row_cover_le_bill (O R : Finset ℕ) (P : ℕ → Finset ℕ)
    (hR : ∀ a ∈ R, ∃ b ∈ O, ∃ p ∈ P b, a = b+2*p) :
    (∑ a ∈ R, ownerCost a) ≤ rowBill O P := by
  classical
  let rows : Finset (Sigma (fun _ : ℕ => ℕ)) := O.sigma P
  let target : (Sigma (fun _ : ℕ => ℕ)) → ℕ := fun r => r.1+2*r.2
  have hsub : R ⊆ rows.image target := by
    intro a ha
    obtain ⟨b,hb,p,hp,he⟩ := hR a ha
    exact Finset.mem_image.mpr ⟨⟨b,p⟩, Finset.mem_sigma.mpr ⟨hb,hp⟩, he.symm⟩
  calc
    (∑ a ∈ R, ownerCost a) ≤ ∑ a ∈ rows.image target, ownerCost a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by unfold ownerCost; positivity)
    _ ≤ ∑ r ∈ rows, ownerCost (target r) := by
      apply Finset.sum_image_le_of_nonneg
      intro a _
      unfold ownerCost
      positivity
    _ = rowBill O P := by
      unfold rowBill
      exact Finset.sum_sigma O P (fun r => ownerCost (target r))

noncomputable def energyOwners (n : ℕ) (B : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.range n).filter B

noncomputable def energyPrimes (n : ℕ) (R : Finset ℕ) (b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p =>
    OwnerTarget n b p ∧ 2*b < b+2*p ∧ b+2*p ∈ R

/-- Actual anchored wheel-range rejections have a covering ledger and a
quadratic budget on the very same endpoint. -/
theorem actual_quarter_energy {n Y : ℕ} {B : ℕ → Prop}
    (g : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y) (R : Finset ℕ)
    (hR : ∀ a ∈ R, 8 ≤ a ∧ a < n ∧ Quarter n a ∧ 3*Y < a ∧ ¬ B a) :
    (∑ a ∈ R, ownerCost a) ≤ rowBill (energyOwners n B) (energyPrimes n R) ∧
    (rowBill (energyOwners n B) (energyPrimes n R))^2 ≤
      (∑ b ∈ energyOwners n B, ownerCost b) *
      (rowBill (energyOwners n B) (energyPrimes n R)/2 +
       reuseEnergy (energyOwners n B) (energyPrimes n R) ownerCost rowFraction) := by
  classical
  have hO : ∀ b ∈ energyOwners n B, B b := by
    intro b hb
    exact (Finset.mem_filter.mp hb).2
  have hP : ∀ b ∈ energyOwners n B, ∀ p ∈ energyPrimes n R b,
      OwnerTarget n b p ∧ 2*b < b+2*p := by
    intro b _ p hp
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨h.1,h.2.1⟩
  constructor
  · apply row_cover_le_bill
    intro a ha
    obtain ⟨ha8,han,hq,hy,hm⟩ := hR a ha
    obtain ⟨b,p,hb,hT,hshape,hhalf⟩ :=
      (primorial_owner_transfer g he ha8 han hq hcap hy).mp hm
    have hbn := ((g b).mp hb).2.1
    have hpn : p < n := by omega
    refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbn,hb⟩,
      p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn,hT,?_,?_⟩,hshape⟩
    · omega
    · rwa [← hshape]
  · exact greedy_reuse_budget g _ _ hO hP

#print axioms square_sub_diagonal
#print axioms reuse_energy_pairs
#print axioms row_cover_le_bill
#print axioms actual_quarter_energy

end Erdos460.HalfRough
