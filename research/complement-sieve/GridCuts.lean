import ComplementSieve

set_option warningAsError true

namespace Erdos460.ComplementSieve
open Erdos460.Acquisition Erdos460.WeightedHall
open Finset

/-- The definitions are the exact arithmetic coordinates of PR #170,
not a new notion of a hit. -/
def hit (n p j : ℕ) := n % p + j*p
def cofactor (n p j : ℕ) := n/p-j

theorem hit_factor {n p j : ℕ} (hj : j < n/p) :
    n-hit n p j = p*cofactor n p j := by
  unfold hit cofactor
  rw [Nat.mul_sub, Nat.mul_comm p j]
  have h := Nat.mod_add_div n p
  have hh := Nat.mul_le_mul_left p (Nat.le_of_lt hj)
  rw [Nat.mul_comm p j] at hh
  omega

theorem hit_lt {n p j : ℕ} (hp : Acquisition.Prime p) (hj : j < n/p) :
    hit n p j < n := by
  have hpos : 0 < p * cofactor n p j :=
    Nat.mul_pos (by have := hp.1; omega) (by unfold cofactor; omega)
  have he := hit_factor hj
  omega

/-- An exact prefix grid, chosen without reference to any allocation.
Rows in the same grid window use the same acquisition cutoff. -/
def gridStart (Z a : ℕ) : ℕ := (Z+1)*(a/(Z+1))

theorem grid_distance (Z a : ℕ) :
    gridStart Z a ≤ a ∧ a-gridStart Z a ≤ Z := by
  have he := Nat.mod_add_div a (Z+1)
  have hm := Nat.mod_lt a (by omega : 0 < Z+1)
  unfold gridStart
  omega

/-- Literal existing high-band edge predicate, expressed in cofactor coordinates. -/
def SlotLegal (n Z R : ℕ) (tau : ℕ → ℕ) (p j q : ℕ) : Prop :=
  Acquisition.Prime q ∧ q ≠ p ∧ q ∣ cofactor n p j ∧ Z < q ∧
    0 < tau q ∧ tau q < hit n p j ∧ R*q < p

noncomputable def slotNeighborhood (n : ℕ) (tau : ℕ → ℕ)
    (Z R p j : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b =>
    ∃ q, SlotLegal n Z R tau p j q ∧ tau q = b.val

theorem slot_neighborhood_eq {n Z R p j : ℕ} {tau : ℕ → ℕ}
    (hp : Acquisition.Prime p) (hj : j < n/p) :
    slotNeighborhood n tau Z R p j =
      maskedNeighborhood n tau (hit n p j) (highMask Z R p) := by
  classical
  ext b
  rw [high_neighborhood_iff hp (hit_factor hj)]
  simp [slotNeighborhood, SlotLegal, and_assoc]

/-- This mass uses the actual original cofactor and the actual owner
ledger, frozen at the left grid endpoint. Row labels remain distinct. -/
noncomputable def slotSiftMass {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) (n : ℕ) (tau : ℕ → ℕ) (Z R : ℕ)
    (p j : I → ℕ) (B : Finset (Fin n)) (w : I → M) : M := by
  classical
  exact ∑ i ∈ rows, if Nat.Coprime (cofactor n (p i) (j i))
    (labelProduct n tau 0 (gridStart Z (hit n (p i) (j i)))
      (highMask Z R (p i)) (outside B)) then w i else 0

theorem slotSiftMass_eq {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) (n : ℕ) (tau : ℕ → ℕ) (Z R : ℕ)
    (p j : I → ℕ) (B : Finset (Fin n)) (w : I → M)
    (hp : ∀ i ∈ rows, Acquisition.Prime (p i))
    (hj : ∀ i ∈ rows, j i < n/p i) :
    siftMass rows n tau (fun i => hit n (p i) (j i))
      (fun i => gridStart Z (hit n (p i) (j i)))
      (fun i => highMask Z R (p i)) (outside B) w =
      slotSiftMass rows n tau Z R p j B w := by
  unfold siftMass slotSiftMass
  apply Finset.sum_congr rfl
  intro i hi
  exact if_congr (high_sift_cofactor (hp i hi) (hit_factor (hj i hi))) rfl rfl

/-- Every high-band trapped-row mass is exactly a frozen cofactor sieve.
No supply, delay, parity, primorial or independence assertion is assumed. -/
theorem slot_trapped_mass_eq {I : Type*} {M : Type*} [AddCommMonoid M]
    (rows : Finset I) {n : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau)
    (Z R : ℕ) (p j : I → ℕ) (B : Finset (Fin n)) (w : I → M)
    (hp : ∀ i ∈ rows, Acquisition.Prime (p i))
    (hj : ∀ i ∈ rows, j i < n/p i) :
    (∑ i ∈ rows.filter (fun i => slotNeighborhood n tau Z R (p i) (j i) ⊆ B), w i) =
      slotSiftMass rows n tau Z R p j B w := by
  classical
  rw [← slotSiftMass_eq rows n tau Z R p j B w hp hj,
      ← trapped_mass_eq_frozen_sift rows h _ _ _ B w
        (fun i hi => hit_lt (hp i hi) (hj i hi))
        (fun i _ => (grid_distance Z (hit n (p i) (j i))).1)
        (fun i _ q _ hallow _ => lt_of_le_of_lt
          (grid_distance Z (hit n (p i) (j i))).2 hallow.2.1)]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [slot_neighborhood_eq (hp i hi) (hj i hi)]

/-- Direct bridge to the original (p,j)-row Hall gate:
the optimum is controlled by genuine cofactor sieve cuts, with one
global owner capacity even across different grid windows. -/
theorem slotAllocation_iff_gridCuts {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau)
    (Z R : ℕ) (p j : I → ℕ) (d : I → ℕ) (c : Fin n → ℕ) (E : ℕ)
    (hp : ∀ i, Acquisition.Prime (p i))
    (hj : ∀ i, j i < n/p i)
    (hN : ∀ i, 0 < d i → (slotNeighborhood n tau Z R (p i) (j i)).Nonempty) :
    FullAllocation (fun i => slotNeighborhood n tau Z R (p i) (j i)) d c E ↔
      ∀ B : Finset (Fin n),
        slotSiftMass Finset.univ n tau Z R p j B d ≤ (∑ b ∈ B, c b) + E := by
  rw [fullAllocation_iff_trappedMaximumDeficit_le _ _ _ _ hN,
      ← trappedCondition_iff_trappedMaximumDeficit_le]
  unfold TrappedCondition trappedRows
  have he (B : Finset (Fin n)) :=
    slot_trapped_mass_eq (Finset.univ : Finset I) h Z R p j B d
      (fun i _ => hp i) (fun i _ => hj i)
  simp only [he]

#print axioms hit_factor
#print axioms hit_lt
#print axioms grid_distance
#print axioms slot_neighborhood_eq
#print axioms slotSiftMass_eq
#print axioms slot_trapped_mass_eq
#print axioms slotAllocation_iff_gridCuts
end Erdos460.ComplementSieve

