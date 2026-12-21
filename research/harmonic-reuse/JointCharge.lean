import WheelHits

namespace Erdos460.JointCharge
open Erdos460.HarmonicReuse

def Survives (n a : Nat) := ∃ p, 5 ≤ p ∧ Hit n p a

/-- Multiplication by five gives all offsets the same least divisor,
so the two-slot spacing theorem applies even when the owners differ. -/
private theorem liftHit {n a : Nat} (h : Survives n a) : Hit (5*n) 5 (5*a) := by
  obtain ⟨p,hp,an,pa,_,_,least⟩ := h
  have two : ¬ 2 ∣ n-a := fun h => by have := least 2 (by decide) h; omega
  have three : ¬ 3 ∣ n-a := fun h => by have := least 3 (by decide) h; omega
  refine ⟨by omega,by omega,by decide,by omega,?_⟩
  intro d hd dvd
  by_cases ge : 5 ≤ d
  · exact ge
  have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

private theorem mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    1 / (b : Rat) ≤ 1 / (a : Rat) := by
  have pa : (0 : Rat) < (a : Rat) := Rat.natCast_lt_natCast.mpr ha
  have pb : (0 : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le ha hab)
  have hi : 0 < 1 / (a : Rat) := (Rat.lt_div_iff pa).mpr (by rw [Rat.zero_mul]; decide)
  apply Rat.le_of_mul_le_mul_right (c := (b : Rat)) _ pb
  rw [Rat.div_mul_cancel (fun e => by rw [e] at pb; exact ((Rat.lt_iff_le_and_not_ge.mp pb).2) Rat.le_refl)]
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hab) (Rat.le_of_lt hi)
  rw [Rat.div_mul_cancel (fun e => by rw [e] at pa; exact ((Rat.lt_iff_le_and_not_ge.mp pa).2) Rat.le_refl)] at h
  exact h

private theorem cons_le {a b : Nat} {xs ys : List Nat} (ha : 0 < a)
    (hab : a ≤ b) (h : mass xs ≤ mass ys) : mass (b :: xs) ≤ mass (a :: ys) := by
  exact Rat.le_trans (Rat.add_le_add_right.mpr (mono ha hab)) (Rat.add_le_add_left.mpr h)

/-- The spacing budget is shared across all least divisors at one endpoint. -/
theorem joint_cap {n L : Nat} (hL : 0 < L) (xs : List Nat)
    (inc : xs.Pairwise (· < ·)) (ok : ∀ a ∈ xs, L ≤ a ∧ Survives n a) :
    mass xs ≤ mass (slots 1 L xs.length) := by
  match xs with
  | [] => exact Rat.le_refl
  | [a] => exact cons_le (xs := []) (ys := []) hL (ok a (by simp)).1 Rat.le_refl
  | a :: b :: ys =>
    obtain ⟨al,ha⟩ := ok a (by simp)
    have hb := (ok b (by simp)).2
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨second,tail⟩ := List.pairwise_cons.mp rest
    have ab := first b (by simp)
    have gap := pair_gap (by decide : 5 ≤ 5) (liftHit ha) (liftHit hb) (by omega)
    change mass (a :: b :: ys) ≤ mass (L :: (L+2*1) :: slots 1 (L+6*1) ys.length)
    apply cons_le hL al
    apply cons_le (a := L+2*1) (by omega) (by omega)
    apply joint_cap (n := n) (by omega) ys tail
    intro c hc
    have hit := (ok c (by simp [hc])).2
    have bc := second c hc
    have := triple_gap (by decide : 5 ≤ 5) (liftHit ha) (liftHit hb) (liftHit hit) (by omega) (by omega)
    exact ⟨by omega,hit⟩
termination_by xs.length
decreasing_by simp; omega

/-- All above-square composite charges with least divisor at least P
share a single two-per-six envelope. No wheel hypothesis is needed.
The upper cutoff is forced by the composite quotient. -/
theorem composite_cap {n P : Nat} (hP : 5 ≤ P) (xs : List Nat)
    (inc : xs.Pairwise (· < ·))
    (ok : ∀ a ∈ xs, ∃ p, P ≤ p ∧ Hit n p a ∧ p*p ≤ a ∧ p*(p+1) ≤ n-a) :
    mass xs ≤ mass (slots 1 (P*P) xs.length) ∧
    (∀ a ∈ xs, a + P*(P+1) ≤ n) := by
  constructor
  · apply joint_cap (n := n) (Nat.mul_pos (by omega) (by omega)) xs inc
    intro a ha
    obtain ⟨p,ge,h,sq,_⟩ := ok a ha
    exact ⟨Nat.le_trans (Nat.mul_le_mul ge ge) sq,p,by omega,h⟩
  · intro a ha
    obtain ⟨p,ge,h,_,bound⟩ := ok a ha
    have hh : P*(P+1) ≤ p*(p+1) := Nat.mul_le_mul ge (Nat.succ_le_succ ge)
    have := h.1
    omega

#print axioms joint_cap
#print axioms composite_cap
end Erdos460.JointCharge
