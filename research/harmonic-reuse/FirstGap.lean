import JointCharge

namespace Erdos460.JointCharge
open Erdos460.HarmonicReuse

/-- At most one above-square charge fits in [P²,P²+2P).
Even an increase of one in the divisor leaves this interval. -/
theorem second_slot {n P a b p q : Nat} (hP : 5 ≤ P)
    (hp : P ≤ p) (hq : P ≤ q)
    (ha : Hit n p a) (hb : Hit n q b)
    (sa : p*p ≤ a) (sb : q*q ≤ b) (ab : a < b) :
    P*P + 2*P ≤ b := by
  have jump : P*P + 2*P < (P+1)*(P+1) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  by_cases ep : p = P
  · by_cases eq : q = P
    · subst p; subst q
      have := pair_gap hP ha hb ab
      omega
    · have t : P+1 ≤ q := by omega
      have := Nat.mul_le_mul t t
      omega
  · have t : P+1 ≤ p := by omega
    have := Nat.mul_le_mul t t
    omega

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

/-- A single harmonic envelope for the whole composite tail, with
the first slot separated before paying for the remaining offsets. -/
theorem delayed_cap {n P a : Nat} {xs : List Nat} (hP : 5 ≤ P)
    (inc : (a :: xs).Pairwise (· < ·))
    (ok : ∀ b ∈ a :: xs, ∃ p, P ≤ p ∧ Hit n p b ∧ p*p ≤ b) :
    mass (a :: xs) ≤ mass (P*P :: slots 1 (P*P + 2*P) xs.length) := by
  obtain ⟨p,hp,ha,sa⟩ := ok a (by simp)
  obtain ⟨lt,rest⟩ := List.pairwise_cons.mp inc
  have initial : P*P ≤ a := Nat.le_trans (Nat.mul_le_mul hp hp) sa
  have tail : mass xs ≤ mass (slots 1 (P*P+2*P) xs.length) := by
    apply joint_cap (n := n) (by omega) xs rest
    intro b mem
    obtain ⟨q,hq,hb,sb⟩ := ok b (List.mem_cons_of_mem _ mem)
    exact ⟨second_slot hP hp hq ha hb sa sb (lt b mem),q,by omega,hb⟩
  have bound := mono (Nat.mul_pos (by omega) (by omega)) initial
  exact Rat.le_trans (Rat.add_le_add_right.mpr bound) (Rat.add_le_add_left.mpr tail)

example : Hit 90 5 25 ∧ Hit 90 5 35 := by
  constructor <;> refine ⟨by decide,by decide,by decide,by decide,?_⟩ <;>
    intro d hd dvd <;> by_cases h : 5 ≤ d
  all_goals try exact h
  all_goals
    have c : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases c with rfl|rfl|rfl <;> omega

#print axioms second_slot
#print axioms delayed_cap
end Erdos460.JointCharge
