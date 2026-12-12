/- Finite scaled arithmetic only. No analytic distribution claim. -/
namespace PowerDelay460

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

theorem mass_le_card_mul (cap : Nat) : ∀ xs : List Nat,
    (∀ x ∈ xs, x ≤ cap) → mass xs ≤ xs.length * cap
  | [], _ => by simp [mass]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hs := mass_le_card_mul cap xs (fun y hy => h y (by simp [hy]))
    simp only [mass, List.length_cons, Nat.succ_mul]
    omega

theorem early_fibre_budget (xs : List Nat) (K cap : Nat)
    (hk : xs.length ≤ K) (hc : ∀ x ∈ xs, x ≤ cap) :
    mass xs ≤ K * cap := by
  exact Nat.le_trans (mass_le_card_mul cap xs hc) (Nat.mul_le_mul_right cap hk)

theorem owner_in_proper_band (L p a : Nat) (hp : L ≤ p) (ha : p ≤ a) :
    L ≤ a := by omega

theorem half_excess_of_delay (load cap : Nat) (h : 2 * cap ≤ load) :
    load ≤ 2 * (load-cap) := by omega

theorem coowner_control :
    Nat.gcd (184-9) (184-1) = 1 ∧
    Nat.gcd (184-9) (184-3) = 1 ∧
    Nat.gcd (184-9) (184-5) = 1 ∧
    5 ∣ (184-9) ∧ 7 ∣ (184-9) ∧
    2*35 < 9*(5+7) := by decide

#print axioms mass_le_card_mul
#print axioms early_fibre_budget
#print axioms owner_in_proper_band
#print axioms half_excess_of_delay
#print axioms coowner_control
end PowerDelay460
