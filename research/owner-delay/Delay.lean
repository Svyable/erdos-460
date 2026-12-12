import Init
namespace OwnerDelay
/-- If a prime divides a later mark, any earlier mark sharing it
has an offset congruent modulo that prime. -/
theorem earlier_gap {n a b p : Nat} (hb : b < a) (ha : a < n)
    (hp : p ∣ n-a) (hq : p ∣ n-b) : p ∣ a-b := by
  have h := Nat.dvd_sub hq hp
  rwa [show n-b-(n-a) = a-b by omega] at h

/-- A candidate is coprime to every earlier accepted mark if every
common nontrivial divisor would either be too large or is unavailable
at earlier offsets. This is a finite acceptance certificate. -/
theorem no_earlier_collision {n a b : Nat} (hb : b < a) (ha : a < n)
    (h : ∀ p : Nat, 2 ≤ p → p ∣ n-a → p ∣ a-b → False) :
    Nat.Coprime (n-a) (n-b) := by
  apply Classical.byContradiction
  intro hc
  let g := Nat.gcd (n-a) (n-b)
  have hg : g ≠ 1 := hc
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  exact h g (by omega) (Nat.gcd_dvd_left _ _)
    (earlier_gap hb ha (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
/-- Earlier eligible offsets cannot collide when every small
nontrivial divisor of the candidate mark contains the delayed prime. -/
theorem delayed_accept {n a b p : Nat} (hb : b < a) (ha : a < n)
    (hsmall : ∀ g : Nat, 2 ≤ g → g ≤ a → g ∣ n-a → p ∣ g)
    (hfree : ¬ p ∣ a-b) : Nat.Coprime (n-a) (n-b) := by
  apply no_earlier_collision hb ha
  intro g hg hga hgap
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) hgap
  exact hfree (Nat.dvd_trans (hsmall g hg (by omega) hga) hgap)
#print axioms delayed_accept
#print axioms earlier_gap
#print axioms no_earlier_collision
end OwnerDelay
