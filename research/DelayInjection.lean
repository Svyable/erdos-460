import Init
namespace Erdos460Delay
/-- A distinct coprime blocker cannot recur in fewer than q quotient steps. -/
theorem blocker_spacing {p q r i j : Nat} (hc : q.Coprime p)
    (hij : i < j) (hi : q ∣ r+p*i) (hj : q ∣ r+p*j) : q ≤ j-i := by
  have h := Nat.dvd_sub hj hi
  have he : (r+p*j)-(r+p*i) = p*(j-i) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [he] at h
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.dvd_of_dvd_mul_left h)
/-- Distinct anchor-eligible failed attempts in a short acquisition window
    require distinct blocker primes, provided each is coprime to p. -/
theorem short_window_injective {p r Y : Nat} {f : Nat → Nat}
    (hlarge : ∀ i, i < Y → Y ≤ f i)
    (hc : ∀ i, i < Y → (f i).Coprime p)
    (hd : ∀ i, i < Y → f i ∣ r+p*i) :
    ∀ i j, i < Y → j < Y → f i = f j → i = j := by
  intro i j hi hj he
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hh := blocker_spacing (hc i hi) h (hd i hi) (he ▸ hd j hj)
    have hl := hlarge i hi
    omega
  · exact h
  · have hh := blocker_spacing (hc j hj) h (hd j hj) (he.symm ▸ hd i hi)
    have hl := hlarge j hj
    omega
#print axioms blocker_spacing
#print axioms short_window_injective
end Erdos460Delay
