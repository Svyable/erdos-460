import Init

namespace OwnerColumn

/-- An accepted owner at offset a blocks every later offset d with
the same residue modulo a divisor p of its mark. -/
theorem progression_block {n a d p : Nat}
    (ha : a < d) (hd : d < n) (hp : 2 ≤ p)
    (hpa : p ∣ n-a) (hgap : p ∣ d-a) :
    ¬ Nat.Coprime (n-a) (n-d) := by
  have hpd : p ∣ n-d := by
    have h := Nat.dvd_sub hpa hgap
    rwa [show n-a-(d-a) = n-d by omega] at h
  intro hc
  have hg := Nat.dvd_gcd hpa hpd
  rw [hc] at hg
  have h := Nat.le_of_dvd (by decide : 0 < 1) hg
  omega

#print axioms progression_block
end OwnerColumn
