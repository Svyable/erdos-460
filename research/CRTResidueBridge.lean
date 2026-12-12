import Init
namespace Erdos460CRT
/-- Near co-ownership forces the exact small CRT residue, not merely height. -/
theorem near_pair_residue {n a p q K : Nat} (ha : a ≤ n)
    (hp0 : 0 < p) (hq : K < q) (hap : a ≤ K*p)
    (hc : p.Coprime q) (hdp : p ∣ n-a) (hdq : q ∣ n-a) :
    n % (p*q) = a := by
  have hlt : a < p*q := by
    have h := Nat.mul_lt_mul_of_pos_right hq hp0
    rw [Nat.mul_comm q p] at h
    exact Nat.lt_of_le_of_lt hap h
  obtain ⟨t, ht⟩ := hc.mul_dvd_of_dvd_of_dvd hdp hdq
  have hn : n = a + (p*q)*t := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
/-- Exact equivalence: the small residue condition recovers both divisibilities. -/
theorem near_pair_iff {n a p q K : Nat} (ha : a ≤ n)
    (hp0 : 0 < p) (hq : K < q) (hap : a ≤ K*p) (hc : p.Coprime q) :
    (p ∣ n-a ∧ q ∣ n-a) ↔ n % (p*q) = a := by
  constructor
  · rintro ⟨hp, hq'⟩
    exact near_pair_residue ha hp0 hq hap hc hp hq'
  · intro h
    have he := Nat.mod_add_div n (p*q)
    rw [h] at he
    have hs : n-a = (p*q)*(n/(p*q)) := by omega
    rw [hs]
    exact ⟨⟨q*(n/(p*q)), by rw [Nat.mul_assoc]⟩,
      ⟨p*(n/(p*q)), by rw [← Nat.mul_assoc, Nat.mul_comm q p]⟩⟩
#print axioms near_pair_iff
#print axioms near_pair_residue
end Erdos460CRT
