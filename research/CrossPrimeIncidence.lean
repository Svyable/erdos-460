import Init
namespace Erdos460Incidence
/-- Two coprime factors cannot jointly recur within their product. -/
theorem pair_spacing {p q x y : Nat} (hc : p.Coprime q) (hxy : x < y)
    (hpx : p ∣ x) (hpy : p ∣ y) (hqx : q ∣ x) (hqy : q ∣ y) :
    p*q ≤ y-x := by
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
    (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hpy hpx) (Nat.dvd_sub hqy hqx))
/-- A rectangular prime-pair incidence has at most one hit in a short interval. -/
theorem unique_pair_hit {P Q p q x y : Nat} (hc : p.Coprime q)
    (hp : P ≤ p) (hq : Q ≤ q) (hxy : x-y < P*Q) (hyx : y-x < P*Q)
    (hpx : p ∣ x) (hpy : p ∣ y) (hqx : q ∣ x) (hqy : q ∣ y) : x = y := by
  have hm := Nat.mul_le_mul hp hq
  rcases Nat.lt_trichotomy x y with h | h | h
  · have hs := pair_spacing hc h hpx hpy hqx hqy
    omega
  · exact h
  · have hs := pair_spacing hc h hpy hpx hqy hqx
    omega
/-- In a short offset band one owner cannot supply two distinct coprime
    large blockers for the same rejected mark. -/
theorem no_double_owner_hit {Y p q m b : Nat} (hc : p.Coprime q)
    (hp : Y ≤ p) (hq : Y ≤ q) (hmb : m < b) (hgap : b-m < Y*Y)
    (hpm : p ∣ m) (hpb : p ∣ b) (hqm : q ∣ m) (hqb : q ∣ b) : False := by
  have hs := pair_spacing hc hmb hpm hpb hqm hqb
  have hm := Nat.mul_le_mul hp hq
  omega
#print axioms no_double_owner_hit
#print axioms pair_spacing
#print axioms unique_pair_hit
end Erdos460Incidence
