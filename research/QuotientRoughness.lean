import FarOwnerTariff

/-!
Arithmetic transport for the quotient-roughness improvement of the owner
incidence bound. This file certifies neither an upper sieve nor an
asymptotic estimate. The sieve is a separately named written input.
-/
namespace Erdos460.QuotientRoughness
open Erdos460.Acquisition
open Erdos460.SeedRetirement
open Erdos460.FarOwnerTariff

/-- Every prime factor is strictly larger than the cutoff. -/
def Rough (Z m : Nat) : Prop :=
  ∀ r, Prime r → r ∣ m → Z < r

theorem rough_of_dvd {Z m k : Nat} (hr : Rough Z m) (hkm : k ∣ m) :
    Rough Z k := by
  intro r hp hrk
  exact hr r hp (Nat.dvd_trans hrk hkm)

theorem rough_prime {Z p : Nat} (hp : Prime p) (hpZ : Z < p) :
    Rough Z p := by
  intro r hr hrp
  rcases hp.2 r hrp with he | he
  · have := hr.1
    omega
  · subst r
    exact hpZ

theorem rough_prime_mul {Z p c : Nat} (hp : Prime p) (hpZ : Z < p)
    (hc : Rough Z c) : Rough Z (p*c) := by
  intro r hr hrd
  by_cases he : r = p
  · subst r
    exact hpZ
  · exact hc r hr ((prime_coprime_distinct hr hp he).dvd_of_dvd_mul_left hrd)

/-- Divisibility matters: a truncated quotient by an arbitrary integer
need not preserve roughness. -/
theorem rough_div {Z m q : Nat} (hr : Rough Z m) (hqm : q ∣ m) :
    Rough Z (m/q) := by
  apply rough_of_dvd hr
  exact ⟨q, (Nat.div_mul_cancel hqm).symm⟩

/-- A target prime above the cutoff and a rough cofactor make the
quotient by ANY cofactor divisor rough. No least-factor claim is used. -/
theorem rough_divided_cofactor {Z p c q : Nat}
    (hp : Prime p) (hpZ : Z < p) (hc : Rough Z c) (hqc : q ∣ c) :
    Rough Z ((p*c)/q) :=
  rough_div (rough_prime_mul hp hpZ hc) (Nat.dvd_mul_left_of_dvd hqc p)

/-- The exact quotient used by the interval upper sieve, transported
from an actual slot's cofactor identity. -/
theorem rough_slot_quotient {n p j q Z : Nat}
    (hp : Prime p) (hpZ : Z < p) (hj : j < n/p)
    (hc : Rough Z (cofactor n p j)) (hqc : q ∣ cofactor n p j) :
    Rough Z ((n-hit n p j)/q) := by
  rw [hit_factor hj]
  exact rough_divided_cofactor hp hpZ hc hqc

/-- Distinct positive marks divisible by q have distinct exact quotients.
This is injectivity on the genuine divisibility fiber, not on arbitrary
truncated natural quotients. -/
theorem quotient_offsets_injective {n q d e : Nat}
    (hdn : d < n) (hen : e < n) (hqd : q ∣ n-d) (hqe : q ∣ n-e)
    (he : (n-d)/q = (n-e)/q) : d = e := by
  have hd := Nat.div_mul_cancel hqd
  have hh := Nat.div_mul_cancel hqe
  rw [he, hh] at hd
  omega

/-- The later quotient is positive and lies in the interval
[M-L,M), with M=(n-b)/q and L=(H-b)/q. The owner quotient M itself
is excluded. A short actual suffix still needs an upper-sieve error;
this lemma does not divide its cardinality by a logarithm. -/
theorem owner_quotient_interval {n q b d H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ho : tau q = b)
    (hbd : b < d) (hdH : d ≤ H) (hH : H < n) (hqd : q ∣ n-d) :
    0 < (n-d)/q ∧
      (n-b)/q-(H-b)/q ≤ (n-d)/q ∧ (n-d)/q < (n-b)/q := by
  have hq0 : 0 < q := by have := hq.1; omega
  have hdn : d < n := by omega
  have hqb : q ∣ n-b := by
    rw [← ho]
    exact h.incidence q hq (by omega)
  have hgap := positive_owner_gap h hq ho hbd hdn hqd
  have hsum : (n-d)/q+(d-b)/q = (n-b)/q := by
    apply Nat.eq_of_mul_eq_mul_right hq0
    rw [Nat.add_mul, Nat.div_mul_cancel hqd,
      Nat.div_mul_cancel hgap, Nat.div_mul_cancel hqb]
    omega
  have hkpos : 0 < (d-b)/q :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < d-b) hgap) hq0
  have hkH : (d-b)/q ≤ (H-b)/q :=
    Nat.div_le_div_right (by omega : d-b ≤ H-b) (c := q)
  have hmpos : 0 < (n-d)/q :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n-d) hqd) hq0
  exact ⟨hmpos, by omega, by omega⟩

/-- A noduplicated family of actual owner hits embeds into one positive
quotient interval. Several target primes may share one offset; their
weights must still be aggregated before this map is used. -/
theorem owner_quotient_family {n q b H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ho : tau q = b)
    (hH : H < n) {ds : List Nat} (hn : ds.Nodup)
    (hds : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d) :
    (ds.map (fun d => (n-d)/q)).Nodup ∧
      ∀ m ∈ ds.map (fun d => (n-d)/q),
        0 < m ∧ (n-b)/q-(H-b)/q ≤ m ∧ m < (n-b)/q := by
  constructor
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro d e hd he hne heq
    have hd' := hds d hd
    have he' := hds e he
    exact hne (quotient_offsets_injective (n := n) (q := q)
      (by omega) (by omega) hd'.2.2 he'.2.2 heq)
  · intro m hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hbd, hdH, hqd⟩ := hds d hd
    exact owner_quotient_interval h hq ho hbd hdH hH hqd

private theorem prime_trial {p : Nat} (hp : 1 < p)
    (ht : ∀ d ∈ List.range (p+1), d ∣ p → d = 1 ∨ d = p) : Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  exact ht d (List.mem_range.mpr (by omega)) hd

private theorem prime_two : Prime 2 := prime_trial (by decide) (by decide)
private theorem prime_three : Prime 3 := prime_trial (by decide) (by decide)
private theorem prime_five : Prime 5 := prime_trial (by decide) (by decide)
private theorem prime_seven : Prime 7 := prime_trial (by decide) (by decide)

/-- Repeated cofactor factors are allowed: dividing 5*7^2 by 7 leaves
the 3-rough quotient 35. -/
theorem rough_positive_control : Rough 3 ((5*49)/7) := by
  apply rough_divided_cofactor (Z := 3) (p := 5) (c := 49) (q := 7)
    prime_five (by decide)
  · exact rough_prime_mul (c := 7) prime_seven (by decide)
      (rough_prime prime_seven (by decide))
  · decide

theorem prime_cutoff_is_required :
    Prime 2 ∧ Rough 2 3 ∧ 3 ∣ 3 ∧ ¬ Rough 2 ((2*3)/3) := by
  refine ⟨prime_two, rough_prime prime_three (by decide), by decide, ?_⟩
  intro hr
  have hh := hr 2 prime_two (by decide)
  omega

theorem cofactor_roughness_is_required :
    Prime 5 ∧ 3 < 5 ∧ 7 ∣ 14 ∧
      ¬ Rough 3 14 ∧ ¬ Rough 3 ((5*14)/7) := by
  refine ⟨prime_five, by decide, by decide, ?_, ?_⟩
  · intro hr
    have hh := hr 2 prime_two (by decide)
    omega
  · intro hr
    have hh := hr 2 prime_two (by decide)
    omega

theorem quotient_divisibility_is_required :
    Prime 5 ∧ 3 < 5 ∧ Rough 3 7 ∧ ¬ 11 ∣ 7 ∧
      ¬ Rough 3 ((5*7)/11) := by
  refine ⟨prime_five, by decide, rough_prime prime_seven (by decide),
    by decide, ?_⟩
  intro hr
  have hh := hr 3 prime_three (by decide)
  omega

#print axioms rough_of_dvd
#print axioms rough_prime
#print axioms rough_prime_mul
#print axioms rough_div
#print axioms rough_divided_cofactor
#print axioms rough_slot_quotient
#print axioms quotient_offsets_injective
#print axioms owner_quotient_interval
#print axioms owner_quotient_family
#print axioms rough_positive_control
#print axioms prime_cutoff_is_required
#print axioms cofactor_roughness_is_required
#print axioms quotient_divisibility_is_required

end Erdos460.QuotientRoughness
