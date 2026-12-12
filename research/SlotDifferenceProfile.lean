import OwnerProfile

/-! Common owner profiles with a fixed signed slot difference.
The positive and negative parts u,v avoid truncated signed subtraction.
No analytic supply or owner-excess estimate is assumed or proved. -/
namespace Erdos460.SlotDifferenceProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

theorem shifted_balance {n b p r u v : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) :
    p*r*(n/p+v) + (r*(n%p)+p*r*u) =
      (r-p)*(n-b) + p*r*(n/r+u) +
        (p*(n%r)+b*(r-p)+p*r*v) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hbal := profile_balance hp hpr hb
  have he := congrArg (fun z : Nat => p*r*z)
    (show n/p = n/r+(n/p-n/r) by omega)
  simp only [Nat.mul_add] at he ⊢
  omega

theorem shifted_determinant_ne {n b p r u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p)+p*r*v ≠ r*(n%p)+p*r*u := by
  intro he
  have hbal := shifted_balance (u:=u) (v:=v)
    (by have := hp.1; omega : 0 < p) (by omega : p ≤ r) hb
  have heq : p*r*(n/p+v) = (r-p)*(n-b)+p*r*(n/r+u) := by omega
  have hL : p ∣ p*r*(n/p+v) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hR : p ∣ p*r*(n/r+u) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hd := Nat.dvd_sub hL hR
  rw [heq, Nat.add_sub_cancel] at hd
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- Both truncated differences are supplied; one is zero, so neither sign
requires an unjustified ordering of the shifted quotients. -/
theorem common_shifted_modulus_lt {n b p r Q u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hplus : Q ∣ (n/p+v)-(n/r+u))
    (hminus : Q ∣ (n/r+u)-(n/p+v)) :
    Q < (1+max u v)*(p*r)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := shifted_balance (u:=u) (v:=v) hpp (by omega) hb
  have hne := shifted_determinant_ne (u:=u) (v:=v) hp hr hpr hb hfree
  have hA0 := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
  have hB0 := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
  rw [Nat.mul_comm r p] at hB0
  have hu := Nat.mul_le_mul_left (p*r) (Nat.le_max_left u v)
  have hv := Nat.mul_le_mul_left (p*r) (Nat.le_max_right u v)
  have hE : (1+max u v)*(p*r)+b*(r-p) =
      p*r+p*r*(max u v)+b*(r-p) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (max u v)]
  have hA : p*(n%r)+b*(r-p)+p*r*v <
      (1+max u v)*(p*r)+b*(r-p) := by rw [hE]; omega
  have hB : r*(n%p)+p*r*u <
      (1+max u v)*(p*r)+b*(r-p) := by rw [hE]; omega
  by_cases hlt : Q < (1+max u v)*(p*r)+b*(r-p)
  · exact hlt
  · have haQ : p*(n%r)+b*(r-p)+p*r*v < Q := by omega
    have hbQ : r*(n%p)+p*r*u < Q := by omega
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    by_cases horder : n/r+u ≤ n/p+v
    · have he : p*r*(n/p+v) =
          p*r*(n/r+u)+p*r*((n/p+v)-(n/r+u)) := by
        rw [← Nat.mul_add, show n/r+u+((n/p+v)-(n/r+u))=n/p+v by omega]
      rw [he] at hbal
      have heq : p*r*((n/p+v)-(n/r+u))+(r*(n%p)+p*r*u) =
          (r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*v) := by omega
      have hK := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hplus (p*r))
      have hm := congrArg (fun z : Nat => z%Q) heq
      have hc : r*(n%p)+p*r*u = p*(n%r)+b*(r-p)+p*r*v := by
        simpa only [Nat.add_mod,hK,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne hc.symm)
    · have he : p*r*(n/r+u) =
          p*r*(n/p+v)+p*r*((n/r+u)-(n/p+v)) := by
        rw [← Nat.mul_add, show n/p+v+((n/r+u)-(n/p+v))=n/r+u by omega]
      rw [he] at hbal
      have heq : p*r*((n/r+u)-(n/p+v))+(r-p)*(n-b)+
          (p*(n%r)+b*(r-p)+p*r*v) = r*(n%p)+p*r*u := by omega
      have hK := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hminus (p*r))
      have hm := congrArg (fun z : Nat => z%Q) heq
      have hc : p*(n%r)+b*(r-p)+p*r*v = r*(n%p)+p*r*u := by
        simpa only [Nat.add_mod,hK,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne hc)

/-- Equal signed slot differences, rather than equal slots, are sufficient.
The relation j+v=k+u represents j-k=u-v without natural truncation. -/
theorem slot_difference_dvd {n p r q j k u v : Nat}
    (hj : j < n/p) (hk : k < n/r) (hshift : j+v = k+u)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    q ∣ (n/p+v)-(n/r+u) ∧ q ∣ (n/r+u)-(n/p+v) := by
  have h1 := Nat.dvd_sub hpq hrq
  have h2 := Nat.dvd_sub hrq hpq
  have he1 : cofactor n p j-cofactor n r k = (n/p+v)-(n/r+u) := by
    unfold cofactor
    omega
  have he2 : cofactor n r k-cofactor n p j = (n/r+u)-(n/p+v) := by
    unfold cofactor
    omega
  exact ⟨he1 ▸ h1, he2 ▸ h2⟩

theorem same_owner_difference_product_lt {n b p r u v : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (jp jr : Nat → Nat)
    (hslot : ∀ q ∈ qs, jp q < n/p ∧ jr q < n/r ∧
      jp q+v = jr q+u ∧ q ∣ cofactor n p (jp q) ∧ q ∣ cofactor n r (jr q)) :
    qs.prod < (1+max u v)*(p*r)+b*(r-p) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hgap : ∀ q ∈ qs, q ∣ (n/p+v)-(n/r+u) ∧
      q ∣ (n/r+u)-(n/p+v) := by
    intro q hq
    obtain ⟨hj,hk,hs,hdp,hdr⟩ := hslot q hq
    exact slot_difference_dvd hj hk hs hdp hdr
  exact common_shifted_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).1))
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).2))

theorem same_owner_difference_power_lt {n b p r u v B : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (jp jr : Nat → Nat)
    (hslot : ∀ q ∈ qs, jp q < n/p ∧ jr q < n/r ∧
      jp q+v = jr q+u ∧ q ∣ cofactor n p (jp q) ∧ q ∣ cofactor n r (jr q)) :
    B^qs.length < (1+max u v)*(p*r)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_difference_product_lt h hb hp hr hpr hlate qs hn hprime howner jp jr hslot)

/-- The old n=463 unequal-profile control splits into four valid shift classes. -/
theorem unequal_slot_control :
    Nat.gcd 462 (35-27) = 2 ∧
    Nat.gcd 462 (35-27-2) = 6 ∧
    Nat.gcd 462 (35+6-27) = 14 ∧
    Nat.gcd 462 (35+3-27) = 11 ∧
    462 > 13*17+1*(17-13) := by decide

#print axioms shifted_balance
#print axioms shifted_determinant_ne
#print axioms common_shifted_modulus_lt
#print axioms slot_difference_dvd
#print axioms same_owner_difference_product_lt
#print axioms same_owner_difference_power_lt
#print axioms unequal_slot_control
end Erdos460.SlotDifferenceProfile
