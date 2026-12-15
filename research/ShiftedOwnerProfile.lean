import OwnerProfile

/-! Equal-difference slot profiles for actual owners at a fixed endpoint.
The donor OwnerProfile module is preserved byte-for-byte from PR184.
This extension adds no analytic premise or endpoint averaging. -/
namespace Erdos460.ShiftedOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

theorem shifted_balance_forward {n b p r i j : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hord : n/r+i ≤ n/p+j) :
    p*r*((n/p+j)-(n/r+i)) + (r*(n%p)+p*r*i) =
      (r-p)*(n-b) + (p*(n%r)+b*(r-p)+p*r*j) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hbal := profile_balance hp hpr hb
  have he : n/p-n/r+j = (n/p+j-(n/r+i))+i := by omega
  have hm := congrArg (fun z : Nat => p*r*z) he
  simp only [Nat.mul_add] at hm
  omega

theorem shifted_balance_reverse {n b p r i j : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hord : n/p+j ≤ n/r+i) :
    r*(n%p)+p*r*i =
      p*r*((n/r+i)-(n/p+j)) + (r-p)*(n-b) +
        (p*(n%r)+b*(r-p)+p*r*j) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hbal := profile_balance hp hpr hb
  have he : n/p-n/r+j+((n/r+i)-(n/p+j)) = i := by omega
  have hm := congrArg (fun z : Nat => p*r*z) he
  simp only [Nat.mul_add] at hm
  omega

/-- Actual late ownership excludes zero determinant for every slot shift. -/
theorem shifted_determinant_ne {n b p r i j : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    r*(n%p)+p*r*i ≠ p*(n%r)+b*(r-p)+p*r*j := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r)
    (by have := hp.1; omega) (by omega) hb
  have heq : p*r*(n/p-n/r)+p*r*j = (r-p)*(n-b)+p*r*i := by omega
  have hd : p ∣ p*r*(n/p-n/r)+p*r*j := by
    simpa only [Nat.mul_assoc] using Nat.dvd_add
      (Nat.dvd_mul_right p (r*(n/p-n/r))) (Nat.dvd_mul_right p (r*j))
  rw [heq] at hd
  have hpi : p ∣ p*r*i := by
    simpa only [Nat.mul_assoc] using Nat.dvd_mul_right p (r*i)
  have hK := Nat.dvd_sub hd hpi
  simp only [Nat.add_sub_cancel] at hK
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hK
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- Two natural gaps represent the signed quotient gap without truncation. -/
theorem common_shifted_modulus_lt {n b p r Q i j : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hgapF : Q ∣ (n/p+j)-(n/r+i))
    (hgapB : Q ∣ (n/r+i)-(n/p+j)) :
    Q < p*r*(max i j+1)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hne := shifted_determinant_ne (i:=i) (j:=j) hp hr hpr hb hfree
  have hA : r*(n%p)+p*r*i < p*r*(max i j+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
    rw [Nat.mul_comm r p] at hh
    have hi := Nat.mul_le_mul_left (p*r) (Nat.le_max_left i j)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB : p*(n%r)+b*(r-p)+p*r*j < p*r*(max i j+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
    have hj := Nat.mul_le_mul_left (p*r) (Nat.le_max_right i j)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  by_cases hlt : Q < p*r*(max i j+1)+b*(r-p)
  · exact hlt
  · have haQ : r*(n%p)+p*r*i < Q := by omega
    have hbQ : p*(n%r)+b*(r-p)+p*r*j < Q := by omega
    have hD := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hM (r-p))
    by_cases hord : n/r+i ≤ n/p+j
    · have hbal := shifted_balance_forward (n:=n) (b:=b) (p:=p) (r:=r) (i:=i) (j:=j)
        hpp (by omega) hb hord
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hgapF (p*r))
      have hm := congrArg (fun z : Nat => z%Q) hbal
      have he : r*(n%p)+p*r*i = p*(n%r)+b*(r-p)+p*r*j := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne he)
    · have hbal := shifted_balance_reverse (n:=n) (b:=b) (p:=p) (r:=r) (i:=i) (j:=j)
        hpp (by omega) hb (by omega)
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hgapB (p*r))
      have hm := congrArg (fun z : Nat => z%Q) hbal
      have he : r*(n%p)+p*r*i = p*(n%r)+b*(r-p)+p*r*j := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne he)

theorem shifted_slot_gaps_dvd {n p r q i j k : Nat}
    (hi : i+k < n/p) (hj : j+k < n/r)
    (hpq : q ∣ cofactor n p (i+k))
    (hrq : q ∣ cofactor n r (j+k)) :
    q ∣ (n/p+j)-(n/r+i) ∧ q ∣ (n/r+i)-(n/p+j) := by
  constructor
  · have hd := Nat.dvd_sub hpq hrq
    have he : cofactor n p (i+k)-cofactor n r (j+k) =
        (n/p+j)-(n/r+i) := by unfold cofactor; omega
    rwa [he] at hd
  · have hd := Nat.dvd_sub hrq hpq
    have he : cofactor n r (j+k)-cofactor n p (i+k) =
        (n/r+i)-(n/p+j) := by unfold cofactor; omega
    rwa [he] at hd

/-- A whole distinct-prime bundle may shift its slots in parallel. -/
theorem same_owner_shifted_product_lt {n b p r i j : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, i+slot q < n/p ∧ j+slot q < n/r ∧
      q ∣ cofactor n p (i+slot q) ∧ q ∣ cofactor n r (j+slot q)) :
    qs.prod < p*r*(max i j+1)+b*(r-p) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hgapF : qs.prod ∣ (n/p+j)-(n/r+i) :=
    prime_product_dvd qs hn hprime (by
      intro q hq
      exact (shifted_slot_gaps_dvd (hslot q hq).1 (hslot q hq).2.1
        (hslot q hq).2.2.1 (hslot q hq).2.2.2).1)
  have hgapB : qs.prod ∣ (n/r+i)-(n/p+j) :=
    prime_product_dvd qs hn hprime (by
      intro q hq
      exact (shifted_slot_gaps_dvd (hslot q hq).1 (hslot q hq).2.1
        (hslot q hq).2.2.1 (hslot q hq).2.2.2).2)
  exact common_shifted_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM hgapF hgapB

theorem same_owner_shifted_power_lt {n b p r i j B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, i+slot q < n/p ∧ j+slot q < n/r ∧
      q ∣ cofactor n p (i+slot q) ∧ q ∣ cofactor n r (j+slot q)) :
    B^qs.length < p*r*(max i j+1)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_shifted_product_lt h hb hp hr hpr hlate qs hn hprime howner slot hslot)

theorem shifted_block_envelope {b p r P J i j : Nat}
    (hp : P < p) (hpP : p ≤ 2*P) (hrP : r ≤ 2*P)
    (hb : b ≤ 2*J*P) (hi : i < J) (hj : j < J) :
    p*r*(max i j+1)+b*(r-p) ≤ 6*J*P*P := by
  have hm : max i j+1 ≤ J := by omega
  have hmain := Nat.mul_le_mul (Nat.mul_le_mul hpP hrP) hm
  have hbr := Nat.mul_le_mul hb (show r-p ≤ P by omega)
  have hfour : (2*P)*(2*P) = 4*(P*P) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm P 2 P]
    omega
  rw [hfour, Nat.mul_assoc 4 (P*P) J, Nat.mul_comm (P*P) J] at hmain
  simp only [Nat.mul_assoc] at hmain hbr ⊢
  omega

theorem same_owner_shifted_block_power_lt {n b p r i j B P J : Nat}
    {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hPp : P < p) (hpP : p ≤ 2*P) (hrP : r ≤ 2*P)
    (hbP : b ≤ 2*J*P) (hi : i < J) (hj : j < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, i+slot q < n/p ∧ j+slot q < n/r ∧
      q ∣ cofactor n p (i+slot q) ∧ q ∣ cofactor n r (j+slot q)) :
    B^qs.length < 6*J*P*P :=
  Nat.lt_of_lt_of_le
    (same_owner_shifted_power_lt h hb hp hr hpr hlate qs hn hprime howner hlarge slot hslot)
    (shifted_block_envelope hPp hpP hrP hbP hi hj)

/-- Two different actual slots with the same nonzero shift. -/
theorem nonzero_shift_control :
    2 ∣ 61/11-1 ∧ 2 ∣ 61/13 ∧
    3 ∣ 61/11-2 ∧ 3 ∣ 61/13-1 ∧
    ([2,3] : List Nat).prod = 6 ∧ 6 < 11*13*2+2 := by decide

/-- Mixed shifts do not inherit the zero-shift envelope. -/
theorem mixed_shift_falsifier :
    ([2,3,7,11] : List Nat).prod = 462 ∧
    13*17+(17-13) = 225 ∧ 225 < (462 : Nat) := by decide

/-- Removing late ownership permits zero determinant. -/
theorem lateness_falsifier :
    3*(43%2) = 2*(43%3)+(3-2) ∧ 2 ∣ 43-1 := by decide

/-- Even the length-J envelope cannot pool different shift classes. -/
theorem mixed_shift_block_falsifier :
    ([2,3,5,7,11] : List Nat).prod = 2310 ∧
    4*13*17+(17-13) = 888 ∧ 888 < (2310 : Nat) := by decide

#print axioms shifted_balance_forward
#print axioms shifted_balance_reverse
#print axioms shifted_determinant_ne
#print axioms common_shifted_modulus_lt
#print axioms shifted_slot_gaps_dvd
#print axioms same_owner_shifted_product_lt
#print axioms same_owner_shifted_power_lt
#print axioms shifted_block_envelope
#print axioms same_owner_shifted_block_power_lt
#print axioms nonzero_shift_control
#print axioms mixed_shift_falsifier
#print axioms lateness_falsifier
#print axioms mixed_shift_block_falsifier
end Erdos460.ShiftedOwnerProfile
