import ShiftedOwnerProfile

/-! Centered determinant envelopes for actual owner profiles.
The parent supplies the signed displacement and divisibility transport.
This module does not estimate total weighted owner excess. -/
namespace Erdos460.CenteredOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement
open Erdos460.OwnerProfile Erdos460.ShiftedOwnerProfile

def center (b p r : Nat) (delta : Int) : Int :=
  ((b*(r-p) : Nat) : Int)-((p*r : Nat) : Int)*delta

def envelope (b p r : Nat) (delta : Int) : Nat :=
  p*r+(center b p r delta).natAbs

/-- Primality is not needed in the arithmetic nonvanishing step. -/
theorem determinant_ne_of_coprime {n b p r : Nat} {delta : Int}
    (hpr : p ≤ r) (hcop : Nat.Coprime p r) (hfree : ¬p ∣ n-b) :
    determinant n b p r delta ≠ 0 := by
  intro he
  have heq : ((p*r : Nat) : Int) * ((n/p-n/r : Nat)-delta) =
      (((r-p)*(n-b) : Nat) : Int) := by
    unfold determinant at he
    omega
  have hpi : (p : Int) ∣ (((r-p)*(n-b) : Nat) : Int) := by
    rw [← heq,Int.natCast_mul,Int.mul_assoc]
    exact ⟨(r : Int)*((n/p-n/r : Nat)-delta),rfl⟩
  have hd : p ∣ (r-p)*(n-b) := Int.ofNat_dvd.mp hpi
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul,show p+(r-p)=r by omega] at hs
  exact hfree (hcop.dvd_of_dvd_mul_left hs)

theorem determinant_eq_center {n b p r : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) (delta : Int) :
    determinant n b p r delta =
      ((p*(n%r) : Nat) : Int)-((r*(n%p) : Nat) : Int)+center b p r delta := by
  rw [determinant_eq hp hpr hb delta]
  unfold center
  simp only [Int.natCast_add]
  omega

/-- Keep the age/displacement cancellation before taking absolute values. -/
theorem determinant_abs_lt_centered {n b p r : Nat} (hp : 0 < p)
    (hpr : p < r) (hb : b ≤ n) (delta : Int) :
    (determinant n b p r delta).natAbs < envelope b p r delta := by
  have hr : 0 < r := by omega
  have hA := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hr) hp
  have hB := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hp) hr
  rw [Nat.mul_comm r p] at hB
  have hlo : -((center b p r delta).natAbs : Int) ≤ center b p r delta := by
    have hh : -(center b p r delta) ≤ ((-(center b p r delta)).natAbs : Int) := Int.le_natAbs
    have hh' := Int.neg_le_neg hh
    simpa only [Int.natAbs_neg,Int.neg_neg] using hh'
  have hhi : center b p r delta ≤ ((center b p r delta).natAbs : Int) := Int.le_natAbs
  rw [determinant_eq_center hp (by omega) hb delta]
  unfold envelope
  omega

theorem centered_modulus_lt {n b p r Q : Nat} {delta : Int}
    (hp : 0 < p) (hpr : p < r) (hb : b ≤ n)
    (hcop : Nat.Coprime p r) (hfree : ¬p ∣ n-b)
    (hM : Q ∣ n-b)
    (hgap : (Q : Int) ∣ ((n/p-n/r : Nat) : Int)-delta) :
    Q < envelope b p r delta := by
  have hd := Int.ofNat_dvd_left.mp (common_dvd_determinant hM hgap)
  have hn : 0 < (determinant n b p r delta).natAbs := by
    have he := determinant_ne_of_coprime (delta:=delta) (by omega) hcop hfree
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd hn hd)
    (determinant_abs_lt_centered hp hpr hb delta)

/-- Exact same-endpoint incidence data for the centered product bound. -/
theorem actual_profile_divisibility {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hpr : p < r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int)=delta) :
    qs.prod ∣ n-b ∧ (qs.prod : Int) ∣ ((n/p-n/r : Nat) : Int)-delta := by
  constructor
  · apply prime_product_dvd qs hn hprime
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi
  · apply prime_product_int_dvd qs hn hprime
    intro q hq
    obtain ⟨hi,hj,hpi,hrj,he⟩ := hslot q hq
    have hd := slots_gap_dvd (by have := hp.1; omega) (by omega) hi hj hpi hrj
    rwa [he] at hd

theorem same_owner_centered_product_lt {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int)=delta) :
    qs.prod < envelope b p r delta := by
  obtain ⟨hM,hgap⟩ := actual_profile_divisibility h hb hp hpr qs hn hprime howner
    slotP slotR delta hslot
  exact centered_modulus_lt (by have := hp.1; omega) hpr (by have := hb.1; omega)
    (prime_coprime_distinct hp hr (by omega)) (late_not_owner_dvd h hb hp hlate) hM hgap

theorem same_owner_centered_power_lt {n b p r B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q=b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int)=delta) :
    B^qs.length < envelope b p r delta :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_centered_product_lt h hb hp hr hpr hlate qs hn hprime howner
      slotP slotR delta hslot)

theorem centered_strict_control :
    center 6 2 3 1 = 0 ∧ envelope 6 2 3 1 = 6 ∧
      (1+1)*(2*3)+6*(3-2)=18 ∧ determinant 7 6 2 3 1 = -1 := by decide

theorem coprime_boundary :
    ¬Nat.Coprime 6 10 ∧ ¬6 ∣ 1516-1 ∧
      determinant 1516 1 6 10 0 = 0 := by decide

#print axioms determinant_ne_of_coprime
#print axioms determinant_eq_center
#print axioms determinant_abs_lt_centered
#print axioms centered_modulus_lt
#print axioms actual_profile_divisibility
#print axioms same_owner_centered_product_lt
#print axioms same_owner_centered_power_lt

#print axioms centered_strict_control

#print axioms coprime_boundary
end Erdos460.CenteredOwnerProfile
