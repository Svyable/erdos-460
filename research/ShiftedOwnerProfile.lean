import OwnerProfile

/-! Fixed translations of same-owner slot profiles at one endpoint.
The arithmetic statements require coprime strides, not primality.
Both orientations of the quotient difference are kept explicitly.
No aggregate weighted owner-excess estimate is asserted. -/
namespace Erdos460.ShiftedOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

/-- The forward balanced determinant, with its natural-subtraction
    hypothesis exposed. -/
theorem shifted_balance {n b p r s t : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) (hs : s ≤ n/p-n/r+t) :
    p*r*(n/p-n/r+t-s) + (r*(n%p)+p*r*s) =
      (r-p)*(n-b) + (p*(n%r)+b*(r-p)+p*r*t) := by
  have hbase := profile_balance (p:=p) (r:=r) hp hpr hb
  have hx := congrArg (fun z : Nat => p*r*z)
    (show n/p-n/r+t-s+s = n/p-n/r+t by omega)
  simp only [Nat.mul_add] at hx
  omega

/-- The complementary orientation prevents silently treating a
    negative quotient difference as zero. -/
theorem reverse_shifted_balance {n b p r s t : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) (hs : n/p-n/r+t ≤ s) :
    (p*r*(s-(n/p-n/r+t)) + (r-p)*(n-b)) +
      (p*(n%r)+b*(r-p)+p*r*t) = r*(n%p)+p*r*s := by
  have hbase := profile_balance (p:=p) (r:=r) hp hpr hb
  have hx := congrArg (fun z : Nat => p*r*z)
    (show s-(n/p-n/r+t)+(n/p-n/r+t) = s by omega)
  simp only [Nat.mul_add] at hx
  omega

/-- Vanishing would force the unowned stride to divide the owner's
    mark. Only coprimality of the two strides is used. -/
theorem shifted_determinant_ne {n b p r s t : Nat}
    (hp : 0 < p) (hpr : p < r) (hb : b ≤ n)
    (hcop : Nat.Coprime p r) (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p)+p*r*t ≠ r*(n%p)+p*r*s := by
  intro he
  have hbase := profile_balance (p:=p) (r:=r) hp (by omega) hb
  have heq : p*r*(n/p-n/r+t) = (r-p)*(n-b)+p*r*s := by
    rw [Nat.mul_add]
    omega
  have hleft : p ∣ p*r*(n/p-n/r+t) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hright : p ∣ p*r*s := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  rw [heq] at hleft
  have hd := Nat.dvd_sub hleft hright
  rw [show (r-p)*(n-b)+p*r*s-p*r*s = (r-p)*(n-b) by omega] at hd
  have hadd := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hadd
  exact hfree (hcop.dvd_of_dvd_mul_left hadd)

/-- Both nonnegative sides of the translated determinant are strictly
    below one uniform envelope. -/
theorem shifted_envelope_bounds {n b p r s t : Nat}
    (hp : 0 < p) (hr : 0 < r) :
    p*(n%r)+b*(r-p)+p*r*t < p*r*(max s t+1)+b*(r-p) ∧
      r*(n%p)+p*r*s < p*r*(max s t+1)+b*(r-p) := by
  have hremr := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hr) hp
  have hremp := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hp) hr
  rw [Nat.mul_comm r p] at hremp
  have ht := Nat.mul_le_mul_left (p*r) (Nat.le_max_right s t)
  have hs := Nat.mul_le_mul_left (p*r) (Nat.le_max_left s t)
  have henv : p*r*(max s t+1) = p*r*(max s t)+p*r := by
    rw [Nat.mul_add,Nat.mul_one]
  rw [henv]
  omega

/-- A common modulus cannot exceed the translated determinant envelope.
    Requiring divisibility of both truncated differences is equivalent
    to divisibility of the absolute quotient difference. -/
theorem common_translated_modulus_lt {n b p r s t Q : Nat}
    (hp : 0 < p) (hpr : p < r) (hb : b ≤ n)
    (hcop : Nat.Coprime p r) (hfree : ¬ p ∣ n-b)
    (hM : Q ∣ n-b)
    (hforward : Q ∣ n/p-n/r+t-s)
    (hreverse : Q ∣ s-(n/p-n/r+t)) :
    Q < p*r*(max s t+1)+b*(r-p) := by
  have hr : 0 < r := by omega
  have hne := shifted_determinant_ne (s:=s) (t:=t) hp hpr hb hcop hfree
  obtain ⟨hA,hB⟩ := shifted_envelope_bounds (n:=n) (b:=b) (s:=s) (t:=t) hp hr
  by_cases hlt : Q < p*r*(max s t+1)+b*(r-p)
  · exact hlt
  · have haQ : p*(n%r)+b*(r-p)+p*r*t < Q := by omega
    have hbQ : r*(n%p)+p*r*s < Q := by omega
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    by_cases hshift : s ≤ n/p-n/r+t
    · have hbal := shifted_balance hp (by omega : p ≤ r) hb hshift
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hforward (p*r))
      have hm := congrArg (fun x : Nat => x%Q) hbal
      have he : r*(n%p)+p*r*s = p*(n%r)+b*(r-p)+p*r*t := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne he.symm)
    · have hbal := reverse_shifted_balance hp (by omega : p ≤ r) hb
        (by omega : n/p-n/r+t ≤ s)
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hreverse (p*r))
      have hm := congrArg (fun x : Nat => x%Q) hbal
      have he : p*(n%r)+b*(r-p)+p*r*t = r*(n%p)+p*r*s := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_mod,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne he)

/-- Two translated positive cofactors give both oriented divisibilities,
    even when their relative sizes reverse. -/
theorem translated_slot_gaps_dvd {n p r q j s t : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hjp : j+s < n/p) (hjr : j+t < n/r)
    (hpq : q ∣ cofactor n p (j+s)) (hrq : q ∣ cofactor n r (j+t)) :
    q ∣ n/p-n/r+t-s ∧ q ∣ s-(n/p-n/r+t) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hf := Nat.dvd_sub hpq hrq
  have hr := Nat.dvd_sub hrq hpq
  have hef : cofactor n p (j+s)-cofactor n r (j+t) = n/p-n/r+t-s := by
    unfold cofactor
    omega
  have her : cofactor n r (j+t)-cofactor n p (j+s) = s-(n/p-n/r+t) := by
    unfold cofactor
    omega
  rw [hef] at hf
  rw [her] at hr
  exact ⟨hf,hr⟩

/-- Distinct labels with a common owner and one fixed slot translation
    inherit the common-modulus restriction. The slot function may vary
    across labels; the translation s-t is fixed across the list. -/
theorem same_owner_translated_product_lt {n b p r s t : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q+s < n/p ∧ slot q+t < n/r ∧
      q ∣ cofactor n p (slot q+s) ∧ q ∣ cofactor n r (slot q+t)) :
    qs.prod < p*r*(max s t+1)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hgap : ∀ q ∈ qs, q ∣ n/p-n/r+t-s ∧ q ∣ s-(n/p-n/r+t) := by
    intro q hq
    obtain ⟨hjp,hjr,hpq,hrq⟩ := hslot q hq
    exact translated_slot_gaps_dvd hpp (by omega) hjp hjr hpq hrq
  exact common_translated_modulus_lt hpp hpr (by have := hb.1; omega)
    (prime_coprime_distinct hp hr (by omega)) (late_not_owner_dvd h hb hp hlate) hM
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).1))
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).2))

/-- Power form for labels bounded below; this is a fixed-translation
    bound, not an aggregate bound on all assignments to an owner. -/
theorem same_owner_translated_power_lt {n b p r s t B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slot : Nat → Nat)
    (hslot : ∀ q ∈ qs, slot q+s < n/p ∧ slot q+t < n/r ∧
      q ∣ cofactor n p (slot q+s) ∧ q ∣ cofactor n r (slot q+t)) :
    B^qs.length < p*r*(max s t+1)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_translated_product_lt h hb hp hr hpr hlate qs hn hprime howner slot hslot)

/-- A nonzero translation with two shared distinct labels. Actual
    acquisition-history checks for this fixture are in the replay. -/
theorem translated_two_label_control :
    Nat.gcd (287-1) (287/17-287/19-1) = 286 ∧
      ([11,13] : List Nat).prod = 143 ∧
      11 ∣ (287/17-5) ∧ 11 ∣ (287/19-4) ∧
      13 ∣ (287/17-3) ∧ 13 ∣ (287/19-2) ∧
      143 < 17*19*(1+1)+(19-17) := by decide

/-- The reverse difference is not discarded when the translation is
    larger than the unshifted quotient gap. -/
theorem reversed_gap_control :
    Nat.gcd (463-1) (9-(463/13-463/17)) = 1 ∧
      463/13-463/17-9 = 0 ∧
      13*17*((463/13-463/17)-9)+(17*(463%13)+13*17*9) ≠
        (17-13)*(463-1)+(13*(463%17)+1*(17-13)) := by decide

theorem translated_lateness_boundary :
    Nat.gcd (43-1) (43/2-43/3) = 7 ∧
      2*3*(max 0 0+1)+1*(3-2) = 7 ∧ 2 ∣ 43-1 := by decide

/-- The arithmetic generalization really needs coprime strides. -/
theorem noncoprime_boundary :
    ¬ Nat.Coprime 6 10 ∧ ¬ 6 ∣ 1516-1 ∧
      Nat.gcd (1516-1) (1516/6-1516/10) = 101 ∧
      6*10+1*(10-6) = 64 ∧
      6*(1516%10)+1*(10-6) = 10*(1516%6) := by decide

/-- Different translations cannot be pooled into the zero-shift bound. -/
theorem mixed_translation_boundary :
    ([11,13] : List Nat).prod = 143 ∧
      143 > 5*17+1*(17-5) ∧
      11 ∣ (287/5-2) ∧ 11 ∣ (287/17-5) ∧
      13 ∣ (287/5-5) ∧ 13 ∣ (287/17-3) := by decide

#print axioms shifted_balance
#print axioms reverse_shifted_balance
#print axioms shifted_determinant_ne
#print axioms shifted_envelope_bounds
#print axioms common_translated_modulus_lt
#print axioms translated_slot_gaps_dvd
#print axioms same_owner_translated_product_lt
#print axioms same_owner_translated_power_lt
#print axioms translated_two_label_control
#print axioms reversed_gap_control
#print axioms translated_lateness_boundary
#print axioms noncoprime_boundary
#print axioms mixed_translation_boundary
end Erdos460.ShiftedOwnerProfile
