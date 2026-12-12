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
  have hbal := shifted_balance (p:=p) (r:=r) (u:=u) (v:=v) hpp (by omega) hb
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
        simpa only [Nat.add_mod,hK,hD,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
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
        simpa only [Nat.add_mod,hK,hD,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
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


/-- A common modulus cannot identify two unequal residues lying below E.
Only divisibility of both signed quotient gaps is used. -/
theorem bounded_balance_modulus_lt {Q C T S D A B E : Nat}
    (hbal : C*T+B = D+C*S+A) (hD : Q ∣ D)
    (hplus : Q ∣ T-S) (hminus : Q ∣ S-T)
    (hne : A ≠ B) (hA : A < E) (hB : B < E) : Q < E := by
  by_cases hlt : Q < E
  · exact hlt
  · have haQ : A < Q := by omega
    have hbQ : B < Q := by omega
    have hd := Nat.mod_eq_zero_of_dvd hD
    by_cases horder : S ≤ T
    · have he : C*T = C*S+C*(T-S) := by
        rw [← Nat.mul_add, show S+(T-S)=T by omega]
      rw [he] at hbal
      have heq : C*(T-S)+B = D+A := by omega
      have hk := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hplus C)
      have hm := congrArg (fun z : Nat => z%Q) heq
      have hc : B = A := by
        simpa only [Nat.add_mod,hk,hd,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne hc.symm)
    · have he : C*S = C*T+C*(S-T) := by
        rw [← Nat.mul_add, show T+(S-T)=S by omega]
      rw [he] at hbal
      have heq : C*(S-T)+D+A = B := by omega
      have hk := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hminus C)
      have hm := congrArg (fun z : Nat => z%Q) heq
      have hc : A = B := by
        simpa only [Nat.add_mod,hk,hd,Nat.zero_add,Nat.zero_mod,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne hc)

theorem hit_lt_window {n p j J : Nat} (hp : 0 < p) (hj : j < J) :
    hit n p j < J*p := by
  have hm := Nat.mod_lt n hp
  have hmul := Nat.mul_le_mul_right p (show j+1 ≤ J by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold hit
  omega

/-- Retain the actual remaining row range. The representative slots
must lie after b on BOTH targets; this makes the positive gap bound real. -/
theorem chronological_modulus_lt {n b p r Q j k J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hplus : Q ∣ (n/p+k)-(n/r+j))
    (hminus : Q ∣ (n/r+j)-(n/p+k))
    (hj : j < J) (hk : k < J)
    (hbp : b < hit n p j) (hbr : b < hit n r k) :
    Q < p*(J*r-b) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := shifted_balance (p:=p) (r:=r) (u:=j) (v:=k) hpp (by omega) hb
  have ha1 : p*hit n r k = p*(hit n r k-b)+p*b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : b ≤ hit n r k)]
  have ha2 : p*hit n r k = p*(n%r)+p*r*k := by
    simp only [hit,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]
  have hbrmul := congrArg (fun z : Nat => b*z) (show (r-p)+p=r by omega)
  simp only [Nat.mul_add] at hbrmul
  rw [Nat.mul_comm b p,Nat.mul_comm b r] at hbrmul
  have ha : p*(n%r)+b*(r-p)+p*r*k = p*(hit n r k-b)+r*b := by omega
  have hb1 : r*hit n p j = r*(hit n p j-b)+r*b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : b ≤ hit n p j)]
  have hb2 : r*hit n p j = r*(n%p)+p*r*j := by
    simp only [hit,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]
  have hb' : r*(n%p)+p*r*j = r*(hit n p j-b)+r*b := by omega
  rw [ha,hb'] at hbal
  have hnew : p*r*(n/p+k)+r*(hit n p j-b) =
      (r-p)*(n-b)+p*r*(n/r+j)+p*(hit n r k-b) := by omega
  have hne0 := shifted_determinant_ne (u:=j) (v:=k) hp hr hpr hb hfree
  have hne : p*(hit n r k-b) ≠ r*(hit n p j-b) := by
    intro he
    apply hne0
    omega
  have hdp := hit_lt_window (n:=n) hpp hj
  have hdr := hit_lt_window (n:=n) hrp hk
  have hA : p*(hit n r k-b) < p*(J*r-b) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpp
  have hB0 : r*(hit n p j-b) < r*(J*p-b) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hrp
  have hpb := Nat.mul_le_mul_right b (show p ≤ r by omega)
  have hcross : r*(J*p) = p*(J*r) := by
    simp only [Nat.mul_left_comm,Nat.mul_comm]
  have hs : r*(J*p-b) ≤ p*(J*r-b) := by
    rw [Nat.mul_sub,Nat.mul_sub,hcross]
    omega
  exact bounded_balance_modulus_lt hnew
    (Nat.dvd_mul_left_of_dvd hM (r-p)) hplus hminus hne hA
    (Nat.lt_of_lt_of_le hB0 hs)

theorem same_owner_chronological_product_lt {n b p r j k J : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hj : j < J) (hk : k < J)
    (hrep : j < n/p ∧ k < n/r ∧ b < hit n p j ∧ b < hit n r k)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (jp jr : Nat → Nat)
    (hslot : ∀ q ∈ qs, jp q < n/p ∧ jr q < n/r ∧
      jp q+k = jr q+j ∧ q ∣ cofactor n p (jp q) ∧ q ∣ cofactor n r (jr q)) :
    qs.prod < p*(J*r-b) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hgap : ∀ q ∈ qs, q ∣ (n/p+k)-(n/r+j) ∧
      q ∣ (n/r+j)-(n/p+k) := by
    intro q hq
    obtain ⟨hjp,hkr,hs,hdp,hdr⟩ := hslot q hq
    exact slot_difference_dvd hjp hkr hs hdp hdr
  exact chronological_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).1))
    (prime_product_dvd qs hn hprime (fun q hq => (hgap q hq).2))
    hj hk hrep.2.2.1 hrep.2.2.2

theorem same_owner_chronological_power_lt {n b p r j k J B : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hj : j < J) (hk : k < J)
    (hrep : j < n/p ∧ k < n/r ∧ b < hit n p j ∧ b < hit n r k)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (jp jr : Nat → Nat)
    (hslot : ∀ q ∈ qs, jp q < n/p ∧ jr q < n/r ∧
      jp q+k = jr q+j ∧ q ∣ cofactor n p (jp q) ∧ q ∣ cofactor n r (jr q)) :
    B^qs.length < p*(J*r-b) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_chronological_product_lt h hb hp hr hpr hlate hj hk hrep
      qs hn hprime howner jp jr hslot)

/-- Cofactor divisibility and late targets do not imply earlier ownership. -/
theorem chronology_boundary :
    3 ∣ 110-17 ∧ 3 ∣ cofactor 110 7 0 ∧ 3 ∣ cofactor 110 17 0 ∧
    hit 110 7 0 = 5 ∧ hit 110 17 0 = 8 ∧ 7*(1*17-17) = 0 := by decide

#print axioms chronology_boundary
#print axioms bounded_balance_modulus_lt
#print axioms hit_lt_window
#print axioms chronological_modulus_lt
#print axioms same_owner_chronological_product_lt
#print axioms same_owner_chronological_power_lt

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
