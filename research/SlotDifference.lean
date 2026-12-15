import OwnerProfile

namespace Erdos460.SlotDifference
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

theorem shifted_determinant_ne {n b p r : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (u v : Nat) :
    p*(n%r)+b*(r-p)+p*r*u ≠ r*(n%p)+p*r*v := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r)
    (by have := hp.1; omega) (by omega) hb
  have hE : (r-p)*(n-b)+p*r*v = p*r*(n/p-n/r)+p*r*u := by omega
  have hm (k : Nat) : p ∣ p*r*k := by
    simpa only [Nat.mul_assoc] using Nat.dvd_mul_right p (r*k)
  have hd : p ∣ (r-p)*(n-b) := by
    have hsum : p ∣ (r-p)*(n-b)+p*r*v := by
      rw [hE]
      exact Nat.dvd_add (hm _) (hm _)
    have hsub := Nat.dvd_sub hsum (hm v)
    simpa only [Nat.add_sub_cancel_right] using hsub
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

theorem common_modulus_add_lt {n b p r Q h : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hgap : Q ∣ n/p-n/r+h) :
    Q < p*r*(h+1)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := profile_balance (p:=p) (r:=r) hpp (by omega) hb
  have hbal' : p*r*(n/p-n/r+h)+r*(n%p) =
      (r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*h) := by
    rw [Nat.mul_add]
    omega
  have hne := shifted_determinant_ne hp hr hpr hb hfree h 0
  simp only [Nat.mul_zero,Nat.add_zero] at hne
  have hA : p*(n%r)+b*(r-p)+p*r*h < p*r*(h+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hB : r*(n%p) < p*r*(h+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
    rw [Nat.mul_comm r p] at hh
    rw [Nat.mul_add,Nat.mul_one]
    omega
  by_cases hlt : Q < p*r*(h+1)+b*(r-p)
  · exact hlt
  · have haQ : p*(n%r)+b*(r-p)+p*r*h < Q := by omega
    have hbQ : r*(n%p) < Q := by omega
    have hE := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hgap (p*r))
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    have hm := congrArg (fun x : Nat => x%Q) hbal'
    have he : r*(n%p) = p*(n%r)+b*(r-p)+p*r*h := by
      simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
    exact False.elim (hne he.symm)

theorem common_modulus_sub_lt {n b p r Q h : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hgap : if h ≤ n/p-n/r then Q ∣ n/p-n/r-h
      else Q ∣ h-(n/p-n/r)) :
    Q < p*r*(h+1)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  by_cases hhg : h ≤ n/p-n/r
  · have hgap' : Q ∣ n/p-n/r-h := by simpa only [hhg,ite_true] using hgap
    have hbal := profile_balance (p:=p) (r:=r) hpp (by omega) hb
    have hEq : p*r*(n/p-n/r-h)+p*r*h = p*r*(n/p-n/r) := by
      rw [← Nat.mul_add, show n/p-n/r-h+h = n/p-n/r by omega]
    have hbal' : p*r*(n/p-n/r-h)+(r*(n%p)+p*r*h) =
        (r-p)*(n-b)+(p*(n%r)+b*(r-p)) := by omega
    have hne := shifted_determinant_ne hp hr hpr hb hfree 0 h
    simp only [Nat.mul_zero,Nat.add_zero] at hne
    have hA : p*(n%r)+b*(r-p) < p*r*(h+1)+b*(r-p) := by
      have hx := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hB : r*(n%p)+p*r*h < p*r*(h+1)+b*(r-p) := by
      have hx := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
      rw [Nat.mul_comm r p] at hx
      rw [Nat.mul_add,Nat.mul_one]
      omega
    by_cases hlt : Q < p*r*(h+1)+b*(r-p)
    · exact hlt
    · have haQ : p*(n%r)+b*(r-p) < Q := by omega
      have hbQ : r*(n%p)+p*r*h < Q := by omega
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hgap' (p*r))
      have hD := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hM (r-p))
      have hm := congrArg (fun x : Nat => x%Q) hbal'
      have he : r*(n%p)+p*r*h = p*(n%r)+b*(r-p) := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using hm
      exact False.elim (hne he.symm)
  · have hgap' : Q ∣ h-(n/p-n/r) := by simpa only [hhg,ite_false] using hgap
    have hQ := Nat.le_of_dvd (by omega : 0 < h-(n/p-n/r)) hgap'
    have hprpos : 1 ≤ p*r := Nat.mul_pos hpp hrp
    have hprod := Nat.mul_le_mul_right (h+1) hprpos
    simp only [Nat.one_mul] at hprod
    omega

theorem shifted_slot_gap_dvd {n p r q j k h : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (_hj : j < n/p) (hk : k < n/r)
    (hshift : k = j+h)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    q ∣ n/p-n/r+h := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hd := Nat.dvd_sub hpq hrq
  have he : cofactor n p j-cofactor n r k = n/p-n/r+h := by
    unfold cofactor
    omega
  rwa [he] at hd

theorem opposite_slot_gap_dvd {n p r q j k h : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hj : j < n/p) (hk : k < n/r)
    (hshift : j = k+h)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    if h ≤ n/p-n/r then q ∣ n/p-n/r-h
      else q ∣ h-(n/p-n/r) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  split
  next hle =>
    have hd := Nat.dvd_sub hpq hrq
    have he : cofactor n p j-cofactor n r k = n/p-n/r-h := by
      unfold cofactor
      omega
    rwa [he] at hd
  next hlt =>
    have hd := Nat.dvd_sub hrq hpq
    have he : cofactor n r k-cofactor n p j = h-(n/p-n/r) := by
      unfold cofactor
      omega
    rwa [he] at hd

theorem same_owner_slot_difference_product_lt {n b p r h : Nat}
    {tau : Nat → Nat} (g : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < n/p ∧ k q < n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q))
    (hshift : (∀ q ∈ qs, k q = j q+h) ∨ (∀ q ∈ qs, j q = k q+h)) :
    qs.prod < p*r*(h+1)+b*(r-p) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := g.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hfree := late_not_owner_dvd g hb hp hlate
  rcases hshift with hshift | hshift
  · have hgap : qs.prod ∣ n/p-n/r+h := prime_product_dvd qs hn hprime (by
      intro q hq
      exact shifted_slot_gap_dvd (by have := hp.1; omega) (by omega)
        (hslot q hq).1 (hslot q hq).2.1 (hshift q hq)
        (hslot q hq).2.2.1 (hslot q hq).2.2.2)
    exact common_modulus_add_lt hp hr hpr (by have := hb.1; omega) hfree hM hgap
  · apply common_modulus_sub_lt hp hr hpr (by have := hb.1; omega) hfree hM
    by_cases hle : h ≤ n/p-n/r
    · simp only [hle,ite_true]
      apply prime_product_dvd qs hn hprime
      intro q hq
      have hh := opposite_slot_gap_dvd (by have := hp.1; omega) (by omega)
        (hslot q hq).1 (hslot q hq).2.1 (hshift q hq)
        (hslot q hq).2.2.1 (hslot q hq).2.2.2
      simpa only [hle,ite_true] using hh
    · simp only [hle,ite_false]
      apply prime_product_dvd qs hn hprime
      intro q hq
      have hh := opposite_slot_gap_dvd (by have := hp.1; omega) (by omega)
        (hslot q hq).1 (hslot q hq).2.1 (hshift q hq)
        (hslot q hq).2.2.1 (hslot q hq).2.2.2
      simpa only [hle,ite_false] using hh

theorem same_owner_slot_difference_power_lt {n b p r h B : Nat}
    {tau : Nat → Nat} (g : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < n/p ∧ k q < n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q))
    (hshift : (∀ q ∈ qs, k q = j q+h) ∨ (∀ q ∈ qs, j q = k q+h)) :
    B^qs.length < p*r*(h+1)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_slot_difference_product_lt g hb hp hr hpr hlate qs hn
      hprime howner j k hslot hshift)

#print axioms shifted_determinant_ne
#print axioms common_modulus_add_lt
#print axioms common_modulus_sub_lt
#print axioms shifted_slot_gap_dvd
#print axioms opposite_slot_gap_dvd
#print axioms same_owner_slot_difference_product_lt
#print axioms same_owner_slot_difference_power_lt

theorem cross_remainder_ne {M p r x y e f : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hfree : ¬ p ∣ M) (hx : M = p*x+e) (_hy : M = r*y+f) :
    r*e ≠ p*f := by
  intro he
  have hd : p ∣ r*e := by rw [he]; exact Nat.dvd_mul_right _ _
  have hed := (prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hd
  apply hfree
  rw [hx]
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) hed

theorem common_modulus_remainder_lt {M p r Q x y e f : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hfree : ¬ p ∣ M) (hx : M = p*x+e) (hy : M = r*y+f)
    (he : 0 < e) (hf : 0 < f) (hM : Q ∣ M)
    (hgap : if y ≤ x then Q ∣ x-y else Q ∣ y-x) :
    Q < max (r*e) (p*f) := by
  have hne := cross_remainder_ne hp hr hpr hfree hx hy
  have h1 := congrArg (fun z : Nat => r*z) hx
  have h2 := congrArg (fun z : Nat => p*z) hy
  have h3 : r*M = p*M+(r-p)*M := by
    rw [← Nat.add_mul, show p+(r-p)=r by omega]
  simp only [Nat.mul_add] at h1 h2
  have hxp : r*(p*x) = p*r*x := by simp only [Nat.mul_assoc,Nat.mul_left_comm]
  have hyp : p*(r*y) = p*r*y := by simp only [Nat.mul_assoc]
  rw [hxp] at h1
  rw [hyp] at h2
  have hD := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_left_of_dvd hM (r-p))
  have hmod : (r*e)%Q = (p*f)%Q := by
    by_cases hxy : y ≤ x
    · have hg : Q ∣ x-y := by simpa only [hxy,ite_true] using hgap
      have hEq : p*r*(x-y)+p*r*y = p*r*x := by
        rw [← Nat.mul_add, show x-y+y=x by omega]
      have hbal : p*r*(x-y)+r*e = (r-p)*M+p*f := by omega
      have hE := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hg (p*r))
      have hm := congrArg (fun z : Nat => z%Q) hbal
      simpa only [Nat.add_mod,hE,hD,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] using hm
    · have hg : Q ∣ y-x := by simpa only [hxy,ite_false] using hgap
      have hEq : p*r*(y-x)+p*r*x = p*r*y := by
        rw [← Nat.mul_add, show y-x+x=y by omega]
      have hbal : r*e = p*r*(y-x)+(r-p)*M+p*f := by omega
      have hE := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hg (p*r))
      have hm := congrArg (fun z : Nat => z%Q) hbal
      simpa only [Nat.add_mod,hE,hD,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] using hm
  by_cases hlt : Q < max (r*e) (p*f)
  · exact hlt
  · have heQ : r*e < Q ∨ r*e = Q := by omega
    have hfQ : p*f < Q ∨ p*f = Q := by omega
    have hepos : 0<r*e := Nat.mul_pos (by have:=hr.1; omega) he
    have hfpos : 0<p*f := Nat.mul_pos (by have:=hp.1; omega) hf
    rcases heQ with heQ | heQ <;> rcases hfQ with hfQ | hfQ
    · rw [Nat.mod_eq_of_lt heQ,Nat.mod_eq_of_lt hfQ] at hmod
      exact False.elim (hne hmod)
    · rw [hfQ,Nat.mod_self,Nat.mod_eq_of_lt heQ] at hmod
      omega
    · rw [heQ,Nat.mod_self,Nat.mod_eq_of_lt hfQ] at hmod
      omega
    · exact False.elim (hne (heQ.trans hfQ.symm))

theorem hit_lt_window {n p j J : Nat} (hp : 0 < p) (hj : j < J) :
    hit n p j < J*p := by
  have ha := Nat.mod_lt n hp
  have hm := Nat.mul_le_mul_right p (show j+1 ≤ J by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  unfold hit
  omega

theorem common_modulus_window_lt {n b p r Q j k J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hj : j < n/p) (hk : k < n/r) (hjJ : j < J) (hkJ : k < J)
    (hbd : b < hit n p j) (hbe : b < hit n r k)
    (hgap : if cofactor n r k ≤ cofactor n p j then
      Q ∣ cofactor n p j-cofactor n r k
      else Q ∣ cofactor n r k-cofactor n p j) :
    Q+p*b < J*p*r := by
  have hpp : 0<p := by have:=hp.1; omega
  have hrp : 0<r := by have:=hr.1; omega
  have hd := hit_lt_window (n:=n) hpp hjJ
  have he := hit_lt_window (n:=n) hrp hkJ
  have hdn := hit_lt_window (n:=n) hpp hj
  have hen := hit_lt_window (n:=n) hrp hk
  have hpn := Nat.div_mul_le_self n p
  have hrn := Nat.div_mul_le_self n r
  have hx : n-b = p*cofactor n p j+(hit n p j-b) := by
    have h := hit_factor hj
    omega
  have hy : n-b = r*cofactor n r k+(hit n r k-b) := by
    have h := hit_factor hk
    omega
  have hbound := common_modulus_remainder_lt hp hr hpr hfree hx hy
    (by omega : 0<hit n p j-b) (by omega : 0<hit n r k-b) hM hgap
  have hdp : r*(hit n p j-b)+r*b = r*hit n p j := by
    rw [← Nat.mul_add,show hit n p j-b+b=hit n p j by omega]
  have hep : p*(hit n r k-b)+p*b = p*hit n r k := by
    rw [← Nat.mul_add,show hit n r k-b+b=hit n r k by omega]
  have hpb := Nat.mul_le_mul_right b (Nat.le_of_lt hpr)
  have hd' := Nat.mul_lt_mul_of_pos_left hd hrp
  have he' := Nat.mul_lt_mul_of_pos_left he hpp
  have hD : r*(J*p) = J*p*r := by simp only [Nat.mul_comm]
  have hE : p*(J*r) = J*p*r := by simp only [Nat.mul_assoc,Nat.mul_left_comm]
  rw [hD] at hd'
  rw [hE] at he'
  omega

theorem same_owner_difference_window_lt {n b p r J j0 k0 : Nat}
    {tau : Nat → Nat} (g : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < n/p ∧ k q < n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q))
    (hshift : ∀ q ∈ qs, j q+k0 = k q+j0)
    (hj0 : j0 < n/p) (hk0 : k0 < n/r) (hjJ : j0 < J) (hkJ : k0 < J)
    (hbd : b < hit n p j0) (hbe : b < hit n r k0) :
    qs.prod+p*b < J*p*r := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := g.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  apply common_modulus_window_lt hp hr hpr (late_not_owner_dvd g hb hp hlate)
    hM hj0 hk0 hjJ hkJ hbd hbe
  split
  next hle =>
    apply prime_product_dvd qs hn hprime
    intro q hq
    have hs := hslot q hq
    have hd := Nat.dvd_sub hs.2.2.1 hs.2.2.2
    have he : cofactor n p (j q)-cofactor n r (k q) =
        cofactor n p j0-cofactor n r k0 := by
      have ht := hshift q hq
      unfold cofactor at *
      omega
    rwa [he] at hd
  next hlt =>
    apply prime_product_dvd qs hn hprime
    intro q hq
    have hs := hslot q hq
    have hd := Nat.dvd_sub hs.2.2.2 hs.2.2.1
    have he : cofactor n r (k q)-cofactor n p (j q) =
        cofactor n r k0-cofactor n p j0 := by
      have ht := hshift q hq
      unfold cofactor at *
      omega
    rwa [he] at hd

theorem same_owner_difference_window_power_lt {n b p r J j0 k0 B : Nat}
    {tau : Nat → Nat} (g : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < n/p ∧ k q < n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q))
    (hshift : ∀ q ∈ qs, j q+k0 = k q+j0)
    (hj0 : j0 < n/p) (hk0 : k0 < n/r) (hjJ : j0 < J) (hkJ : k0 < J)
    (hbd : b < hit n p j0) (hbe : b < hit n r k0) :
    B^qs.length+p*b < J*p*r := by
  have h := same_owner_difference_window_lt g hb hp hr hpr hlate qs hn
    hprime howner j k hslot hshift hj0 hk0 hjJ hkJ hbd hbe
  have hpow := power_le_product B qs hlarge
  omega

#print axioms cross_remainder_ne
#print axioms common_modulus_remainder_lt
#print axioms hit_lt_window
#print axioms common_modulus_window_lt
#print axioms same_owner_difference_window_lt
#print axioms same_owner_difference_window_power_lt

end Erdos460.SlotDifference
