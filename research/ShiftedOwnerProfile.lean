import OwnerProfile

/-! Fixed slot-difference classes of actual shared owner labels.
The unchanged donor is OwnerProfile.lean from PR #184,
commit 90310ba5d7c5933b4a55b19ce65422b48b4917cb.
The new statements are finite restrictions at one endpoint.
They do not assert a bound for aggregate weighted owner load. -/
namespace Erdos460.ShiftedOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

/-- Adding multiples of p*r cannot make the owner determinant vanish
while p is still absent from this selected owner's mark. -/
theorem shifted_determinant_ne {n b p r u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p)+p*r*v ≠ r*(n%p)+p*r*u := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r)
    (by have := hp.1; omega) (by omega) hb
  have heq : p*r*(n/p-n/r)+p*r*v = (r-p)*(n-b)+p*r*u := by omega
  have hpg : p ∣ p*r*(n/p-n/r) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hpu : p ∣ p*r*u := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hpv : p ∣ p*r*v := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hs : p ∣ (r-p)*(n-b)+p*r*u := by
    rw [← heq]
    exact Nat.dvd_add hpg hpv
  have hd := Nat.dvd_sub hs hpu
  rw [show (r-p)*(n-b)+p*r*u-p*r*u = (r-p)*(n-b) by omega] at hd
  have ht := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul,show p+(r-p)=r by omega] at ht
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left ht)

/-- Both directed natural gaps encode the absolute shifted quotient gap.
One gap is zero, so no ordering or signed-subtraction hypothesis is hidden. -/
theorem shifted_common_modulus_lt {n b p r Q u v : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hM : Q ∣ n-b)
    (hgap : Q ∣ n/p-n/r+v-u) (hback : Q ∣ u-(n/p-n/r+v)) :
    Q < p*r*(max u v+1)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := profile_balance (p:=p) (r:=r) hpp (by omega) hb
  have hne := shifted_determinant_ne (u:=u) (v:=v) hp hr hpr hb hfree
  have hmU := Nat.mul_le_mul_left (p*r) (Nat.le_max_left u v)
  have hmV := Nat.mul_le_mul_left (p*r) (Nat.le_max_right u v)
  have hL : p*(n%r)+b*(r-p)+p*r*v < p*r*(max u v+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hR : r*(n%p)+p*r*u < p*r*(max u v+1)+b*(r-p) := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
    rw [Nat.mul_comm r p] at hh
    rw [Nat.mul_add,Nat.mul_one]
    omega
  by_cases hlt : Q < p*r*(max u v+1)+b*(r-p)
  · exact hlt
  · have hLQ : p*(n%r)+b*(r-p)+p*r*v < Q := by omega
    have hRQ : r*(n%p)+p*r*u < Q := by omega
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    by_cases hu : u ≤ n/p-n/r+v
    · have hprod : p*r*(n/p-n/r+v-u)+p*r*u =
          p*r*(n/p-n/r)+p*r*v := by
        rw [← Nat.mul_add,Nat.sub_add_cancel hu,Nat.mul_add]
      have he : p*r*(n/p-n/r+v-u)+(r*(n%p)+p*r*u) =
          (r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*v) := by omega
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hgap (p*r))
      have hemod := congrArg (fun x : Nat => x%Q) he
      have heq : r*(n%p)+p*r*u = p*(n%r)+b*(r-p)+p*r*v := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt hLQ,Nat.mod_eq_of_lt hRQ] using hemod
      exact False.elim (hne heq.symm)
    · have hur : n/p-n/r+v ≤ u := by omega
      have hprod : p*r*(u-(n/p-n/r+v))+
          (p*r*(n/p-n/r)+p*r*v) = p*r*u := by
        rw [← Nat.mul_add,← Nat.mul_add,Nat.sub_add_cancel hur]
      have he : p*r*(u-(n/p-n/r+v))+
          ((r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*v)) =
          r*(n%p)+p*r*u := by omega
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hback (p*r))
      have hemod := congrArg (fun x : Nat => x%Q) he
      have heq : p*(n%r)+b*(r-p)+p*r*v = r*(n%p)+p*r*u := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt hLQ,Nat.mod_eq_of_lt hRQ] using hemod
      exact False.elim (hne heq)

/-- A common blocker in slots j,k belongs to the directed quotient-gap
class u-v when j+v=k+u. Both cofactors are strictly positive. -/
theorem shifted_slot_gaps_dvd {n p r q j k u v : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hj : j < n/p) (hk : k < n/r)
    (hshift : j+v=k+u)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    q ∣ n/p-n/r+v-u ∧ q ∣ u-(n/p-n/r+v) := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hf := Nat.dvd_sub hpq hrq
  have hb := Nat.dvd_sub hrq hpq
  have hef : cofactor n p j-cofactor n r k = n/p-n/r+v-u := by
    unfold cofactor
    omega
  have heb : cofactor n r k-cofactor n p j = u-(n/p-n/r+v) := by
    unfold cofactor
    omega
  exact ⟨hef ▸ hf,heb ▸ hb⟩

/-- All distinct shared labels of a fixed slot difference form one
modulus, even when their actual slots differ from label to label. -/
theorem same_owner_shifted_product_lt {n b p r u v : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      slotP q+v=slotR q+u ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod < p*r*(max u v+1)+b*(r-p) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hboth : ∀ q ∈ qs, q ∣ n/p-n/r+v-u ∧ q ∣ u-(n/p-n/r+v) := by
    intro q hq
    obtain ⟨hj,hk,hs,hpdiv,hrdiv⟩ := hslot q hq
    exact shifted_slot_gaps_dvd (by have := hp.1; omega) (by omega)
      hj hk hs hpdiv hrdiv
  exact shifted_common_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM
    (prime_product_dvd qs hn hprime (fun q hq => (hboth q hq).1))
    (prime_product_dvd qs hn hprime (fun q hq => (hboth q hq).2))

/-- Power form is exact, with no logarithm or asymptotic assumption. -/
theorem same_owner_shifted_power_lt {n b p r u v B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      slotP q+v=slotR q+u ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    B^qs.length < p*r*(max u v+1)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_shifted_product_lt h hb hp hr hpr hlate qs hn
      hprime howner slotP slotR hslot)

/-- The nonzero shift term is essential even for a single coherent
class, with labels greater than the 17-slot window. The full actual
ledger is checked separately; this kernel control records its arithmetic. -/
theorem nonzero_shift_boundary :
    (19*23 : Nat) ∣ 465-28 ∧
    19 ∣ cofactor 465 13 16 ∧ 19 ∣ cofactor 465 17 8 ∧
    23 ∣ cofactor 465 13 12 ∧ 23 ∣ cofactor 465 17 4 ∧
    13*17+28*(17-13) < 19*23 ∧
    19*23 < 13*17*(8+1)+28*(17-13) := by decide

#print axioms shifted_determinant_ne
#print axioms shifted_common_modulus_lt
#print axioms shifted_slot_gaps_dvd
#print axioms same_owner_shifted_product_lt
#print axioms same_owner_shifted_power_lt
#print axioms nonzero_shift_boundary
end Erdos460.ShiftedOwnerProfile
