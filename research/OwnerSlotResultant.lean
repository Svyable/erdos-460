import OwnerProfile

/-!
Arbitrary-slot common blockers at one actual Erdos 460 owner.

The equal-slot theorem in OwnerProfile uses one nonzero determinant.
Here all slot differences in a window of J positions are retained. They
give 2*J-1 nonzero factors, whose product is divisible by the product of
the DISTINCT common blocker primes. This does not bound weighted Hall
deficiency or prove pointwise divergence.
-/

namespace Erdos460.OwnerSlotResultant
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

def detLeft (n p r j : Nat) : Nat := p*r*j + r*(n%p)
def detRight (n b p r k : Nat) : Nat := p*r*k + p*(n%r) + b*(r-p)

/-- Absolute value of the signed determinant, expressed in naturals. -/
def detGap (n b p r j k : Nat) : Nat :=
  (detLeft n p r j - detRight n b p r k) +
  (detRight n b p r k - detLeft n p r j)

/-- The determinant cannot vanish at ANY slots if p is not yet owned. -/
theorem slot_determinant_ne {n b p r j k : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) : detLeft n p r j ≠ detRight n b p r k := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r) (by have := hp.1; omega) (by omega) hb
  have hL : p ∣ p*r*j := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hR : p ∣ p*r*k := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hT : p ∣ p*r*(n/p-n/r) := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have he' : p*r*(n/p-n/r) + p*r*k = (r-p)*(n-b) + p*r*j := by
    unfold detLeft detRight at he
    omega
  have hd : p ∣ (r-p)*(n-b) := by
    apply (Nat.dvd_add_iff_left hL).mpr
    rw [← he']
    exact Nat.dvd_add hT hR
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

theorem slot_gap_pos {n b p r j k : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) : 0 < detGap n b p r j k := by
  have h := slot_determinant_ne (j:=j) (k:=k) hp hr hpr hb hfree
  unfold detGap
  omega

/-- Every slot in the two length-J windows has the same small envelope. -/
theorem slot_gap_lt {n b p r j k J : Nat}
    (hp : 0 < p) (hr : 0 < r) (hj : j < J) (hk : k < J) :
    detGap n b p r j k < J*(p*r) + b*(r-p) := by
  have hpr : 0 < p*r := Nat.mul_pos hp hr
  have hsp := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hp) hr
  have hsr := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hr) hp
  rw [Nat.mul_comm r p] at hsp
  have hj' := Nat.mul_le_mul_left (p*r) (show j+1 ≤ J by omega)
  have hk' := Nat.mul_le_mul_left (p*r) (show k+1 ≤ J by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hj' hk'
  rw [Nat.mul_comm (p*r) J] at hj' hk'
  unfold detGap detLeft detRight
  omega

/-- Division-free congruence transport to an absolute natural gap. -/
theorem balanced_gap_dvd {Q u v a b : Nat}
    (hu : Q ∣ u) (hv : Q ∣ v) (he : u+a = v+b) :
    Q ∣ (a-b)+(b-a) := by
  by_cases hab : a ≤ b
  · have hd := Nat.dvd_sub hu hv
    have hz : a-b = 0 := by omega
    have heq : u-v = b-a := by omega
    simpa [hz,heq] using hd
  · have hd := Nat.dvd_sub hv hu
    have hz : b-a = 0 := by omega
    have heq : v-u = a-b := by omega
    simpa [hz,heq] using hd

/-- A blocker dividing the owner mark and both actual cofactors divides
the corresponding small determinant, without equal slot indices. -/
theorem common_blocker_gap_dvd {n b p r q j k : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hj : j ≤ n/p) (hk : k ≤ n/r)
    (howner : q ∣ n-b)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    q ∣ detGap n b p r j k := by
  have hbal := profile_balance (p:=p) (r:=r) hp hpr hb
  have hdiv := Nat.div_le_div_left hpr hp (a:=n)
  have hp' : n/p = (n/p-j)+j := by omega
  have hr' : n/r = (n/r-k)+k := by omega
  have hmul : p*r*(n/p-n/r) + p*r*(n/r) = p*r*(n/p) := by
    rw [← Nat.mul_add, show n/p-n/r+n/r=n/p by omega]
  have hmp := congrArg (fun x : Nat => p*r*x) hp'
  have hmr := congrArg (fun x : Nat => p*r*x) hr'
  simp only [Nat.mul_add] at hmp hmr
  have he : p*r*cofactor n p j + detLeft n p r j =
      ((r-p)*(n-b)+p*r*cofactor n r k) + detRight n b p r k := by
    unfold cofactor detLeft detRight
    omega
  exact balanced_gap_dvd (Nat.dvd_mul_left_of_dvd hpq (p*r))
    (Nat.dvd_add (Nat.dvd_mul_left_of_dvd howner (r-p))
      (Nat.dvd_mul_left_of_dvd hrq (p*r))) he

/-- Adding the same slot index leaves the determinant unchanged. -/
theorem slot_gap_add (n b p r j k t : Nat) :
    detGap n b p r (j+t) (k+t) = detGap n b p r j k := by
  unfold detGap detLeft detRight
  simp only [Nat.mul_add]
  omega

/-- Exactly one factor for each possible signed slot difference. -/
def slotFactors (n b p r J : Nat) : List Nat :=
  (List.range J).map (fun t => detGap n b p r t 0) ++
    (List.range (J-1)).map (fun t => detGap n b p r 0 (t+1))

def slotResultant (n b p r J : Nat) : Nat := (slotFactors n b p r J).prod

theorem slot_factors_length (n b p r J : Nat) :
    (slotFactors n b p r J).length = 2*J-1 := by
  simp only [slotFactors,List.length_append,List.length_map,List.length_range]
  omega

/-- A J by J pair of slots reduces to one of only 2J-1 factors. -/
theorem slot_gap_mem {n b p r j k J : Nat} (hj : j < J) (hk : k < J) :
    detGap n b p r j k ∈ slotFactors n b p r J := by
  unfold slotFactors
  rw [List.mem_append]
  by_cases hkj : k ≤ j
  · left
    refine List.mem_map.mpr ⟨j-k, List.mem_range.mpr (by omega),?_⟩
    have h := slot_gap_add n b p r (j-k) 0 k
    simpa only [Nat.zero_add, show j-k+k=j by omega] using h.symm
  · right
    refine List.mem_map.mpr ⟨k-j-1,List.mem_range.mpr (by omega),?_⟩
    have h := slot_gap_add n b p r 0 (k-j) j
    simpa only [Nat.zero_add, show k-j+j=k by omega,
      show k-j-1+1=k-j by omega] using h.symm

theorem slot_factor_pos {n b p r J x : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hx : x ∈ slotFactors n b p r J) : 0 < x := by
  simp only [slotFactors,List.mem_append,List.mem_map] at hx
  rcases hx with ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩
  · exact slot_gap_pos hp hr hpr hb hfree
  · exact slot_gap_pos hp hr hpr hb hfree

theorem slot_factor_lt {n b p r J x : Nat}
    (hp : 0 < p) (hr : 0 < r)
    (hx : x ∈ slotFactors n b p r J) :
    x < J*(p*r)+b*(r-p) := by
  simp only [slotFactors,List.mem_append,List.mem_map] at hx
  rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
  · have ht' := List.mem_range.mp ht
    exact slot_gap_lt hp hr ht' (by omega)
  · have ht' := List.mem_range.mp ht
    exact slot_gap_lt hp hr (by omega) (by omega)

theorem member_dvd_prod {a : Nat} : ∀ xs : List Nat, a ∈ xs → a ∣ xs.prod
  | [], h => by simp at h
  | x::xs,h => by
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.dvd_mul_right a xs.prod
    · exact Nat.dvd_mul_left_of_dvd (member_dvd_prod xs ht) x

theorem prod_pos (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem prod_le_pow (xs : List Nat) (C : Nat)
    (h : ∀ x ∈ xs, x ≤ C) : xs.prod ≤ C^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul hx ht

theorem prod_lt_pow (xs : List Nat) (C : Nat) (hn : xs ≠ []) (hC : 0 < C)
    (h : ∀ x ∈ xs, x < C) : xs.prod < C^xs.length := by
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons x xs =>
    have ht := prod_le_pow xs C (fun y hy => Nat.le_of_lt (h y (by simp [hy])))
    have hx := h x (by simp)
    have hm := Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (n:=xs.length) hC)
    have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x ht) hm
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using hh

theorem slot_resultant_pos {n b p r J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) : 0 < slotResultant n b p r J :=
  prod_pos _ (fun _ hx => slot_factor_pos hp hr hpr hb hfree hx)

theorem slot_resultant_lt {n b p r J : Nat}
    (hp : 0 < p) (hr : 0 < r) (hJ : 0 < J) :
    slotResultant n b p r J < (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hn : slotFactors n b p r J ≠ [] := by
    intro he
    have hl := slot_factors_length n b p r J
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  have hC : 0 < J*(p*r)+b*(r-p) := by
    have h := Nat.mul_pos hJ (Nat.mul_pos hp hr)
    omega
  have h := prod_lt_pow _ _ hn hC (fun _ hx => slot_factor_lt hp hr hx)
  simpa only [slotResultant,slot_factors_length] using h

/-- All common blockers divide the product over the signed slot window. -/
theorem blocker_dvd_slot_resultant {n b p r q j k J : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hj : j < J) (hk : k < J) (hjn : j ≤ n/p) (hkn : k ≤ n/r)
    (howner : q ∣ n-b)
    (hpq : q ∣ cofactor n p j) (hrq : q ∣ cofactor n r k) :
    q ∣ slotResultant n b p r J :=
  Nat.dvd_trans (common_blocker_gap_dvd hp hpr hb hjn hkn howner hpq hrq)
    (member_dvd_prod _ (slot_gap_mem hj hk))

/-- The arithmetic statement combines DISTINCT blockers but permits
each blocker to use completely different slots on the two targets. -/
theorem common_blocker_product_dvd {n b p r J : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (qs : List Nat) (hn : qs.Nodup) (hprime : ∀ q ∈ qs, Prime q)
    (howner : ∀ q ∈ qs, q ∣ n-b) (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod ∣ slotResultant n b p r J := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hj,hk,hjn,hkn,hpq,hrq⟩ := hslot q hq
  exact blocker_dvd_slot_resultant hp hpr hb hj hk
    (Nat.le_of_lt hjn) (Nat.le_of_lt hkn) (howner q hq) hpq hrq

theorem common_blocker_product_lt {n b p r J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hJ : 0 < J)
    (qs : List Nat) (hn : qs.Nodup) (hprime : ∀ q ∈ qs, Prime q)
    (howner : ∀ q ∈ qs, q ∣ n-b) (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod < (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  exact Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (slot_resultant_pos hp hr hpr hb hfree)
      (common_blocker_product_dvd hpp (by omega) hb qs hn hprime howner left right hslot))
    (slot_resultant_lt hpp hrp hJ)

/-- Complete application to the SAME actual acquisition ledger.
Neither equal slot choices nor blocker-to-owner injectivity is assumed. -/
theorem same_owner_slots_product_dvd {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hpr : p ≤ r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod ∣ slotResultant n b p r J := by
  apply common_blocker_product_dvd (by have := hp.1; omega) hpr
    (by have := hb.1; omega) qs hn hprime ?_ left right hslot
  intro q hq
  have ho := howner q hq
  have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
  rwa [ho] at hi

theorem same_owner_slots_product_lt {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hlate : b < tau p) (hJ : 0 < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod < (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hfree := late_not_owner_dvd h hb hp hlate
  have hd := same_owner_slots_product_dvd h hb hp (by omega) qs hn hprime howner left right hslot
  exact Nat.lt_of_le_of_lt
    (Nat.le_of_dvd (slot_resultant_pos hp hr hpr (by have := hb.1; omega) hfree) hd)
    (slot_resultant_lt (by have := hp.1; omega) (by have := hr.1; omega) hJ)

theorem same_owner_slots_power_lt {n b p r B J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hlate : b < tau p) (hJ : 0 < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    B^qs.length < (J*(p*r)+b*(r-p))^(2*J-1) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_slots_product_lt h hb hp hr hpr hlate hJ qs hn hprime howner left right hslot)

end Erdos460.OwnerSlotResultant
