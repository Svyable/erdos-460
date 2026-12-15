import OwnerProfile

/-! Arbitrary signed slot displacement in the actual-owner determinant.
This core was locally compiled with Lean 4.36.0 and warnings as errors.
The same-endpoint weighted Hall deficit is not bounded by this module. -/
namespace Erdos460.ShiftedOwnerProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

def determinant (n b p r : Nat) (h : Int) : Int :=
  (p*r : Nat) * ((n/p-n/r : Nat) - h) - ((r-p)*(n-b) : Nat)

/-- Vanishing at any integral displacement would put p in the owner mark. -/
theorem determinant_ne {n b p r : Nat} {h : Int}
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hfree : ¬p ∣ n-b) : determinant n b p r h ≠ 0 := by
  intro he
  have heq : ((p*r : Nat) : Int) * ((n/p-n/r : Nat) - h) =
      (((r-p)*(n-b) : Nat) : Int) := by
    unfold determinant at he
    omega
  have hpi : (p : Int) ∣ (((r-p)*(n-b) : Nat) : Int) := by
    rw [← heq, Int.natCast_mul, Int.mul_assoc]
    exact ⟨(r : Int) * ((n/p-n/r : Nat) - h), rfl⟩
  have hd : p ∣ (r-p)*(n-b) := Int.ofNat_dvd.mp hpi
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- Exact signed version of the quotient/remainder balance. -/
theorem determinant_eq {n b p r : Nat} (hp : 0 < p)
    (hpr : p ≤ r) (hb : b ≤ n) (h : Int) :
    determinant n b p r h =
      ((p*(n%r)+b*(r-p) : Nat) : Int) - ((r*(n%p) : Nat) : Int) -
        ((p*r : Nat) : Int)*h := by
  have hbal := profile_balance hp hpr hb
  have hi := congrArg (fun x : Nat => (x : Int)) hbal
  simp only [Int.natCast_add, Int.natCast_mul] at hi
  unfold determinant
  simp only [Int.natCast_mul, Int.mul_sub]
  omega

/-- Displacement costs its absolute size, not both slot indices separately. -/
theorem determinant_abs_lt {n b p r : Nat} (hp : 0 < p)
    (hpr : p < r) (hb : b ≤ n) (h : Int) :
    (determinant n b p r h).natAbs <
      (h.natAbs+1)*(p*r)+b*(r-p) := by
  have hr : 0 < r := by omega
  have hA : p*(n%r)+b*(r-p) < p*r+b*(r-p) := by
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hr) hp
    omega
  have hB : r*(n%p) < p*r := by
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hp) hr
    simpa only [Nat.mul_comm r p] using hm
  have hlo : -(h.natAbs : Int) ≤ h := by
    have hh : -h ≤ ((-h).natAbs : Int) := Int.le_natAbs
    have hh' := Int.neg_le_neg hh
    simpa only [Int.natAbs_neg, Int.neg_neg] using hh'
  have hhi : h ≤ (h.natAbs : Int) := Int.le_natAbs
  have hc : (0 : Int) ≤ ((p*r : Nat) : Int) := Int.natCast_nonneg _
  have hmullo := Int.mul_le_mul_of_nonneg_left hlo hc
  have hmulhi := Int.mul_le_mul_of_nonneg_left hhi hc
  rw [determinant_eq hp (by omega) hb h]
  rw [Int.mul_neg] at hmullo
  have hmul : ((p*r : Nat) : Int) * (h.natAbs : Int) =
      ((h.natAbs*(p*r) : Nat) : Int) := by
    simp only [Int.natCast_mul]
    ac_rfl
  rw [hmul] at hmullo hmulhi
  have hE : (h.natAbs+1)*(p*r)+b*(r-p) =
      h.natAbs*(p*r)+(p*r+b*(r-p)) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [hE]
  omega

/-- Negative shifted gaps and zero shifted gaps are both allowed. -/
theorem common_dvd_determinant {n b p r Q : Nat} {h : Int}
    (hM : Q ∣ n-b)
    (hgap : (Q : Int) ∣ ((n/p-n/r : Nat) : Int)-h) :
    (Q : Int) ∣ determinant n b p r h := by
  unfold determinant
  apply Int.dvd_sub
  · obtain ⟨c,hc⟩ := hgap
    refine ⟨((p*r : Nat) : Int)*c, ?_⟩
    rw [hc]
    ac_rfl
  · exact Int.ofNat_dvd.mpr (Nat.dvd_mul_left_of_dvd hM _)

/-- Any common modulus, without a same-slot restriction. -/
theorem shifted_common_modulus_lt {n b p r Q : Nat} {h : Int}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬p ∣ n-b) (hM : Q ∣ n-b)
    (hgap : (Q : Int) ∣ ((n/p-n/r : Nat) : Int)-h) :
    Q < (h.natAbs+1)*(p*r)+b*(r-p) := by
  have hd := Int.ofNat_dvd_left.mp (common_dvd_determinant hM hgap)
  have hn : 0 < (determinant n b p r h).natAbs := by
    have he := determinant_ne hp hr hpr hfree (h := h)
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd hn hd)
    (determinant_abs_lt (by have := hp.1; omega) hpr hb h)


theorem slots_gap_dvd {n p r q i j : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hi : i < n/p) (hj : j < n/r)
    (hpi : q ∣ cofactor n p i) (hrj : q ∣ cofactor n r j) :
    (q : Int) ∣ ((n/p-n/r : Nat) : Int)-((i : Int)-(j : Int)) := by
  have hts := Nat.div_le_div_left hpr hp (a := n)
  have hd := Int.dvd_sub (Int.ofNat_dvd.mpr hpi) (Int.ofNat_dvd.mpr hrj)
  have he : ((cofactor n p i : Nat) : Int)-((cofactor n r j : Nat) : Int) =
      ((n/p-n/r : Nat) : Int)-((i : Int)-(j : Int)) := by
    unfold cofactor
    omega
  rwa [he] at hd

theorem prime_product_int_dvd {z : Int} (qs : List Nat) (hn : qs.Nodup)
    (hp : ∀ q ∈ qs, Prime q) (hd : ∀ q ∈ qs, (q : Int) ∣ z) :
    (qs.prod : Int) ∣ z := by
  apply Int.ofNat_dvd_left.mpr
  exact prime_product_dvd qs hn hp (fun q hq => Int.ofNat_dvd_left.mp (hd q hq))

/-- One fixed displacement; both slot functions may vary between labels. -/
theorem same_owner_displacement_product_lt {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int) = delta) :
    qs.prod < (delta.natAbs+1)*(p*r)+b*(r-p) := by
  have hM : qs.prod ∣ n-b := prime_product_dvd qs hn hprime (by
    intro q hq
    have ho := howner q hq
    have hi := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hi)
  have hgap : (qs.prod : Int) ∣ ((n/p-n/r : Nat) : Int)-delta :=
    prime_product_int_dvd qs hn hprime (by
      intro q hq
      obtain ⟨hi,hj,hpi,hrj,he⟩ := hslot q hq
      have hd := slots_gap_dvd (by have := hp.1; omega) (by omega) hi hj hpi hrj
      rwa [he] at hd)
  exact shifted_common_modulus_lt hp hr hpr (by have := hb.1; omega)
    (late_not_owner_dvd h hb hp hlate) hM hgap

theorem same_owner_displacement_power_lt {n b p r B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int) = delta) :
    B^qs.length < (delta.natAbs+1)*(p*r)+b*(r-p) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_displacement_product_lt h hb hp hr hpr hlate qs hn hprime howner
      slotP slotR delta hslot)

theorem displacement_abs_lt {i j J : Nat} (hi : i < J) (hj : j < J) :
    ((i : Int)-(j : Int)).natAbs < J := by omega

theorem displacement_block_envelope {b p r P J : Nat} {delta : Int}
    (hdelta : delta.natAbs < J) (hp : P < p) (hpP : p ≤ 2*P)
    (hrP : r ≤ 2*P) (hb : b ≤ 2*J*P) :
    (delta.natAbs+1)*(p*r)+b*(r-p) ≤ 6*J*P*P := by
  have hpr := Nat.mul_le_mul hpP hrP
  have hterm := Nat.mul_le_mul (show delta.natAbs+1 ≤ J by omega) hpr
  have hbr := Nat.mul_le_mul hb (show r-p ≤ P by omega)
  have hpoly : J*((2*P)*(2*P))+(2*J*P)*P = 6*J*P*P := by
    calc
      J*((2*P)*(2*P))+(2*J*P)*P = 4*(J*P*P)+2*(J*P*P) := by
        change J*((2*P)*(2*P))+(2*J*P)*P = (2*2)*(J*P*P)+2*(J*P*P)
        congr 1 <;> ac_rfl
      _ = 6*J*P*P := by
        rw [← Nat.add_mul]
        change 6*(J*P*P) = 6*J*P*P
        ac_rfl
  exact Nat.le_trans (Nat.add_le_add hterm hbr) (Nat.le_of_eq hpoly)

theorem same_owner_displacement_block_power_lt {n b p r B P J : Nat}
    {tau : Nat → Nat} (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hPp : P < p) (hpP : p ≤ 2*P) (hrP : r ≤ 2*P)
    (hbP : b ≤ 2*J*P) (delta : Int) (hd : delta.natAbs < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q) ∧
      (slotP q : Int)-(slotR q : Int) = delta) :
    B^qs.length < 6*J*P*P :=
  Nat.lt_of_lt_of_le
    (same_owner_displacement_power_lt h hb hp hr hpr hlate qs hn hprime howner
      hlarge slotP slotR delta hslot)
    (displacement_block_envelope hd hPp hpP hrP hbP)

def displacementFactors (n b p r J : Nat) : List Nat :=
  (List.range (2*J-1)).map fun (k : Nat) =>
    (determinant n b p r ((k : Int)-(J-1 : Nat))).natAbs

private theorem member_dvd_product {a : Nat} :
    ∀ xs : List Nat, a ∈ xs → a ∣ xs.prod
  | [], hm => by simp at hm
  | x::xs, hm => by
    rcases List.mem_cons.mp hm with he | ht
    · subst x
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (member_dvd_product xs ht) _

private theorem product_le_power {E : Nat} :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ E) → xs.prod ≤ E^xs.length
  | [], _ => by simp
  | x::xs, hx => by
    have ht := product_le_power xs (fun z hz => hx z (by simp [hz]))
    have hh := hx x (by simp)
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul hh ht

private theorem product_lt_power {E : Nat} (hE : 0 < E) (xs : List Nat)
    (hn : xs.length ≠ 0) (hx : ∀ x ∈ xs, x < E) : xs.prod < E^xs.length := by
  have hl : xs.prod ≤ (E-1)^xs.length :=
    product_le_power xs (fun x hm => by have := hx x hm; omega)
  exact Nat.lt_of_le_of_lt hl (Nat.pow_lt_pow_left (by omega : E-1 < E) hn)

theorem slot_displacement_index {i j J : Nat} (hi : i < J) (hj : j < J) :
    J-1+i-j < 2*J-1 ∧
      ((J-1+i-j : Nat) : Int)-(J-1 : Nat) = (i : Int)-(j : Int) := by
  omega

/-- All shared labels, with arbitrary profiles, divide this determinant product. -/
theorem arbitrary_profile_product_dvd {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hpr : p < r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      slotP q < J ∧ slotR q < J ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod ∣ (displacementFactors n b p r J).prod := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hi,hj,hiJ,hjJ,hpi,hrj⟩ := hslot q hq
  obtain ⟨hk,he⟩ := slot_displacement_index hiJ hjJ
  have hM : q ∣ n-b := by
    have ho := howner q hq
    have hh := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hh
  have hd := slots_gap_dvd (by have := hp.1; omega) (by omega) hi hj hpi hrj
  have hdet := Int.ofNat_dvd_left.mp (common_dvd_determinant hM hd)
  apply Nat.dvd_trans hdet
  apply member_dvd_product
  unfold displacementFactors
  exact List.mem_map.mpr ⟨J-1+slotP q-slotR q,List.mem_range.mpr hk,by rw [he]⟩

theorem same_owner_arbitrary_profile_product_lt {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      slotP q < J ∧ slotR q < J ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod < (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hfree := late_not_owner_dvd h hb hp hlate
  have hlen : (displacementFactors n b p r J).length = 2*J-1 := by
    simp [displacementFactors]
  have hpos : 0 < (displacementFactors n b p r J).prod := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have he := determinant_ne hp hr hpr hfree (h := (k : Int)-(J-1 : Nat))
    omega
  have hlt : (displacementFactors n b p r J).prod <
      (J*(p*r)+b*(r-p))^(2*J-1) := by
    have hpp : 0 < p*r := Nat.mul_pos (by have := hp.1; omega) (by have := hr.1; omega)
    have hE : 0 < J*(p*r)+b*(r-p) := by have := Nat.mul_pos hJ hpp; omega
    rw [← hlen]
    apply product_lt_power hE _ (by rw [hlen]; omega)
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp hk
    have hd : ((k : Int)-(J-1 : Nat)).natAbs < J := by omega
    have he := determinant_abs_lt (n := n) (b := b) (by have := hp.1; omega) hpr
      (by have := hb.1; omega) ((k : Int)-(J-1 : Nat))
    have hmul := Nat.mul_le_mul_right (p*r) (show ((k : Int)-(J-1 : Nat)).natAbs+1 ≤ J by omega)
    omega
  exact Nat.lt_of_le_of_lt
    (Nat.le_of_dvd hpos (arbitrary_profile_product_dvd h hb hp hpr qs hn hprime howner
      slotP slotR hslot)) hlt

theorem same_owner_arbitrary_profile_power_lt {n b p r J B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      slotP q < J ∧ slotR q < J ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    B^qs.length < (J*(p*r)+b*(r-p))^(2*J-1) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_arbitrary_profile_product_lt h hb hp hr hpr hlate hJ qs hn hprime
      howner slotP slotR hslot)

theorem displacement_factor_control :
    (465/13-465/17 : Nat) = 8 ∧
    determinant 465 28 13 17 8 = -1748 ∧
    19*23 = 465-28 ∧
    13*17+28*(17-13) < 19*23 ∧
    19*23 < (8+1)*(13*17)+28*(17-13) := by decide

theorem negative_displacement_control :
    determinant 43 1 11 13 (-1) = 59 ∧
    determinant 43 1 11 13 1 = -227 := by decide

#print axioms determinant_ne
#print axioms determinant_eq
#print axioms determinant_abs_lt
#print axioms common_dvd_determinant
#print axioms shifted_common_modulus_lt
#print axioms slots_gap_dvd
#print axioms prime_product_int_dvd
#print axioms same_owner_displacement_product_lt
#print axioms same_owner_displacement_power_lt
#print axioms displacement_abs_lt
#print axioms displacement_block_envelope
#print axioms same_owner_displacement_block_power_lt
#print axioms slot_displacement_index
#print axioms arbitrary_profile_product_dvd
#print axioms same_owner_arbitrary_profile_product_lt
#print axioms same_owner_arbitrary_profile_power_lt
#print axioms displacement_factor_control
#print axioms negative_displacement_control
end Erdos460.ShiftedOwnerProfile
