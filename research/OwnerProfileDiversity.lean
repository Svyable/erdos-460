import ShiftedOwnerProfile
namespace Erdos460.OwnerProfileDiversity
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile
open Erdos460.ShiftedOwnerProfile

def slotDifference (slotP slotR : Nat → Nat) (q : Nat) : Int :=
  (slotP q : Int) - (slotR q : Int)

def occupied (qs : List Nat) (slotP slotR : Nat → Nat) : List Int :=
  (qs.map (slotDifference slotP slotR)).eraseDups

def fiber (qs : List Nat) (slotP slotR : Nat → Nat) (delta : Int) : List Nat :=
  qs.filter (fun q => slotDifference slotP slotR q == delta)

def commonFactor (n b p r : Nat) (delta : Int) : Nat :=
  Nat.gcd (n-b) (determinant n b p r delta).natAbs

def occupiedFactors (n b p r : Nat) (qs : List Nat)
    (slotP slotR : Nat → Nat) : List Nat :=
  (occupied qs slotP slotR).map (commonFactor n b p r)

theorem mem_occupied {qs : List Nat} {slotP slotR : Nat → Nat} {delta : Int} :
    delta ∈ occupied qs slotP slotR ↔
      ∃ q ∈ qs, slotDifference slotP slotR q = delta := by
  simp only [occupied, List.mem_eraseDups, List.mem_map]

theorem mem_fiber {qs : List Nat} {slotP slotR : Nat → Nat} {delta : Int} {q : Nat} :
    q ∈ fiber qs slotP slotR delta ↔
      q ∈ qs ∧ slotDifference slotP slotR q = delta := by
  simp [fiber]

private theorem member_dvd_product {a : Nat} :
    ∀ xs : List Nat, a ∈ xs → a ∣ xs.prod
  | [], hm => by simp at hm
  | x::xs, hm => by
    rcases List.mem_cons.mp hm with he | ht
    · subst x
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (member_dvd_product xs ht) _

/-- Every distinct shared label is charged only to its actually occupied displacement.
The gcd keeps the owner mark in every factor. -/
theorem actual_product_dvd_gcd_factors {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hpr : p < r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod ∣ (occupiedFactors n b p r qs slotP slotR).prod := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hi,hj,hpi,hrj⟩ := hslot q hq
  have hM : q ∣ n-b := by
    have ho := howner q hq
    have hd := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hd
  have hd := slots_gap_dvd (by have := hp.1; omega) (by omega) hi hj hpi hrj
  have hdet := Int.ofNat_dvd_left.mp (common_dvd_determinant hM hd)
  have hfac : q ∣ commonFactor n b p r (slotDifference slotP slotR q) :=
    Nat.dvd_gcd hM hdet
  apply Nat.dvd_trans hfac
  apply member_dvd_product
  unfold occupiedFactors
  exact List.mem_map.mpr ⟨slotDifference slotP slotR q,
    mem_occupied.mpr ⟨q,hq,rfl⟩,rfl⟩

theorem commonFactor_pos {n b p r : Nat} {delta : Int}
    (hp : Prime p) (hr : Prime r) (hpr : p < r)
    (hfree : ¬p ∣ n-b) :
    0 < commonFactor n b p r delta := by
  have hne := determinant_ne hp hr hpr hfree (h := delta)
  have hpos : 0 < (determinant n b p r delta).natAbs := by omega
  exact Nat.gcd_pos_of_pos_right _ hpos

theorem actual_product_le_gcd_factors {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.prod ≤ (occupiedFactors n b p r qs slotP slotR).prod := by
  apply Nat.le_of_dvd
  · apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x hx
    obtain ⟨delta,_,rfl⟩ := List.mem_map.mp hx
    exact commonFactor_pos hp hr hpr (late_not_owner_dvd h hb hp hlate)
  · exact actual_product_dvd_gcd_factors h hb hp hpr qs hn hprime howner slotP slotR hslot


/-- A single fibre has one exact arithmetic capacity, including the empty fibre. -/
theorem fiber_product_dvd_commonFactor {n b p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hpr : p < r)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    (fiber qs slotP slotR delta).prod ∣ commonFactor n b p r delta := by
  apply prime_product_dvd _ (List.Nodup.sublist List.filter_sublist hn)
    (fun q hq => hprime q (mem_fiber.mp hq).1)
  intro q hq
  obtain ⟨hmem,he⟩ := mem_fiber.mp hq
  obtain ⟨hi,hj,hpi,hrj⟩ := hslot q hmem
  have hM : q ∣ n-b := by
    have ho := howner q hmem
    have hd := h.incidence q (hprime q hmem) (by have := hb.1; omega : tau q < n)
    rwa [ho] at hd
  have hd := slots_gap_dvd (by have := hp.1; omega) (by omega) hi hj hpi hrj
  change (q : Int) ∣ ((n/p-n/r : Nat) : Int)-slotDifference slotP slotR q at hd
  rw [he] at hd
  exact Nat.dvd_gcd hM (Int.ofNat_dvd_left.mp (common_dvd_determinant hM hd))

theorem commonFactor_lt_envelope {n b p r : Nat} {delta : Int}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬p ∣ n-b) :
    commonFactor n b p r delta <
      (delta.natAbs+1)*(p*r)+b*(r-p) := by
  have he := determinant_ne hp hr hpr hfree (h := delta)
  have hpD : 0 < (determinant n b p r delta).natAbs := by omega
  exact Nat.lt_of_le_of_lt (Nat.gcd_le_right _ hpD)
    (determinant_abs_lt (by have := hp.1; omega) hpr hb delta)

/-- Capacity may be computed from the exact owner/determinant gcd, not an envelope. -/
theorem fiber_length_le_of_factor_lt {n b p r B L : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (hcapacity : commonFactor n b p r delta < B^L) :
    (fiber qs slotP slotR delta).length ≤ L-1 := by
  have hpw := power_le_product B (fiber qs slotP slotR delta)
    (fun q hq => hlarge q (mem_fiber.mp hq).1)
  have hprod := Nat.le_of_dvd
    (commonFactor_pos hp hr hpr (late_not_owner_dvd h hb hp hlate))
    (fiber_product_dvd_commonFactor h hb hp hpr qs hn hprime howner slotP slotR delta hslot)
  have hk := (Nat.pow_lt_pow_iff_right hB).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans hpw hprod) hcapacity)
  omega

/-- Exact integer capacity of one observed displacement. -/
theorem fiber_length_le {n b p r B L : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (hcapacity : (delta.natAbs+1)*(p*r)+b*(r-p) ≤ B^L) :
    (fiber qs slotP slotR delta).length ≤ L-1 := by
  have hlt := same_owner_displacement_power_lt h hb hp hr hpr hlate
    (fiber qs slotP slotR delta) (List.Nodup.sublist List.filter_sublist hn)
    (fun q hq => hprime q (mem_fiber.mp hq).1)
    (fun q hq => howner q (mem_fiber.mp hq).1)
    (fun q hq => hlarge q (mem_fiber.mp hq).1) slotP slotR delta (by
      intro q hq
      obtain ⟨hmem,he⟩ := mem_fiber.mp hq
      obtain ⟨hi,hj,hpi,hrj⟩ := hslot q hmem
      exact ⟨hi,hj,hpi,hrj,he⟩)
  have hk := (Nat.pow_lt_pow_iff_right hB).mp (Nat.lt_of_lt_of_le hlt hcapacity)
  omega


private theorem fiber_cons_sum (f : Nat → Int) (q : Nat) (qs : List Nat)
    (ds : List Int) :
    (ds.map (fun delta => ((q::qs).filter (fun a => f a == delta)).length)).sum =
      (ds.map (fun delta => (qs.filter (fun a => f a == delta)).length)).sum +
        (ds.filter (fun delta => f q == delta)).length := by
  induction ds with
  | nil => simp
  | cons delta ds ih =>
    by_cases he : f q = delta
    · simp [List.filter_cons, he, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [List.filter_cons, he, ih]

/-- A finite cover by displacement fibres pays one capacity per occupied value. -/
theorem length_le_fiber_sum (f : Nat → Int) (ds : List Int) :
    ∀ qs : List Nat, (∀ q ∈ qs, f q ∈ ds) →
      qs.length ≤ (ds.map (fun delta => (qs.filter (fun q => f q == delta)).length)).sum
  | [], _ => by simp
  | q::qs, hc => by
    have ht := length_le_fiber_sum f ds qs (fun a ha => hc a (by simp [ha]))
    have hm : f q ∈ ds.filter (fun delta => f q == delta) := by
      simp [hc q (by simp)]
    have hpos : 0 < (ds.filter (fun delta => f q == delta)).length := by
      apply List.length_pos_iff.mpr
      intro he
      rw [he] at hm
      simp at hm
    rw [fiber_cons_sum]
    simp only [List.length_cons]
    omega

private theorem map_sum_le (f g : Int → Nat) :
    ∀ ds : List Int, (∀ delta ∈ ds, f delta ≤ g delta) →
      (ds.map f).sum ≤ (ds.map g).sum
  | [], _ => by simp
  | delta::ds,h => by
    have ht := map_sum_le f g ds (fun a ha => h a (by simp [ha]))
    have hh := h delta (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem map_const_sum (c : Nat) (ds : List Int) :
    (ds.map (fun _ => c)).sum = c*ds.length := by
  induction ds with
  | nil => simp
  | cons delta ds ih => simp [ih,Nat.mul_add,Nat.add_comm]


/-- Dyadic label thresholds give a computed capacity, with no supplied class bound. -/
theorem fiber_binary_capacity {n b p r a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (ha : 0 < a) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, 2^a ≤ q) (slotP slotR : Nat → Nat) (delta : Int)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    (fiber qs slotP slotR delta).length ≤
      (commonFactor n b p r delta).log2/a := by
  have hpos := commonFactor_pos hp hr hpr (late_not_owner_dvd h hb hp hlate)
  have hpw := power_le_product (2^a) (fiber qs slotP slotR delta)
    (fun q hq => hlarge q (mem_fiber.mp hq).1)
  have hprod := Nat.le_of_dvd hpos
    (fiber_product_dvd_commonFactor h hb hp hpr qs hn hprime howner slotP slotR delta hslot)
  have hbound : 2^(a*(fiber qs slotP slotR delta).length) ≤
      commonFactor n b p r delta := by
    rw [Nat.pow_mul]
    exact Nat.le_trans hpw hprod
  have hk := (Nat.le_log2 (by omega : commonFactor n b p r delta ≠ 0)).mpr hbound
  apply (Nat.le_div_iff_mul_le ha).mpr
  simpa only [Nat.mul_comm] using hk

/-- The total number of common owner labels is at most the sum of the exact
integer capacities of the actually occupied displacement classes. -/
theorem actual_binary_capacity {n b p r a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (ha : 0 < a) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, 2^a ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q)) :
    qs.length ≤ ((occupied qs slotP slotR).map
      (fun delta => (commonFactor n b p r delta).log2/a)).sum := by
  have hc := length_le_fiber_sum (slotDifference slotP slotR)
    (occupied qs slotP slotR) qs (fun q hq => mem_occupied.mpr ⟨q,hq,rfl⟩)
  apply Nat.le_trans hc
  apply map_sum_le
  intro delta _
  exact fiber_binary_capacity h hb hp hr hpr hlate ha qs hn hprime howner hlarge
    slotP slotR delta hslot

/-- Unequal profiles must occupy enough actual displacement classes.
The integer loss is paid separately in each class; the empty family is allowed. -/
theorem actual_capacity_sum {n b p r B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (capacity : Int → Nat)
    (hcapacity : ∀ delta ∈ occupied qs slotP slotR,
      (delta.natAbs+1)*(p*r)+b*(r-p) ≤ B^(capacity delta)) :
    qs.length ≤ ((occupied qs slotP slotR).map
      (fun delta => capacity delta-1)).sum := by
  have hc := length_le_fiber_sum (slotDifference slotP slotR)
    (occupied qs slotP slotR) qs (fun q hq => mem_occupied.mpr ⟨q,hq,rfl⟩)
  apply Nat.le_trans hc
  apply map_sum_le
  intro delta hd
  exact fiber_length_le h hb hp hr hpr hlate hB qs hn hprime howner hlarge
    slotP slotR delta hslot (hcapacity delta hd)

/-- Uniform per-class capacity gives the sharpened quantized support bound. -/
theorem actual_capacity_bound {n b p r B L : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (hcapacity : ∀ delta ∈ occupied qs slotP slotR,
      (delta.natAbs+1)*(p*r)+b*(r-p) ≤ B^L) :
    qs.length ≤ (L-1)*(occupied qs slotP slotR).length := by
  have hh := actual_capacity_sum h hb hp hr hpr hlate hB qs hn hprime howner
    hlarge slotP slotR hslot (fun _ => L) hcapacity
  rwa [map_const_sum] at hh

/-- The slot-window version requires a capacity only for the one window envelope. -/
theorem actual_window_capacity {n b p r B L J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (hwindow : ∀ q ∈ qs, slotP q < J ∧ slotR q < J)
    (hcapacity : J*(p*r)+b*(r-p) ≤ B^L) :
    qs.length ≤ (L-1)*(occupied qs slotP slotR).length := by
  apply actual_capacity_bound h hb hp hr hpr hlate hB qs hn hprime howner hlarge
    slotP slotR hslot
  intro delta hd
  obtain ⟨q,hq,rfl⟩ := mem_occupied.mp hd
  have ht := displacement_abs_lt (hwindow q hq).1 (hwindow q hq).2
  have hm := Nat.mul_le_mul_right (p*r)
    (show (slotDifference slotP slotR q).natAbs+1 ≤ J by
      unfold slotDifference
      omega)
  omega


/-- All slots in the open J-window have offsets strictly below J times the stride. -/
theorem hit_lt_window {n p i J : Nat} (hp : 0 < p) (hi : i < J) :
    hit n p i < J*p := by
  have hm := Nat.mod_lt n hp
  have hx := Nat.mul_le_mul_right p (show i+1 ≤ J by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hx
  unfold hit
  omega

/-- The determinant is the difference of the two positive chronological gaps. -/
theorem chronological_determinant_eq {n b p r i j : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hbi : b ≤ hit n p i) (hbj : b ≤ hit n r j) :
    determinant n b p r ((i : Int)-(j : Int)) =
      ((p*(hit n r j-b) : Nat) : Int) - ((r*(hit n p i-b) : Nat) : Int) := by
  have h1 : p*(hit n r j-b)+p*b = p*(n%r)+p*r*j := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hbj]
    unfold hit
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  have h2 : r*(hit n p i-b)+r*b = r*(n%p)+p*r*i := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hbi]
    unfold hit
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  have h3 : r*b = p*b+b*(r-p) := by
    rw [Nat.mul_comm b (r-p),← Nat.add_mul,show p+(r-p)=r by omega]
  have hbal : p*(hit n r j-b)+r*(n%p)+p*r*i =
      r*(hit n p i-b)+p*(n%r)+p*r*j+b*(r-p) := by omega
  have hi' := congrArg (fun x : Nat => (x : Int)) hbal
  simp only [Int.natCast_add,Int.natCast_mul] at hi'
  rw [determinant_eq hp hpr hb]
  simp only [Int.natCast_add,Int.natCast_mul,Int.mul_sub]
  omega

/-- Actual earlier rows sharpen the envelope near the owner deadline. -/
theorem chronological_determinant_abs_lt {n b p r i j J : Nat}
    (hp : 0 < p) (hpr : p < r) (hb : b ≤ n)
    (hbi : b < hit n p i) (hbj : b < hit n r j)
    (hi : i < J) (hj : j < J) :
    (determinant n b p r ((i : Int)-(j : Int))).natAbs <
      p*(J*r-b) := by
  have hr : 0 < r := by omega
  have hxp := hit_lt_window (n:=n) hp hi
  have hxr := hit_lt_window (n:=n) hr hj
  have hA := Nat.mul_lt_mul_of_pos_left
    (show hit n r j-b < J*r-b by omega) hp
  have hB := Nat.mul_lt_mul_of_pos_left
    (show hit n p i-b < J*p-b by omega) hr
  have hbal : r*(J*p-b)+r*b = p*(J*r-b)+p*b := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : b ≤ J*p),
      ← Nat.mul_add,Nat.sub_add_cancel (by omega : b ≤ J*r)]
    ac_rfl
  have hpb := Nat.mul_le_mul_right b (show p ≤ r by omega)
  have hB' : r*(hit n p i-b) < p*(J*r-b) := by omega
  rw [chronological_determinant_eq hp (by omega) hb (by omega) (by omega)]
  omega

/-- One witnessed actual displacement inherits the tighter chronological factor bound. -/
theorem commonFactor_chronological_lt {n b p r i j J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬p ∣ n-b)
    (hbi : b < hit n p i) (hbj : b < hit n r j)
    (hi : i < J) (hj : j < J) :
    commonFactor n b p r ((i : Int)-(j : Int)) < p*(J*r-b) := by
  have he := determinant_ne hp hr hpr hfree (h := (i : Int)-(j : Int))
  have hpos : 0 < (determinant n b p r ((i : Int)-(j : Int))).natAbs := by omega
  exact Nat.lt_of_le_of_lt (Nat.gcd_le_right _ hpos)
    (chronological_determinant_abs_lt (by have := hp.1; omega) hpr hb hbi hbj hi hj)

/-- Every field is an incidence in the actual schedule at this same endpoint. -/
structure ActualSharedRow (n b p r q : Nat) (tau : Nat → Nat)
    (slotP slotR : Nat → Nat) : Prop where
  prime : Prime q
  owner : tau q = b
  leftPositive : slotP q < n/p
  rightPositive : slotR q < n/r
  leftDivides : q ∣ cofactor n p (slotP q)
  rightDivides : q ∣ cofactor n r (slotR q)
  leftEarlier : b < hit n p (slotP q)
  rightEarlier : b < hit n r (slotR q)
  leftLate : hit n p (slotP q) < tau p
  rightLate : hit n r (slotR q) < tau r

/-- Unconditional computed capacity for a family of actual delayed rows.
No externally asserted displacement support or capacity is supplied. -/
theorem actual_rows_binary_capacity {n b p r a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (ha : 0 < a)
    (qs : List Nat) (hn : qs.Nodup) (slotP slotR : Nat → Nat)
    (hrows : ∀ q ∈ qs, ActualSharedRow n b p r q tau slotP slotR)
    (hlarge : ∀ q ∈ qs, 2^a ≤ q) :
    qs.length ≤ ((occupied qs slotP slotR).map
      (fun delta => (commonFactor n b p r delta).log2/a)).sum := by
  cases qs with
  | nil => simp [occupied]
  | cons q qs =>
    have hrow := hrows q (by simp)
    apply actual_binary_capacity h hb hp hr hpr
      (Nat.lt_trans hrow.leftEarlier hrow.leftLate) ha (q::qs) hn
      (fun z hz => (hrows z hz).prime) (fun z hz => (hrows z hz).owner)
      hlarge slotP slotR
    intro z hz
    exact ⟨(hrows z hz).leftPositive,(hrows z hz).rightPositive,
      (hrows z hz).leftDivides,(hrows z hz).rightDivides⟩


/-- Variable exact gcd capacities can be summed without paying for unused classes. -/
theorem actual_gcd_capacity_sum {n b p r B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hB : 1 < B) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (slotP slotR : Nat → Nat)
    (hslot : ∀ q ∈ qs, slotP q < n/p ∧ slotR q < n/r ∧
      q ∣ cofactor n p (slotP q) ∧ q ∣ cofactor n r (slotR q))
    (capacity : Int → Nat)
    (hcapacity : ∀ delta ∈ occupied qs slotP slotR,
      commonFactor n b p r delta < B^(capacity delta)) :
    qs.length ≤ ((occupied qs slotP slotR).map
      (fun delta => capacity delta-1)).sum := by
  have hc := length_le_fiber_sum (slotDifference slotP slotR)
    (occupied qs slotP slotR) qs (fun q hq => mem_occupied.mpr ⟨q,hq,rfl⟩)
  apply Nat.le_trans hc
  apply map_sum_le
  intro delta hd
  exact fiber_length_le_of_factor_lt h hb hp hr hpr hlate hB qs hn hprime howner hlarge
    slotP slotR delta hslot (hcapacity delta hd)

/-- The chronological envelope yields a separately quantized capacity per occupied class. -/
theorem actual_rows_chronological_capacity {n b p r B L J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hB : 1 < B)
    (qs : List Nat) (hn : qs.Nodup) (slotP slotR : Nat → Nat)
    (hrows : ∀ q ∈ qs, ActualSharedRow n b p r q tau slotP slotR)
    (hlarge : ∀ q ∈ qs, B ≤ q)
    (hwindow : ∀ q ∈ qs, slotP q < J ∧ slotR q < J)
    (hcapacity : p*(J*r-b) ≤ B^L) :
    qs.length ≤ (L-1)*(occupied qs slotP slotR).length := by
  cases qs with
  | nil => simp [occupied]
  | cons q qs =>
    have hrow := hrows q (by simp)
    have hlate := Nat.lt_trans hrow.leftEarlier hrow.leftLate
    have hc := actual_gcd_capacity_sum h hb hp hr hpr hlate hB (q::qs) hn
      (fun z hz => (hrows z hz).prime) (fun z hz => (hrows z hz).owner)
      hlarge slotP slotR (by
        intro z hz
        exact ⟨(hrows z hz).leftPositive,(hrows z hz).rightPositive,
          (hrows z hz).leftDivides,(hrows z hz).rightDivides⟩)
      (fun _ => L) (by
        intro delta hd
        obtain ⟨z,hz,rfl⟩ := mem_occupied.mp hd
        have hh := commonFactor_chronological_lt hp hr hpr (by have := hb.1; omega)
          (late_not_owner_dvd h hb hp hlate) (hrows z hz).leftEarlier
          (hrows z hz).rightEarlier (hwindow z hz).1 (hwindow z hz).2
        exact Nat.lt_of_lt_of_le hh hcapacity)
    rwa [map_const_sum] at hc

/-- Actual row data is checked independently in the replay. -/
theorem sharp_capacity_control :
    commonFactor 43 1 5 11 1 = 2 ∧
    commonFactor 43 1 5 11 2 = 3 ∧
    (commonFactor 43 1 5 11 1).log2 + (commonFactor 43 1 5 11 2).log2 = 2 := by decide

/-- Occupied gcd factors need not be coprime or fit once inside the owner mark. -/
theorem overlapping_factor_control :
    ([0,2,-6,-3].map (commonFactor 463 1 13 17)).prod = 1848 ∧
      463-1 < 1848 := by decide

theorem empty_capacity_control :
    occupied [] (fun q => q) (fun q => q+1) = [] ∧
      (occupiedFactors 43 1 5 11 [] (fun q => q) (fun q => q+1)).prod = 1 := by decide

#print axioms mem_occupied
#print axioms mem_fiber
#print axioms actual_product_dvd_gcd_factors
#print axioms commonFactor_pos
#print axioms actual_product_le_gcd_factors
#print axioms fiber_product_dvd_commonFactor
#print axioms commonFactor_lt_envelope
#print axioms fiber_length_le_of_factor_lt
#print axioms fiber_length_le
#print axioms length_le_fiber_sum
#print axioms fiber_binary_capacity
#print axioms actual_binary_capacity
#print axioms actual_capacity_sum
#print axioms actual_capacity_bound
#print axioms actual_window_capacity
#print axioms hit_lt_window
#print axioms chronological_determinant_eq
#print axioms chronological_determinant_abs_lt
#print axioms commonFactor_chronological_lt
#print axioms actual_rows_binary_capacity
#print axioms actual_gcd_capacity_sum
#print axioms actual_rows_chronological_capacity
#print axioms sharp_capacity_control
#print axioms overlapping_factor_control
#print axioms empty_capacity_control
end Erdos460.OwnerProfileDiversity
