import OwnerProfile

/-!
Relative-slot and mixed-slot coowner restrictions at one actual endpoint.
This extends OwnerProfile's equal-slot determinant. It does not bound
heavy reuse of a single label or the weighted Hall deficit.
-/
namespace Erdos460.OwnerRelativeProfile
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

/-- Absolute difference, written without an integer cast. -/
def distance (a b : Nat) : Nat := (a-b)+(b-a)

/-- Adding arbitrary slot shifts cannot make the small determinant zero
while p is absent from the selected owner's mark. -/
theorem relative_determinant_ne {n b p r j k : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p)+p*r*k ≠ r*(n%p)+p*r*j := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r)
    (by have := hp.1; omega) (by omega) hb
  have heq : (r-p)*(n-b)+p*r*j = p*r*(n/p-n/r)+p*r*k := by omega
  have hleft : p ∣ (r-p)*(n-b)+p*r*j := by
    rw [heq]
    apply Nat.dvd_add
    · rw [Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    · rw [Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
  have hright : p ∣ p*r*j := by
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have hd := Nat.dvd_sub hleft hright
  rw [show (r-p)*(n-b)+p*r*j-p*r*j = (r-p)*(n-b) by omega] at hd
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- A common modulus for a relative slot shift has a small envelope.
No order assumption on the two shifted quotients is needed. -/
theorem relative_common_modulus_lt {n b p r Q j k J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hj : j < J) (hk : k < J)
    (hM : Q ∣ n-b)
    (hgap : Q ∣ distance (n/p-n/r+k) j) :
    Q < p*r*J+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have hbal := profile_balance (p:=p) (r:=r) hpp (by omega) hb
  have hne := relative_determinant_ne (j:=j) (k:=k) hp hr hpr hb hfree
  have hA : p*(n%r)+b*(r-p)+p*r*k < p*r*J+b*(r-p) := by
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
    have ht := Nat.mul_le_mul_left (p*r) (show k+1 ≤ J by omega)
    simp only [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hB : r*(n%p)+p*r*j < p*r*J+b*(r-p) := by
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
    rw [Nat.mul_comm r p] at hm
    have ht := Nat.mul_le_mul_left (p*r) (show j+1 ≤ J by omega)
    simp only [Nat.mul_add, Nat.mul_one] at ht
    omega
  by_cases hlt : Q < p*r*J+b*(r-p)
  · exact hlt
  · have haQ : p*(n%r)+b*(r-p)+p*r*k < Q := by omega
    have hbQ : r*(n%p)+p*r*j < Q := by omega
    have hD := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd hM (r-p))
    by_cases hs : j ≤ n/p-n/r+k
    · have ht : n/p-n/r+k = j+(n/p-n/r+k-j) := by omega
      have hm := congrArg (fun z : Nat => p*r*z) ht
      simp only [Nat.mul_add] at hm
      have hh : p*r*(n/p-n/r+k-j)+(r*(n%p)+p*r*j) =
          (r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*k) := by omega
      have hq : Q ∣ n/p-n/r+k-j := by
        simpa only [distance, Nat.sub_eq_zero_of_le hs, Nat.add_zero] using hgap
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hq (p*r))
      have he := congrArg (fun z : Nat => z%Q) hh
      have heq : r*(n%p)+p*r*j = p*(n%r)+b*(r-p)+p*r*k := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using he
      exact False.elim (hne heq.symm)
    · have hs' : n/p-n/r+k ≤ j := by omega
      have ht : j = (n/p-n/r+k)+(j-(n/p-n/r+k)) := by omega
      have hm := congrArg (fun z : Nat => p*r*z) ht
      simp only [Nat.mul_add] at hm
      have hh : p*r*(j-(n/p-n/r+k))+
          ((r-p)*(n-b)+(p*(n%r)+b*(r-p)+p*r*k)) =
          r*(n%p)+p*r*j := by omega
      have hq : Q ∣ j-(n/p-n/r+k) := by
        simpa only [distance, Nat.sub_eq_zero_of_le hs', Nat.zero_add] using hgap
      have hE := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd hq (p*r))
      have he := congrArg (fun z : Nat => z%Q) hh
      have heq : p*(n%r)+b*(r-p)+p*r*k = r*(n%p)+p*r*j := by
        simpa only [Nat.add_mod,hE,hD,Nat.zero_add,Nat.mod_mod,
          Nat.mod_eq_of_lt haQ,Nat.mod_eq_of_lt hbQ] using he
      exact False.elim (hne heq)

/-- Bucket c represents relative slot difference c-(J-1). -/
def bucket (n b p r J c : Nat) : Nat :=
  Nat.gcd (n-b) (distance (n/p+(J-1)) (n/r+c))

/-- Every one of the 2J-1 relative-slot buckets has the same small cap. -/
theorem bucket_lt {n b p r J c : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hJ : 0 < J) (hc : c < 2*J-1) :
    bucket n b p r J c < p*r*J+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hquot := Nat.div_le_div_left (show p ≤ r by omega) hpp (a:=n)
  let j := c-(J-1)
  let k := (J-1)-c
  have hj : j < J := by dsimp [j]; omega
  have hk : k < J := by dsimp [k]; omega
  have he : distance (n/p-n/r+k) j = distance (n/p+(J-1)) (n/r+c) := by
    dsimp [distance,j,k]
    omega
  apply relative_common_modulus_lt hp hr hpr hb hfree hj hk
  · exact Nat.gcd_dvd_left _ _
  · rw [he]
    exact Nat.gcd_dvd_right _ _

/-- Two distances to an integer have no common divisor beyond the gap
of their reference points. Both signed orders are covered. -/
theorem common_distance_dvd_gap {x y c d Q : Nat} (hcd : c ≤ d)
    (hc : Q ∣ distance x (y+c)) (hd : Q ∣ distance x (y+d)) :
    Q ∣ d-c := by
  by_cases hx : y+d ≤ x
  · have hh := Nat.dvd_sub hc hd
    have he : distance x (y+c)-distance x (y+d) = d-c := by
      unfold distance
      omega
    rwa [he] at hh
  · by_cases hy : x ≤ y+c
    · have hh := Nat.dvd_sub hd hc
      have he : distance x (y+d)-distance x (y+c) = d-c := by
        unfold distance
        omega
      rwa [he] at hh
    · have hh := Nat.dvd_add hc hd
      have he : distance x (y+c)+distance x (y+d) = d-c := by
        unfold distance
        omega
      rwa [he] at hh

/-- Exact overlap restriction for the owner gcd buckets. No analytic
estimate, primality, or greedy assumption is needed for this arithmetic. -/
theorem bucket_overlap_dvd_gap {n b p r J c d Q : Nat} (hcd : c ≤ d)
    (hc : Q ∣ bucket n b p r J c) (hd : Q ∣ bucket n b p r J d) :
    Q ∣ d-c :=
  common_distance_dvd_gap hcd
    (Nat.dvd_trans hc (Nat.gcd_dvd_right _ _))
    (Nat.dvd_trans hd (Nat.gcd_dvd_right _ _))

theorem bucket_pair_gcd_le_gap {n b p r J c d : Nat} (hcd : c < d) :
    Nat.gcd (bucket n b p r J c) (bucket n b p r J d) ≤ d-c := by
  have hh := bucket_overlap_dvd_gap (n:=n) (b:=b) (p:=p) (r:=r) (J:=J)
    (show c ≤ d by omega) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  exact Nat.le_of_dvd (by omega) hh

/-- Any modulus at least the full displacement-window length has a
unique bucket. In particular this canonically partitions rough prime
blockers, independently of the chosen slot witnesses. -/
theorem large_label_unique_bucket {n b p r J c d q : Nat}
    (hq : 2*J-1 ≤ q) (hc : c < 2*J-1) (hd : d < 2*J-1)
    (hqc : q ∣ bucket n b p r J c) (hqd : q ∣ bucket n b p r J d) :
    c = d := by
  by_cases he : c = d
  · exact he
  · have hh : c < d ∨ d < c := by omega
    rcases hh with hcd | hdc
    · have hdiv := bucket_overlap_dvd_gap (show c ≤ d by omega) hqc hqd
      have hle := Nat.le_of_dvd (by omega : 0 < d-c) hdiv
      omega
    · have hdiv := bucket_overlap_dvd_gap (show d ≤ c by omega) hqd hqc
      have hle := Nat.le_of_dvd (by omega : 0 < c-d) hdiv
      omega

theorem dvd_product_of_mem (f : Nat → Nat) {d c : Nat} {cs : List Nat}
    (hc : c ∈ cs) (hd : d ∣ f c) : d ∣ (cs.map f).prod := by
  induction cs with
  | nil => simp at hc
  | cons a as ih =>
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hc with he | hm
    · subst c
      exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    · have hh := ih hm
      exact Nat.dvd_trans hh ⟨f a, Nat.mul_comm _ _⟩

theorem product_map_pos (f : Nat → Nat) : ∀ cs : List Nat,
    (∀ c ∈ cs, 0 < f c) → 0 < (cs.map f).prod
  | [], _ => by simp
  | c::cs,h => by
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_pos (h c (by simp))
      (product_map_pos f cs (fun d hd => h d (by simp [hd])))

theorem product_map_le_power (f : Nat → Nat) (M : Nat) : ∀ cs : List Nat,
    (∀ c ∈ cs, f c ≤ M) → (cs.map f).prod ≤ M^cs.length
  | [], _ => by simp
  | c::cs,h => by
    have ih := product_map_le_power f M cs (fun d hd => h d (by simp [hd]))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ,
      Nat.mul_comm] using Nat.mul_le_mul (h c (by simp)) ih

/-- A shared blocker belongs to the bucket of its actual relative slots.
The positive-cofactor hypotheses prevent truncation from inventing hits. -/
theorem mixed_slot_bucket_dvd {n b p r q J a z : Nat}
    (hJ : 0 < J) (_ha : a < J) (hz : z < J)
    (hap : a < n/p) (hzr : z < n/r)
    (howner : q ∣ n-b)
    (hleft : q ∣ cofactor n p a) (hright : q ∣ cofactor n r z) :
    q ∣ bucket n b p r J (a+(J-1)-z) := by
  have h1 := Nat.dvd_sub hleft hright
  have h2 := Nat.dvd_sub hright hleft
  have hsum := Nat.dvd_add h1 h2
  have he : cofactor n p a-cofactor n r z+
      (cofactor n r z-cofactor n p a) =
      distance (n/p+(J-1)) (n/r+(a+(J-1)-z)) := by
    unfold cofactor distance
    omega
  rw [he] at hsum
  exact Nat.dvd_gcd howner hsum

/-- Exact mixed-slot resultant: all distinct shared prime labels divide
the product of the 2J-1 relative-slot gcd buckets. -/
theorem mixed_owner_product_dvd {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hJ : 0 < J)
    (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod ∣ ((List.range (2*J-1)).map (bucket n b p r J)).prod := by
  apply prime_product_dvd qs hn hprime
  intro q hq
  obtain ⟨hl,hr,hlp,hrr,hdp,hdr⟩ := hslot q hq
  have ho := howner q hq
  have hi := h.incidence q (hprime q hq) (by have := hb.1; omega)
  rw [ho] at hi
  have hc : left q+(J-1)-right q < 2*J-1 := by omega
  exact dvd_product_of_mem (bucket n b p r J) (List.mem_range.mpr hc)
    (mixed_slot_bucket_dvd hJ hl hr hlp hrr hi hdp hdr)

/-- A height-free product cap for arbitrary mixed slots, at the same
actual owner. There is no equal-slot or quotient-gap assumption. -/
theorem mixed_owner_product_le {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    qs.prod ≤ (p*r*J+b*(r-p)-1)^(2*J-1) := by
  have hdiv := mixed_owner_product_dvd h hb hJ qs hn hprime howner left right hslot
  have hpos : 0 < ((List.range (2*J-1)).map (bucket n b p r J)).prod := by
    apply product_map_pos
    intro c _
    exact Nat.gcd_pos_of_pos_left _ (by have := hb.1; omega)
  have hfree := late_not_owner_dvd h hb hp hlate
  have hbound := product_map_le_power (bucket n b p r J)
    (p*r*J+b*(r-p)-1) (List.range (2*J-1)) (by
      intro c hc
      have hh := bucket_lt hp hr hpr (by have := hb.1; omega) hfree hJ
        (List.mem_range.mp hc)
      omega)
  have hle := Nat.le_of_dvd hpos hdiv
  simp only [List.length_range] at hbound
  exact Nat.le_trans hle hbound

/-- Distinct shared labels above B obey a mixed-slot multiplicity bound. -/
theorem mixed_owner_power_le {n b p r J B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (left right : Nat → Nat)
    (hslot : ∀ q ∈ qs, left q < J ∧ right q < J ∧
      left q < n/p ∧ right q < n/r ∧
      q ∣ cofactor n p (left q) ∧ q ∣ cofactor n r (right q)) :
    B^qs.length ≤ (p*r*J+b*(r-p)-1)^(2*J-1) :=
  Nat.le_trans (power_le_product B qs hlarge)
    (mixed_owner_product_le h hb hp hr hpr hlate hJ qs hn hprime howner left right hslot)

theorem mixed_slot_463_control :
    ([2,3,7,11] : List Nat).prod = 462 ∧
    13*17+1*(17-13) = 225 ∧
    ((List.range 13).map (bucket 463 1 13 17 7)).prod = 5588352 ∧
    462 ∣ 5588352 := by decide

theorem acquired_target_zero_control :
    2*(43%3)+1*(3-2) = 3*(43%2) ∧
    bucket 43 1 2 3 1 0 = 7 ∧
    7 > (2*3*1+1*(3-2)-1)^1 ∧
    2 ∣ 43-1 := by decide

theorem zero_cofactor_control :
    2 ∣ cofactor 43 11 4 ∧ 2 ∣ cofactor 43 13 1 ∧
    2 ∣ 43-1 ∧ ¬ 2 ∣ bucket 43 1 11 13 5 (4+4-1) := by decide

theorem repeated_label_control :
    ((List.replicate 6 2).prod : Nat) = 64 ∧
    ((List.range 3).map (bucket 43 1 11 13 2)).prod = 42 ∧
    ¬ 64 ∣ 42 := by decide

theorem small_label_overlap_control :
    bucket 666 1 17 29 5 1 = 5 ∧ bucket 666 1 17 29 5 6 = 5 ∧
    Nat.gcd (bucket 666 1 17 29 5 1) (bucket 666 1 17 29 5 6) = 6-1 ∧
    (1 : Nat) ≠ 6 ∧ 5 < 2*5-1 := by decide

#print axioms relative_determinant_ne
#print axioms relative_common_modulus_lt
#print axioms bucket_lt
#print axioms common_distance_dvd_gap
#print axioms bucket_overlap_dvd_gap
#print axioms bucket_pair_gcd_le_gap
#print axioms large_label_unique_bucket
#print axioms mixed_slot_bucket_dvd
#print axioms mixed_owner_product_dvd
#print axioms mixed_owner_product_le
#print axioms mixed_owner_power_le
#print axioms mixed_slot_463_control
#print axioms acquired_target_zero_control
#print axioms zero_cofactor_control
#print axioms repeated_label_control
#print axioms small_label_overlap_control
end Erdos460.OwnerRelativeProfile
