import OwnerProfile

/-! A same-owner determinant for entire quotient windows. Slot indices may
vary with the prime label and with the target. The two target windows share
at most 2J-1 different signed slot differences. No sieve is assumed. -/
namespace Erdos460.OwnerWindow
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

/-- Absolute difference, kept in natural arithmetic to avoid sign adapters. -/
def distance (a b : Nat) : Nat := a-b+(b-a)

def determinant (n b p r j k : Nat) : Nat :=
  distance (p*(n%r)+b*(r-p)+p*r*k) (r*(n%p)+p*r*j)

/-- Slot shifts cannot make the determinant vanish while p is unacquired. -/
theorem shifted_determinant_ne {n b p r j k : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    p*(n%r)+b*(r-p)+p*r*k ≠ r*(n%p)+p*r*j := by
  intro he
  have hbal := profile_balance (p:=p) (r:=r) (by have := hp.1; omega) (by omega) hb
  have heq : p*r*(n/p-n/r)+p*r*k = (r-p)*(n-b)+p*r*j := by omega
  have hx : p ∣ p*r*(n/p-n/r)+p*r*k :=
    Nat.dvd_add (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
      (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
  rw [heq] at hx
  have hj : p ∣ p*r*j := by rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have hd : p ∣ (r-p)*(n-b) := (Nat.dvd_add_iff_left hj).mpr hx
  have hs := Nat.dvd_add (Nat.dvd_mul_right p (n-b)) hd
  rw [← Nat.add_mul, show p+(r-p)=r by omega] at hs
  exact hfree ((prime_coprime_distinct hp hr (by omega)).dvd_of_dvd_mul_left hs)

/-- The shifted determinant has an endpoint-height-free envelope. -/
theorem determinant_bounds {n b p r j k J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) (hj : j < J) (hk : k < J) :
    0 < determinant n b p r j k ∧
      determinant n b p r j k < J*(p*r)+b*(r-p) := by
  have hpp : 0 < p := by have := hp.1; omega
  have hrp : 0 < r := by have := hr.1; omega
  have ha := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hrp) hpp
  have hb' := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hpp) hrp
  rw [Nat.mul_comm r p] at hb'
  have hjm := Nat.mul_le_mul_left (p*r) (show j+1 ≤ J by omega)
  have hkm := Nat.mul_le_mul_left (p*r) (show k+1 ≤ J by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hjm hkm
  have hne := shifted_determinant_ne (j:=j) (k:=k) hp hr hpr hb hfree
  have he : J*(p*r) = p*r*J := Nat.mul_comm _ _
  unfold determinant distance
  omega

/-- Balanced congruences give divisibility of the absolute difference. -/
theorem balance_dvd_distance {q x y a b : Nat}
    (hx : q ∣ x) (hy : q ∣ y) (he : x+b = y+a) :
    q ∣ distance a b := by
  by_cases hab : b ≤ a
  · have hxy := Nat.dvd_sub hx hy
    have heq : distance a b = x-y := by unfold distance; omega
    rwa [heq]
  · have hyx := Nat.dvd_sub hy hx
    have heq : distance a b = y-x := by unfold distance; omega
    rwa [heq]

/-- A common blocker at arbitrary slots divides their shifted determinant. -/
theorem common_label_dvd_determinant {n b p r j k q : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hj : j ≤ n/p) (hk : k ≤ n/r)
    (hM : q ∣ n-b) (hpq : q ∣ cofactor n p j)
    (hrq : q ∣ cofactor n r k) :
    q ∣ determinant n b p r j k := by
  have hts := Nat.div_le_div_left hpr hp (a:=n)
  have hbal := profile_balance hp hpr hb
  have hc1 : p*r*(n/p-j)+p*r*j = p*r*(n/p) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  have hc2 : p*r*(n/r-k)+p*r*k = p*r*(n/r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hc3 : p*r*(n/p-n/r)+p*r*(n/r) = p*r*(n/p) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hts]
  have hx : q ∣ p*r*(n/p-j) := Nat.dvd_mul_left_of_dvd hpq (p*r)
  have hy : q ∣ p*r*(n/r-k)+(r-p)*(n-b) :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd hrq (p*r))
      (Nat.dvd_mul_left_of_dvd hM (r-p))
  unfold determinant
  apply balance_dvd_distance hx hy
  omega

/-- Only the signed slot difference matters, so J squared pairs reduce
exactly to 2J-1 determinant factors. -/
theorem determinant_same_difference {n b p r j k j' k' : Nat}
    (he : j+k' = k+j') :
    determinant n b p r j k = determinant n b p r j' k' := by
  have hm := congrArg (fun x => p*r*x) he
  simp only [Nat.mul_add] at hm
  unfold determinant distance
  omega

def windowFactors (n b p r J : Nat) : List Nat :=
  (List.range (2*J-1)).map (fun i =>
    determinant n b p r (i-(J-1)) ((J-1)-i))

theorem window_factor_bounds {n b p r J : Nat}
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hb : b ≤ n)
    (hfree : ¬ p ∣ n-b) :
    ∀ d ∈ windowFactors n b p r J,
      0 < d ∧ d < J*(p*r)+b*(r-p) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  have hir := List.mem_range.mp hi
  apply determinant_bounds hp hr hpr hb hfree <;> omega

private theorem member_dvd_product {d : Nat} :
    ∀ xs : List Nat, d ∈ xs → d ∣ xs.prod
  | [], h => by simp at h
  | x::xs, h => by
    simp only [List.prod_cons]
    rcases List.mem_cons.mp h with he | ht
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (member_dvd_product xs ht) x

/-- Each common label divides the same short product, even when every
label uses a different slot pair. -/
theorem common_label_dvd_window {n b p r j k q J : Nat}
    (hp : 0 < p) (hpr : p ≤ r) (hb : b ≤ n)
    (hj : j < J) (hk : k < J) (hjt : j ≤ n/p) (hks : k ≤ n/r)
    (hM : q ∣ n-b) (hpq : q ∣ cofactor n p j)
    (hrq : q ∣ cofactor n r k) :
    q ∣ (windowFactors n b p r J).prod := by
  let i := (J-1)+j-k
  have hi : i < 2*J-1 := by dsimp [i]; omega
  have he : j+((J-1)-i) = k+(i-(J-1)) := by dsimp [i]; omega
  have hd := common_label_dvd_determinant hp hpr hb hjt hks hM hpq hrq
  rw [determinant_same_difference (n:=n) (b:=b) (p:=p) (r:=r) he] at hd
  apply Nat.dvd_trans hd
  apply member_dvd_product
  apply List.mem_map.mpr
  exact ⟨i,List.mem_range.mpr hi,rfl⟩

private theorem positive_product : ∀ xs : List Nat,
    (∀ d ∈ xs, 0 < d) → 0 < xs.prod
  | [], _ => by simp
  | x::xs, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h x (by simp))
      (positive_product xs (fun d hd => h d (by simp [hd])))

private theorem product_le_power (E : Nat) : ∀ xs : List Nat,
    (∀ d ∈ xs, d ≤ E) → xs.prod ≤ E^xs.length
  | [], _ => by simp
  | x::xs, h => by
    have ht := product_le_power E xs (fun d hd => h d (by simp [hd]))
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul (h x (by simp)) ht

private theorem product_lt_power {E : Nat} : ∀ xs : List Nat,
    xs ≠ [] → (∀ d ∈ xs, 0 < d ∧ d < E) → xs.prod < E^xs.length
  | [], he, _ => (he rfl).elim
  | x::xs, _, h => by
    have htpos := positive_product xs (fun d hd => (h d (by simp [hd])).1)
    have htle := product_le_power E xs (fun d hd => Nat.le_of_lt (h d (by simp [hd])).2)
    have h1 := Nat.mul_lt_mul_of_pos_right (h x (by simp)).2 htpos
    have h2 := Nat.mul_le_mul_left E htle
    simpa only [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.lt_of_lt_of_le h1 h2

/-- Entire-window common prime product for an actual selected owner.
No same-slot or same-profile assumption remains. The price is 2J-1
small determinant factors, and this is only a pairwise reuse bound. -/
theorem same_owner_window_product_lt {n b p r J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < J ∧ k q < J ∧ j q ≤ n/p ∧ k q ≤ n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q)) :
    qs.prod < (J*(p*r)+b*(r-p))^(2*J-1) := by
  have hfree := late_not_owner_dvd h hb hp hlate
  have hbn : b ≤ n := by have := hb.1; omega
  have hfac := window_factor_bounds (J:=J) hp hr hpr hbn hfree
  have hpos := positive_product (windowFactors n b p r J) (fun d hd => (hfac d hd).1)
  have hdiv : qs.prod ∣ (windowFactors n b p r J).prod := by
    apply prime_product_dvd qs hn hprime
    intro q hq
    have ho := howner q hq
    have hown := h.incidence q (hprime q hq) (by have := hb.1; omega : tau q < n)
    rw [ho] at hown
    obtain ⟨hj,hk,hjt,hks,hpdiv,hrdiv⟩ := hslot q hq
    exact common_label_dvd_window (by have := hp.1; omega) (by omega) hbn
      hj hk hjt hks hown hpdiv hrdiv
  have hlen : (windowFactors n b p r J).length = 2*J-1 := by
    simp [windowFactors]
  have hnempty : windowFactors n b p r J ≠ [] := by
    intro he
    rw [he] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hbound := product_lt_power (windowFactors n b p r J) hnempty hfac
  rw [hlen] at hbound
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv) hbound

/-- Large common blockers obey the same bound after clearing logarithms. -/
theorem same_owner_window_power_lt {n b p r J B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b)
    (hp : Prime p) (hr : Prime r) (hpr : p < r) (hlate : b < tau p)
    (hJ : 0 < J) (qs : List Nat) (hn : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hlarge : ∀ q ∈ qs, B ≤ q) (j k : Nat → Nat)
    (hslot : ∀ q ∈ qs, j q < J ∧ k q < J ∧ j q ≤ n/p ∧ k q ≤ n/r ∧
      q ∣ cofactor n p (j q) ∧ q ∣ cofactor n r (k q)) :
    B^qs.length < (J*(p*r)+b*(r-p))^(2*J-1) :=
  Nat.lt_of_le_of_lt (power_le_product B qs hlarge)
    (same_owner_window_product_lt h hb hp hr hpr hlate hJ qs hn hprime howner j k hslot)

/-- Removing the product exponent fails in an actual n=466 history;
the actual ownership and chronology are independently checked in Python. -/
theorem single_factor_falsifier :
    ([3,5,31] : List Nat).prod = 465 ∧
    5*(7*13)+1*(13-7) = 461 ∧
    461 < 465 ∧
    (∀ q ∈ ([3,5,31] : List Nat), q ∣ 466-1) := by decide

theorem late_target_zero_factor : determinant 43 1 2 3 0 0 = 0 := by decide

theorem empty_window_boundary : (windowFactors 466 1 7 13 0).prod = 1 := by decide

#print axioms shifted_determinant_ne
#print axioms determinant_bounds
#print axioms balance_dvd_distance
#print axioms common_label_dvd_determinant
#print axioms determinant_same_difference
#print axioms window_factor_bounds
#print axioms common_label_dvd_window
#print axioms same_owner_window_product_lt
#print axioms same_owner_window_power_lt
#print axioms single_factor_falsifier
#print axioms late_target_zero_factor
#print axioms empty_window_boundary
end Erdos460.OwnerWindow
