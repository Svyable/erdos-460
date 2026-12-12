import Init

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.MiddleCapacity

private theorem coprime_prod (q : Nat) (ps : List Nat)
    (hc : ∀ p ∈ ps, Nat.Coprime q p) : Nat.Coprime q ps.prod := by
  induction ps with
  | nil => exact Nat.coprime_one_right q
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (hc p (by simp)).mul_right (ih (fun x hx => hc x (by simp [hx])))

private theorem prod_dvd (ps : List Nat) (m : Nat)
    (hc : ps.Pairwise Nat.Coprime)
    (hd : ∀ p ∈ ps, p ∣ m) : ps.prod ∣ m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (coprime_prod p ps hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun x hx => hd x (by simp [hx])))

private theorem power_le_prod (s : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, s ≤ p) : s ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun x hx => h x (by simp [hx]))) (h p (by simp))

/-- Removing the actual blocking prime from a rejected mark leaves the
entire product of distinct delayed primes dividing its cofactor. -/
theorem cofactor_product_dvd {q m : Nat} (ps : List Nat)
    (hq : q ∣ m) (hc : ps.Pairwise Nat.Coprime)
    (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) : ps.prod ∣ m / q := by
  apply (Nat.dvd_div_iff_mul_dvd hq).mpr
  exact (coprime_prod q ps hqc).mul_dvd_of_dvd_of_dvd hq (prod_dvd ps m hc hd)

/-- A rejected offset cannot explain arbitrarily many large acquisitions:
the complete product, not merely a single largest prime, consumes height. -/
theorem cofactor_power_budget {q m s : Nat} (ps : List Nat)
    (_hq0 : 0 < q) (hm : 0 < m) (hq : q ∣ m)
    (hc : ps.Pairwise Nat.Coprime) (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) (hs : ∀ p ∈ ps, s ≤ p) :
    s ^ ps.length ≤ m / q := by
  have hm' : 0 < m / q := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := Nat.div_mul_cancel hq
    rw [hz, Nat.zero_mul] at he
    omega
  exact Nat.le_trans (power_le_prod s ps hs)
    (Nat.le_of_dvd hm' (cofactor_product_dvd ps hq hc hqc hd))

/-- Every later odd hit of a blocker q owned at b occupies exactly one
positive slot k in its progression. This is exact, not a density bound. -/
theorem blocker_slot {n b d q D : Nat}
    (hq : 0 < q) (hc : Nat.Coprime 2 q) (hbd : b < d)
    (hdD : d ≤ D) (hDn : D < n)
    (hbodd : b % 2 = 1) (hdodd : d % 2 = 1)
    (hqb : q ∣ n-b) (hqd : q ∣ n-d) :
    ∃ k, 0 < k ∧ k ≤ (D-b)/(2*q) ∧ d = b+2*q*k := by
  have he : n-b-(n-d)=d-b := by omega
  have hgap : q ∣ d-b := he ▸ Nat.dvd_sub hqb hqd
  have heven : 2 ∣ d-b := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd heven hgap
  have hk0 : 0 < k := by
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at hk
      omega
    · omega
  refine ⟨k,hk0,?_,by omega⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
  rw [Nat.mul_comm k, ← hk]
  omega

/-- The exact quotient in slot k is m-2k, where n-b=q*m. -/
theorem slot_cofactor {n b q m k : Nat}
    (hq : 0 < q) (h : n-b = q*m) :
    (n-(b+2*q*k))/q = m-2*k := by
  rw [← Nat.sub_sub, h]
  have he : 2*q*k = q*(2*k) := by
    rw [Nat.mul_comm 2 q, Nat.mul_assoc]
  rw [he, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hq]

private theorem aggregate (s : Nat) (slots : List Nat) (P : Nat → List Nat)
    (c : Nat → Nat) (h : ∀ j ∈ slots, s ^ (P j).length ≤ c j) :
    s ^ ((slots.map (fun j => (P j).length)).sum) ≤ (slots.map c).prod := by
  induction slots with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]
    exact Nat.mul_le_mul (h j (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- Global reuse capacity of one blocker across ALL its odd-hit slots.
Rows may reuse delayed primes across slots; this counts every incidence.
The right side is an explicit falling product of reduced marks. -/
theorem global_reuse_capacity {n b q m s D : Nat}
    (hq : 0 < q) (hqm : n-b = q*m) (hD : D < n)
    (P : Nat → List Nat)
    (hc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).Pairwise Nat.Coprime)
    (hqc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, Nat.Coprime q p)
    (hd : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, p ∣ n-(b+2*q*k))
    (hs : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, s ≤ p) :
    s ^ (((List.range' 1 ((D-b)/(2*q))).map (fun k => (P k).length)).sum)
      ≤ ((List.range' 1 ((D-b)/(2*q))).map (fun k => m-2*k)).prod := by
  apply aggregate
  intro k hk
  obtain ⟨i,hi,hki⟩ := List.mem_range'.mp hk
  have hkbound : k ≤ (D-b)/(2*q) := by simp at hki; omega
  have hkpos : 0 < k := by simp at hki; omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hkbound
  rw [Nat.mul_comm k] at hmul
  have hprod : 0 < 2*q*k := Nat.mul_pos (by omega) hkpos
  have hmark : 0 < n-(b+2*q*k) := by omega
  have he : n-(b+2*q*k) = q*(m-2*k) := by
    rw [← Nat.sub_sub, hqm, Nat.mul_sub_left_distrib]
    have h : 2*q*k = q*(2*k) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
    rw [h]
  have hqd : q ∣ n-(b+2*q*k) := by rw [he]; exact Nat.dvd_mul_right _ _
  have hb := cofactor_power_budget (P k) hq hmark hqd (hc k hk)
    (hqc k hk) (hd k hk) (hs k hk)
  rwa [slot_cofactor hq hqm] at hb

-- Distinct-hit forced reuse from PR #54, expressed in actual cofactor slots.
theorem reuse_slots_control :
    9699690-31 = 59*164401 ∧
    149 = 31+2*59*1 ∧ 1093 = 31+2*59*9 ∧
    79 ∣ 164401-2*1 ∧ 89 ∣ 164401-2*9 := by decide

/-- Convert a row's multiplicative height into an exact integer count.
The threshold s may be chosen separately for each scale. -/
theorem cofactor_count_cap {q m s R : Nat} (ps : List Nat)
    (hq : 0 < q) (hm : 0 < m) (hqd : q ∣ m)
    (hc : ps.Pairwise Nat.Coprime) (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) (hs : ∀ p ∈ ps, s ≤ p)
    (hs1 : 1 < s) (hR : m/q < s^(R+1)) : ps.length ≤ R := by
  have h := cofactor_power_budget ps hq hm hqd hc hqc hd hs
  by_cases hh : ps.length ≤ R
  · exact hh
  · have hp := Nat.pow_le_pow_right (by omega : 0 < s)
        (show R+1 ≤ ps.length by omega)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hp h) hR)

private theorem sum_lengths_le (slots : List Nat) (P : Nat → List Nat) (R : Nat)
    (h : ∀ k ∈ slots, (P k).length ≤ R) :
    (slots.map (fun k => (P k).length)).sum ≤ slots.length * R := by
  induction slots with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hk := h k (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    omega

/-- For a blocker q, the total count of delayed-prime incidences at
all its odd hit slots is capped by the number of slots times the
height budget R. No cross-prime injectivity is assumed. -/
theorem global_reuse_count {n b q m s D R : Nat}
    (hq : 0 < q) (hqm : n-b = q*m) (hD : D < n)
    (hs1 : 1 < s) (hR : m < s^(R+1))
    (P : Nat → List Nat)
    (hc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).Pairwise Nat.Coprime)
    (hqc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, Nat.Coprime q p)
    (hd : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, p ∣ n-(b+2*q*k))
    (hs : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, s ≤ p) :
    (((List.range' 1 ((D-b)/(2*q))).map (fun k => (P k).length)).sum)
      ≤ ((D-b)/(2*q))*R := by
  have h : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).length ≤ R := by
    intro k hk
    obtain ⟨i,hi,hki⟩ := List.mem_range'.mp hk
    have hkbound : k ≤ (D-b)/(2*q) := by simp at hki; omega
    have hkpos : 0 < k := by simp at hki; omega
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hkbound
    rw [Nat.mul_comm k] at hmul
    have hprod : 0 < 2*q*k := Nat.mul_pos (by omega) hkpos
    have hmark : 0 < n-(b+2*q*k) := by omega
    have he : n-(b+2*q*k) = q*(m-2*k) := by
      rw [← Nat.sub_sub, hqm, Nat.mul_sub_left_distrib]
      have heq : 2*q*k = q*(2*k) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
      rw [heq]
    have hqd : q ∣ n-(b+2*q*k) := by rw [he]; exact Nat.dvd_mul_right _ _
    apply cofactor_count_cap (P k) hq hmark hqd (hc k hk)
      (hqc k hk) (hd k hk) (hs k hk) hs1
    rw [slot_cofactor hq hqm]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hR
  simpa only [List.length_range'] using sum_lengths_le
    (List.range' 1 ((D-b)/(2*q))) P R h

-- Two forced delays at different slots are within the global capacity;
-- repeating a prime in the same row is not a valid pairwise hypothesis.
theorem repeated_prime_invalid : ¬ ([79,79] : List Nat).Pairwise Nat.Coprime := by decide

end Erdos460.MiddleCapacity

#print axioms Erdos460.MiddleCapacity.cofactor_product_dvd
#print axioms Erdos460.MiddleCapacity.cofactor_power_budget
#print axioms Erdos460.MiddleCapacity.blocker_slot
#print axioms Erdos460.MiddleCapacity.slot_cofactor
#print axioms Erdos460.MiddleCapacity.global_reuse_capacity
#print axioms Erdos460.MiddleCapacity.reuse_slots_control

#print axioms Erdos460.MiddleCapacity.cofactor_count_cap
#print axioms Erdos460.MiddleCapacity.global_reuse_count
#print axioms Erdos460.MiddleCapacity.repeated_prime_invalid
