import OwnerProfile

set_option autoImplicit false

/-! Exact first-slot owner arithmetic at one endpoint.
All incidence and chronology statements refer to the actual acquisition
ledger. No supply estimate or weighted owner-cover inequality is assumed
or concluded here. -/

namespace Erdos460.FirstSlotOwner
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerProfile

theorem first_slot_balance {n b p : Nat} (hb : b ≤ n%p) :
    n-b = p*(n/p) + (n%p-b) := by
  have he := Nat.div_add_mod n p
  omega

/-- An owner divisor also incident to the first quotient divides the
small positive remainder gap. -/
theorem first_slot_gap_dvd {n b p q : Nat} (hb : b ≤ n%p)
    (howner : q ∣ n-b) (hquotient : q ∣ n/p) :
    q ∣ n%p-b := by
  have hd := Nat.dvd_sub howner (Nat.dvd_mul_left_of_dvd hquotient p)
  have he := first_slot_balance hb
  have hs : n-b-p*(n/p) = n%p-b := by omega
  rwa [hs] at hd

theorem actual_first_slot_label_gap {n b p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hbr : b ≤ n%p)
    (hq : Prime q) (howner : tau q = b) (hquotient : q ∣ n/p) :
    q ∣ n%p-b := by
  have hi := h.incidence q hq (by have := hb.1; omega : tau q < n)
  rw [howner] at hi
  exact first_slot_gap_dvd hbr hi hquotient

/-- The full product of distinct actual labels at a single owner and
first-slot row fits inside the remainder gap. Lateness is not needed for
this bound; the stronger conclusion therefore also applies to late rows. -/
theorem first_slot_owner_product_cap {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : 0 < p)
    (hbr : b < n%p) (qs : List Nat) (hnd : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hquotient : ∀ q ∈ qs, q ∣ n/p) :
    qs.prod ∣ n%p-b ∧ qs.prod ≤ n%p-b ∧ n%p-b < p-b := by
  have hd : qs.prod ∣ n%p-b := prime_product_dvd qs hnd hprime (by
    intro q hq
    exact actual_first_slot_label_gap h hb (by omega) (hprime q hq)
      (howner q hq) (hquotient q hq))
  have hle := Nat.le_of_dvd (by omega : 0 < n%p-b) hd
  have hrem := Nat.mod_lt n hp
  exact ⟨hd,hle,by omega⟩

theorem first_slot_owner_power_cap {n b p B : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : 0 < p)
    (hbr : b < n%p) (qs : List Nat) (hnd : qs.Nodup)
    (hprime : ∀ q ∈ qs, Prime q) (howner : ∀ q ∈ qs, tau q = b)
    (hquotient : ∀ q ∈ qs, q ∣ n/p) (hlarge : ∀ q ∈ qs, B ≤ q) :
    B^qs.length ≤ n%p-b ∧ B^qs.length < p-b := by
  have hc := first_slot_owner_product_cap h hb hp hbr qs hnd hprime howner hquotient
  have hl := Nat.le_trans (power_le_product B qs hlarge) hc.2.1
  exact ⟨hl,Nat.lt_of_le_of_lt hl hc.2.2⟩

/-- At a selected owner, a late target prime is coprime to the owner mark. -/
theorem late_owner_coprime {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) : Nat.Coprime (n-b) p := by
  have hfree := late_not_owner_dvd h hb hp hlate
  rcases hp.2 (Nat.gcd (n-b) p) (Nat.gcd_dvd_right _ _) with h1 | he
  · exact h1
  · have hd : p ∣ n-b := by
      rw [← he]
      exact Nat.gcd_dvd_left _ _
    exact False.elim (hfree hd)

/-- Exact prime-power identity for the canonical owner-edge test.
The target prime can be cancelled because it is genuinely late. -/
theorem first_slot_owner_gcd {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) (hbr : b ≤ n%p) :
    Nat.gcd (n-b) (n/p) = Nat.gcd (n-b) (n%p-b) := by
  have hcop := late_owner_coprime h hb hp hlate
  calc
    Nat.gcd (n-b) (n/p) = Nat.gcd (n-b) (p*(n/p)) :=
      (Nat.gcd_mul_right_right_of_gcd_eq_one hcop).symm
    _ = Nat.gcd (n-b) (n%p-b) := by
      rw [first_slot_balance hbr, Nat.gcd_self_add_left, Nat.gcd_add_self_left,
        Nat.gcd_comm]

/-- Any divisor of the actual owner mark, including a prime power, is
incident to the quotient exactly when it divides the small remainder gap. -/
theorem first_slot_owner_divisor_iff {n b p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) (hbr : b ≤ n%p) (hq : q ∣ n-b) :
    q ∣ n/p ↔ q ∣ n%p-b := by
  have hg := first_slot_owner_gcd h hb hp hlate hbr
  constructor
  · intro ht
    have hd := Nat.dvd_gcd hq ht
    rw [hg] at hd
    exact Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
  · intro hr
    have hd := Nat.dvd_gcd hq hr
    rw [← hg] at hd
    exact Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)

/-- The actual owner adjacency is a small shifted-remainder GCD test.
This equivalence neither invents owner labels nor forgets synchronization. -/
theorem first_slot_owner_edge_iff {n b p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : Fresh n tau b) (hp : Prime p)
    (hlate : b < tau p) (hbr : b ≤ n%p) :
    (∃ q, Prime q ∧ tau q = b ∧ q ∣ n/p) ↔
      1 < Nat.gcd (n-b) (n%p-b) := by
  rw [← first_slot_owner_gcd h hb hp hlate hbr]
  constructor
  · rintro ⟨q,hq,howner,hquotient⟩
    have hi := h.incidence q hq (by have := hb.1; omega : tau q < n)
    rw [howner] at hi
    have hd := Nat.dvd_gcd hi hquotient
    have hpos : 0 < Nat.gcd (n-b) (n/p) :=
      Nat.gcd_pos_of_pos_left _ (by have := hb.1; omega)
    have hle := Nat.le_of_dvd hpos hd
    have := hq.1
    omega
  · intro hg
    obtain ⟨q,hq,hqg⟩ := prime_factor hg
    have hqM := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqT := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have howner := ((ledger_to_schedule h).owns q hq b hb.1).mpr ⟨hb,hqM⟩
    exact ⟨q,hq,howner,hqT⟩

/-- A rough, seed-free, genuinely late first occurrence has an actual
positive earlier owner. Its blocker fits in the same small remainder gap. -/
theorem first_slot_positive_blocker {n p Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hnotdiv : ¬ p ∣ n)
    (hlate : n%p < tau p)
    (hrough : ∀ q, Prime q → q ∣ n/p → Z < q)
    (hseed : ∀ q, Prime q → q ∣ n/p → ¬ q ∣ n) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ n/p ∧ Z < q ∧
      0 < tau q ∧ tau q < n%p ∧ Fresh n tau (tau q) ∧
      q ∣ n%p-tau q ∧ q ≤ n%p-tau q ∧ n%p-tau q < p-tau q ∧ ¬ q ∣ n := by
  have hpp : 0 < p := by have := hp.1; omega
  have hdn : n%p < n := Nat.lt_of_lt_of_le hlate (h.bounded p)
  have hpn : p ≤ n := by
    by_cases hh : p ≤ n
    · exact hh
    · have hm := Nat.mod_eq_of_lt (by omega : n < p)
      omega
  have hj : 0 < n/p := Nat.div_pos hpn hpp
  have hpos : 0 < n%p := by
    by_cases hz : n%p = 0
    · exact False.elim (hnotdiv (Nat.dvd_of_mod_eq_zero hz))
    · omega
  obtain ⟨q,hq,hne,hqc,hqZ,hqt,hs⟩ := cofactor_seed_or_positive (j:=0)
    h hp hj
    (by simpa only [hit,Nat.zero_mul,Nat.add_zero] using hpos)
    (by simpa only [hit,Nat.zero_mul,Nat.add_zero] using hdn)
    (by simpa only [hit,Nat.zero_mul,Nat.add_zero] using hlate)
    (fun q hq hqc => hrough q hq (by simpa only [cofactor,Nat.sub_zero] using hqc))
  simp only [cofactor,Nat.sub_zero] at hqc
  simp only [hit,Nat.zero_mul,Nat.add_zero] at hqt
  rcases hs with ⟨_,hqn,_⟩ | ⟨hpositive,hqn⟩
  · exact False.elim (hseed q hq hqc hqn)
  · have hqnlt : tau q < n := by omega
    have hf := (((ledger_to_schedule h).owns q hq (tau q) hqnlt).mp rfl).1
    have hgap := actual_first_slot_label_gap h hf (by omega) hq rfl hqc
    have hle := Nat.le_of_dvd (by omega : 0 < n%p-tau q) hgap
    have hrem := Nat.mod_lt n hpp
    exact ⟨q,hq,hne,hqc,hqZ,hpositive,hqt,hf,hgap,hle,by omega,hqn⟩

private theorem prime_finite_check (p : Nat) (hp : 1 < p)
    (hc : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) : Prime p := by
  refine ⟨hp,fun d hd => ?_⟩
  have hl := Nat.le_of_dvd (by omega : 0 < p) hd
  exact hc ⟨d,by omega⟩ hd

private theorem prime_five : Prime 5 :=
  prime_finite_check 5 (by decide) (by decide)

private theorem prime_eleven : Prime 11 :=
  prime_finite_check 11 (by decide) (by decide)

/-- A nonempty actual first-slot fiber attains the non-strict product cap.
No full finite greedy simulation is used: the exact schedule implies that
offset one owns 5, and synchronization forces 11 to be later than offset six. -/
theorem actual_first_slot_control {tau : Nat → Nat} (h : Ledger 61 tau) :
    Fresh 61 tau 1 ∧ tau 5 = 1 ∧ 6 < tau 11 ∧
      5 ∣ 61/11 ∧ 5 = 61%11-1 := by
  have hs := ledger_to_schedule h
  have hf : Fresh 61 tau 1 := (schedule_to_greedy hs 1).mpr ⟨by decide,by
    intro a ha _
    have he : a=0 := by omega
    subst a
    decide⟩
  have ho : tau 5 = 1 := (hs.owns 5 prime_five 1 (by decide)).mpr ⟨hf,by decide⟩
  have hlate : 6 < tau 11 := by
    by_cases hlt : 6 < tau 11
    · exact hlt
    · have hi := h.incidence 11 prime_eleven (by omega : tau 11 < 61)
      have hsmall : ∀ t : Fin 6, ¬ 11 ∣ 61-t.val := by decide
      by_cases ht : tau 11 < 6
      · exact False.elim (hsmall ⟨tau 11,ht⟩ hi)
      · have he : tau 11 = 6 := by omega
        have hd : 5 ∣ 61-tau 11 := by rw [he]; decide
        have hh := h.synchrony 11 5 prime_eleven prime_five (by omega) hd
        omega
  exact ⟨hf,ho,hlate,by decide,by decide⟩

theorem first_slot_nonvacuous :
    ∃ tau, Ledger 61 tau ∧ Fresh 61 tau 1 ∧ tau 5 = 1 ∧ 6 < tau 11 ∧
      5 ∣ 61/11 ∧ 5 = 61%11-1 := by
  obtain ⟨tau,h,_⟩ := ledger_exists_unique 61
  exact ⟨tau,h,actual_first_slot_control h⟩

/-- The product bound cannot be strengthened from ≤ to <. -/
theorem strict_cap_falsifier : ¬ ([5] : List Nat).prod < 61%11-1 := by decide

/-- Repeated labels are not independent prime factors of the small gap. -/
theorem duplicate_label_falsifier :
    61%11-1 < ([5,5] : List Nat).prod ∧ 5 ∣ 61/11 ∧ 5 ∣ 61-1 := by decide

/-- A zero first remainder cannot carry the positive-gap bound. -/
theorem zero_remainder_falsifier :
    3 ∣ 6/2 ∧ 3 ∣ 6-0 ∧ ¬ 3 ≤ 6%2-0 := by decide

/-- At equality b=n%p, cancelling an already-owned p changes the GCD. -/
theorem late_coprime_falsifier :
    Nat.gcd (43-1) (43/2) = 21 ∧
      Nat.gcd (43-1) (43%2-1) = 42 := by decide

#print axioms first_slot_balance
#print axioms first_slot_gap_dvd
#print axioms actual_first_slot_label_gap
#print axioms first_slot_owner_product_cap
#print axioms first_slot_owner_power_cap
#print axioms late_owner_coprime
#print axioms first_slot_owner_gcd
#print axioms first_slot_owner_divisor_iff
#print axioms first_slot_owner_edge_iff
#print axioms first_slot_positive_blocker
#print axioms actual_first_slot_control
#print axioms first_slot_nonvacuous
#print axioms strict_cap_falsifier
#print axioms duplicate_label_falsifier
#print axioms zero_remainder_falsifier
#print axioms late_coprime_falsifier

end Erdos460.FirstSlotOwner

