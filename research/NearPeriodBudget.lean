import PrimeTicket

/-! A fixed acquired prime and period identify ONE target translate.
Distinct primary primes in that group divide this same integer; its bit
length pays their entire separated weighted mass. No sieve or asymptotic
statement is assumed here. Summing groups and a uniform interval sieve are
separate written analytic steps. -/
namespace Erdos460.NearPeriodBudget
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeTicket

set_option maxHeartbeats 0

/-- Fixed prime and hit determine the slot, so distinct actual rows at one
hit cannot repeat their primary prime. -/
theorem hit_slot_unique {n p j k : Nat} (hp : 0 < p)
    (hh : hit n p j = hit n p k) : j = k := by
  have hm : j*p = k*p := by unfold hit at hh; omega
  exact Nat.eq_of_mul_eq_mul_right hp hm

/-- Every primary prime in a fixed-hit group divides the same translate. -/
theorem fixed_hit_primary_dvd {n p j a : Nat}
    (hj : j < n/p) (hh : hit n p j = a) : p ∣ n-a := by
  rw [← hh,hit_factor hj]
  exact Nat.dvd_mul_right _ _

/-- A single integer supplies the complete divisor budget, without
counting one copy of log2(m) for each primary prime. -/
theorem separated_divisor_budget {m T D : Nat} (ps : List Nat)
    (w : Nat → Nat) (hm : 0 < m)
    (hp : ∀ p ∈ ps, Prime p) (hn : ps.Nodup)
    (hd : ∀ p ∈ ps, p ∣ m)
    (hsep : ∀ p ∈ ps, T ≤ p)
    (hw : ∀ p ∈ ps, p*w p ≤ D*p.log2) :
    T*sumBy w ps ≤ D*m.log2 := by
  have hsum (xs : List Nat) (hsub : ∀ p ∈ xs, p ∈ ps) :
      T*sumBy w xs ≤ D*sumBy Nat.log2 xs := by
    induction xs with
    | nil => simp [sumBy]
    | cons p xs ih =>
      have hhead : T*w p ≤ D*p.log2 :=
        Nat.le_trans (Nat.mul_le_mul_right (w p) (hsep p (hsub p (by simp))))
          (hw p (hsub p (by simp)))
      have htail := ih (fun r hr => hsub r (by simp [hr]))
      simp only [sumBy,Nat.mul_add]
      exact Nat.add_le_add hhead htail
  have hfilter : ps.filter (fun p => decide (p ∣ m)) = ps := by
    apply List.filter_eq_self.mpr
    intro p hp'
    exact decide_eq_true (hd p hp')
  have hbits := divisor_bits ps hm hp hn
  rw [hfilter] at hbits
  exact Nat.le_trans (hsum ps (fun _ h => h)) (Nat.mul_le_mul_left D hbits)

/-- Actual Legal rows sharing q and k all hit tau(q)+k*q. Across every
dyadic block together, their distinct primary-prime weights have ONE
translate-height budget. Initial anchors are already excluded by Legal.
The ledger itself is not needed beyond the supplied actual Legal facts. -/
theorem fixed_period_budget {n Z sep D q k : Nat} {tau : Nat → Nat}
    (ps : List Nat) (slot w : Nat → Nat)
    (ha : tau q+k*q < n) (hp : ∀ p ∈ ps, Prime p) (hn : ps.Nodup)
    (hrows : ∀ p ∈ ps,
      Legal n Z sep tau (p,slot p) q ∧ slot p < n/p ∧
      hit n p (slot p) = tau q+k*q ∧ p*w p ≤ D*p.log2) :
    (sep*q)*sumBy w ps ≤ D*(n-(tau q+k*q)).log2 ∧
      (sep*q)*sumBy w ps ≤ D*n.log2 := by
  have hm : 0 < n-(tau q+k*q) := by omega
  have hb : (sep*q)*sumBy w ps ≤ D*(n-(tau q+k*q)).log2 := by
    apply separated_divisor_budget ps w hm hp hn
    · intro p hmem
      obtain ⟨_hl,hj,hh,_hw⟩ := hrows p hmem
      exact fixed_hit_primary_dvd hj hh
    · intro p hmem
      obtain ⟨⟨_hq,_hne,_hdiv,_hZ,_hpositive,_hbefore,hs⟩,_⟩ := hrows p hmem
      omega
    · intro p hmem
      exact (hrows p hmem).2.2.2
  have hlog : (n-(tau q+k*q)).log2 ≤ n.log2 :=
    (Nat.le_log2 (by omega : n ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega : n-(tau q+k*q) ≠ 0))
        (Nat.sub_le n (tau q+k*q)))
  exact ⟨hb,Nat.le_trans hb (Nat.mul_le_mul_left D hlog)⟩

/-- Four copies of the genuine n13 row's primary5 would defeat its
fixed-hit bound. The Nodup hypothesis cannot be erased. -/
theorem repeated_primary_falsifier :
    5 ∣ 10 ∧ 2 < 5 ∧ 5*2 ≤ 5*Nat.log2 5 ∧
      5*Nat.log2 10 < 2*sumBy (fun _ => 2) [5,5,5,5] := by decide

#print axioms hit_slot_unique
#print axioms fixed_hit_primary_dvd
#print axioms separated_divisor_budget
#print axioms fixed_period_budget
#print axioms repeated_primary_falsifier

end Erdos460.NearPeriodBudget
