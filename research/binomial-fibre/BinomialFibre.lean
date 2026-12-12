import LabelMultiplicity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Basic

set_option warningAsError true

namespace Erdos460.BinomialFibre
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts

/-- A legal row lies at a positive integral period after its ACTUAL owner.
The target divides the owner's quotient minus that period. -/
theorem legal_period {n Z R q : Nat} {tau : Nat → Nat} {r : Row}
    (h : Ledger n tau) (hj : r.2 < n/r.1)
    (hd : hit n r.1 r.2 < n) (hp : Erdos460.Acquisition.Prime r.1)
    (hl : Legal n Z R tau r q) :
    ∃ t : Nat, 0<t ∧ hit n r.1 r.2 = tau q + q*t ∧
      t < (n-tau q)/q ∧ r.1 ∣ (n-tau q)/q-t := by
  have hprog := legal_owner_progression h hj hd hl
  obtain ⟨hq,hne,_,_,_,hb,_⟩ := hl
  have hq0 : 0<q := by have := hq.1; omega
  obtain ⟨t,ht⟩ := hprog
  have ht0 : 0<t := by
    by_contra hh
    have he : t=0 := by omega
    simp [he] at ht
    omega
  have hEq : hit n r.1 r.2 = tau q+q*t := by omega
  have hdiv := h.incidence q hq (by omega : tau q<n)
  have hM : q*((n-tau q)/q)=n-tau q := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hdiv
  have hlt : t<(n-tau q)/q := by
    by_contra hh
    have hc := Nat.mul_le_mul_left q (show (n-tau q)/q≤t by omega)
    omega
  have he : n-hit n r.1 r.2 = q*((n-tau q)/q-t) := by
    rw [Nat.mul_sub,hM]
    omega
  have hpd : r.1 ∣ n-hit n r.1 r.2 := by
    rw [hit_factor hj]
    exact Nat.dvd_mul_right _ _
  rw [he] at hpd
  refine ⟨t,ht0,hEq,hlt,?_⟩
  exact (prime_coprime_distinct hp hq (Ne.symm hne)).dvd_of_dvd_mul_left hpd

theorem prime_mathlib {p : Nat} (h : Erdos460.Acquisition.Prime p) : Nat.Prime p :=
  Nat.prime_def.mpr ⟨by have := h.1; omega,h.2⟩

/-- A factor in a consecutive descending block divides its product. -/
theorem dvd_desc_block {p m i H : Nat} (hi : i<H) (hd : p∣m-i) :
    p∣m.descFactorial H := by
  induction H with
  | zero => omega
  | succ H ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : i=H
    · subst i
      exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

/-- Large prime factors survive the denominator cancellation exactly. -/
theorem prime_dvd_block_choose {p m i H : Nat}
    (hp : Nat.Prime p) (hH : H<p) (hi : i<H) (hd : p∣m-i) :
    p∣m.choose H := by
  have hh := dvd_desc_block hi hd
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact (hp.dvd_mul.mp hh).resolve_left
    (fun h => (not_le_of_gt hH) ((hp.dvd_factorial).mp h))

/-- Distinct target primes combine without assuming distinct periods. -/
theorem prime_product_dvd (ps : List Nat) (m : Nat)
    (hn : ps.Nodup) (hp : ∀ p∈ps, Nat.Prime p)
    (hd : ∀ p∈ps, p∣m) : ps.prod∣m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have hprime := hp p (by simp)
    have hc : p.Coprime ps.prod := by
      apply hprime.coprime_iff_not_dvd.mpr
      intro h
      have hex : ∃ q∈ps, p∣q := by
        clear hnot hnd ih hd hp hn
        induction ps with
        | nil => simpa using hprime.not_dvd_one h
        | cons q qs ih =>
          rw [List.prod_cons] at h
          rcases hprime.dvd_mul.mp h with hq|hqs
          · exact ⟨q,by simp,hq⟩
          · obtain ⟨r,hr,hd⟩ := ih hqs
            exact ⟨r,by simp [hr],hd⟩
      obtain ⟨q,hq,hdq⟩ := hex
      have hEq := (hp q (by simp [hq])).eq_one_or_self_of_dvd p hdq
      rcases hEq with he|he
      · exact hprime.ne_one he
      · exact hnot (he.symm ▸ hq)
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (by simp))
      (ih hnd (fun q hq => hp q (by simp [hq])) (fun q hq => hd q (by simp [hq])))

/-- An arbitrary interval of occupied periods (A,A+H] compresses to
one binomial coefficient. No requirement that the occupied periods
are consecutive, nor that their target primes have different periods. -/
theorem fibre_product_dvd_choose {n Z R q A H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row)
    (hn : (rows.map Prod.fst).Nodup)
    (hrows : ∀ r∈rows, Erdos460.Acquisition.Prime r.1 ∧ H<r.1 ∧
      r.2<n/r.1 ∧ hit n r.1 r.2<n ∧ Legal n Z R tau r q ∧
      ∃ t, A<t ∧ t≤A+H ∧ hit n r.1 r.2=tau q+q*t) :
    (rows.map Prod.fst).prod ∣ (((n-tau q)/q-A-1).choose H) := by
  apply prime_product_dvd _ _ hn
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact prime_mathlib (hrows r hr).1
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hp,hlarge,hj,hd,hl,t,htA,htH,he⟩ := hrows r hr
    obtain ⟨s,_,he',hs,hps⟩ := legal_period h hj hd hp hl
    have hq : 0<q := by have := hl.1.1; omega
    have hmul : q*t=q*s := by omega
    have hts : t=s := Nat.eq_of_mul_eq_mul_left hq hmul
    subst s
    let i := t-A-1
    have hi : i<H := by dsimp [i]; omega
    have hEq : (n-tau q)/q-A-1-i=(n-tau q)/q-t := by dsimp [i]; omega
    apply prime_dvd_block_choose (prime_mathlib hp) hlarge hi
    rwa [hEq]

theorem power_le_prod (P : Nat) (ps : List Nat)
    (h : ∀ p∈ps,P≤p) : P^ps.length≤ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons,List.prod_cons,Nat.pow_succ]
    rw [Nat.mul_comm (P^ps.length)]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

/-- The capacity is factorial-normalized rather than a product of
uncompressed quotient marks. H must fit strictly before the unit. -/
theorem fibre_factorial_capacity {n Z R q A H P : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Row)
    (hn : (rows.map Prod.fst).Nodup)
    (hfit : H≤(n-tau q)/q-A-1)
    (hrows : ∀ r∈rows, Erdos460.Acquisition.Prime r.1 ∧ H<r.1 ∧
      r.2<n/r.1 ∧ hit n r.1 r.2<n ∧ Legal n Z R tau r q ∧
      ∃ t, A<t ∧ t≤A+H ∧ hit n r.1 r.2=tau q+q*t)
    (hP : ∀ r∈rows,P≤r.1) :
    P^rows.length * H.factorial ≤ ((n-tau q)/q-A-1)^H := by
  let m := (n-tau q)/q-A-1
  have hp := fibre_product_dvd_choose h rows hn hrows
  have hle := Nat.le_of_dvd (Nat.choose_pos hfit) hp
  have hpow := power_le_prod P (rows.map Prod.fst) (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact hP r hr)
  rw [List.length_map] at hpow
  have h1 : P^rows.length≤m.choose H := hpow.trans hle
  calc
    P^rows.length*H.factorial ≤ m.choose H*H.factorial :=
      Nat.mul_le_mul_right _ h1
    _ = m.descFactorial H := by rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ m^H := Nat.descFactorial_le_pow _ _

/-- A small target can cancel in the denominator: p=3 divides the
block starting at 6, but does not divide choose(6,3)=20. -/
theorem small_target_cancellation : 3∣(6:Nat) ∧ ¬3∣(6:Nat).choose 3 := by decide

#print axioms legal_period
#print axioms prime_dvd_block_choose
#print axioms prime_product_dvd
#print axioms fibre_product_dvd_choose
#print axioms fibre_factorial_capacity
#print axioms small_target_cancellation

/-- A clipped period horizon, preserving actual owner time and the
strict positive quotient. -/
def horizon (n b q J P : Nat) : Nat :=
  min ((n-b)/q-1) ((2*J*P-b)/q)

/-- The original dyadic target block supplies the period window
automatically. The target is larger than the entire window. -/
theorem dyadic_period_range {n Z R q J P : Nat} {tau : Nat → Nat} {r : Row}
    (h : Ledger n tau) (hJq : 2*J<q) (hP : 0<P)
    (hp : Erdos460.Acquisition.Prime r.1)
    (hband : P≤r.1 ∧ r.1≤2*P)
    (hslot : r.2<J ∧ r.2<n/r.1)
    (hd : hit n r.1 r.2<n) (hl : Legal n Z R tau r q) :
    horizon n (tau q) q J P < r.1 ∧
      ∃ t, 0<t ∧ t≤horizon n (tau q) q J P ∧
        hit n r.1 r.2=tau q+q*t := by
  have hq : 0<q := by have := hl.1.1; omega
  have hp0 : 0<r.1 := by have := hp.1; omega
  obtain ⟨t,ht,he,hM,_⟩ := legal_period h hslot.2 hd hp hl
  have hm := Nat.mod_lt n hp0
  have hmul : (r.2+1)*r.1 ≤ J*(2*P) :=
    Nat.mul_le_mul (by omega) hband.2
  have hrow : hit n r.1 r.2<2*J*P := by
    unfold hit
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have heq : J*(2*P)=2*J*P := by ac_rfl
    omega
  have hbound : (2*J*P-tau q)/q<P := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have hmul := Nat.mul_lt_mul_of_pos_right hJq hP
    rw [Nat.mul_comm q P] at hmul
    omega
  constructor
  · exact lt_of_le_of_lt (Nat.min_le_right _ _) (hbound.trans_le hband.1)
  · refine ⟨t,ht,?_ ,he⟩
    unfold horizon
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_comm t q]
    omega

/-- Direct specialization to the original assignment fibres. Distinct
targets are proved by the parent, not a new assumption on those fibres. -/
theorem assigned_dyadic_factorial_capacity {n Z R J q P : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hJ : J≤Z) (hJq : 2*J<q) (hP : 0<P)
    (rows : List Row) (hnd : rows.Nodup) (sigma : Row → Nat)
    (hslots : ∀ r∈rows, r.2<J ∧ r.2<n/r.1)
    (hlegal : ∀ r∈rows, Legal n Z R tau r (sigma r))
    (hstrict : ∀ r∈rows, hit n r.1 r.2<n)
    (hprime : ∀ r∈rows, Erdos460.Acquisition.Prime r.1)
    (hband : ∀ r∈rows, P≤r.1 ∧ r.1≤2*P) :
    let H := horizon n (tau q) q J P
    P^(Erdos460.LabelMultiplicity.labelFibres sigma rows q).length * H.factorial ≤
      ((n-tau q)/q-1)^H := by
  dsimp
  apply fibre_factorial_capacity (A:=0) h
  · exact Erdos460.LabelMultiplicity.assigned_targets_nodup hJ rows hnd sigma hslots hlegal q
  · simp [horizon]
  · intro r hr
    obtain ⟨hr',he⟩ := List.mem_filter.mp hr
    have hqeq : sigma r=q := of_decide_eq_true he
    have hl := hlegal r hr'
    rw [hqeq] at hl
    obtain ⟨hH,t,ht,htH,hEq⟩ := dyadic_period_range h hJq hP
      (hprime r hr') (hband r hr') (hslots r hr') (hstrict r hr') hl
    exact ⟨hprime r hr',hH,(hslots r hr').2,hstrict r hr',hl,t,ht,by simpa using htH,hEq⟩
  · intro r hr
    exact (hband r (List.mem_filter.mp hr).1).1

/-- If the compressed capacity is below the threshold for K+1 targets,
then the fibre cannot be heavy. -/
theorem cap_of_factorial_threshold {P H m count K : Nat}
    (hP : 1≤P) (hcap : P^count*H.factorial≤m^H)
    (hthreshold : m^H<P^(K+1)*H.factorial) : count≤K := by
  by_contra hh
  have hp := Nat.pow_le_pow_right hP (by omega : K+1≤count)
  have hm := Nat.mul_le_mul_right H.factorial hp
  omega

#print axioms dyadic_period_range
#print axioms assigned_dyadic_factorial_capacity
#print axioms cap_of_factorial_threshold

/-- Exact binomial capacity for a whole assigned dyadic fibre. This
can be strictly sharper than the factorial-power envelope. -/
theorem assigned_dyadic_choose_capacity {n Z R J q P : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hJ : J≤Z) (hJq : 2*J<q) (hP : 0<P)
    (rows : List Row) (hnd : rows.Nodup) (sigma : Row → Nat)
    (hslots : ∀ r∈rows, r.2<J ∧ r.2<n/r.1)
    (hlegal : ∀ r∈rows, Legal n Z R tau r (sigma r))
    (hstrict : ∀ r∈rows, hit n r.1 r.2<n)
    (hprime : ∀ r∈rows, Erdos460.Acquisition.Prime r.1)
    (hband : ∀ r∈rows, P≤r.1 ∧ r.1≤2*P) :
    P^(Erdos460.LabelMultiplicity.labelFibres sigma rows q).length ≤
      ((n-tau q)/q-1).choose (horizon n (tau q) q J P) := by
  let fs := Erdos460.LabelMultiplicity.labelFibres sigma rows q
  let H := horizon n (tau q) q J P
  have hdiv := fibre_product_dvd_choose (A:=0) (H:=H) h fs
    (Erdos460.LabelMultiplicity.assigned_targets_nodup hJ rows hnd sigma hslots hlegal q)
    (by
      intro r hr
      obtain ⟨hr',he⟩ := List.mem_filter.mp hr
      have hqeq : sigma r=q := of_decide_eq_true he
      have hl := hlegal r hr'
      rw [hqeq] at hl
      obtain ⟨hH,t,ht,htH,hEq⟩ := dyadic_period_range h hJq hP
        (hprime r hr') (hband r hr') (hslots r hr') (hstrict r hr') hl
      exact ⟨hprime r hr',hH,(hslots r hr').2,hstrict r hr',hl,t,ht,by simpa using htH,hEq⟩)
  simp only [Nat.sub_zero] at hdiv
  have hfit : H≤(n-tau q)/q-1 := Nat.min_le_left _ _
  have hprod := Nat.le_of_dvd (Nat.choose_pos hfit) hdiv
  have hp := power_le_prod P (fs.map Prod.fst) (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact (hband r (List.mem_filter.mp hr).1).1)
  rw [List.length_map] at hp
  exact hp.trans hprod

/-- The entropy test removes a label from the heavy class without
assuming that its owner is distinct from any other label's owner. -/
theorem choose_capacity_not_heavy {P m H c K : Nat}
    (hP : 1≤P) (h : P^c≤m.choose H)
    (ht : m.choose H<P^(K+1)) : c≤K := by
  by_contra hh
  exact (not_le_of_gt ht) ((Nat.pow_le_pow_right hP (by omega : K+1≤c)).trans h)

/-- A direct same-block retirement theorem, using the original
assignment and label inventory. The arithmetic threshold is explicit,
not claimed to follow uniformly from the bounded greedy cost. -/
theorem dyadic_retirement_of_choose {n Z R D J P K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : 0<n) (hR : 0<R) (hz : R≤Z)
    (hJ : 2*J≤Z) (hP : 0<P)
    (rows : List Row) (hnd : rows.Nodup) (sigma : Row → Nat) (w : Row → Nat)
    (qs : List Nat) (hqs : qs.Nodup)
    (hcomplete : ∀ r∈rows, sigma r∈qs)
    (hslots : ∀ r∈rows, r.2<J ∧ r.2<n/r.1)
    (hlegal : ∀ r∈rows, Legal n Z R tau r (sigma r))
    (hstrict : ∀ r∈rows, hit n r.1 r.2<n)
    (hprime : ∀ r∈rows, Erdos460.Acquisition.Prime r.1)
    (hband : ∀ r∈rows, P≤r.1 ∧ r.1≤2*P)
    (hweight : ∀ r∈rows, r.1≤n ∧ r.1*w r≤D*r.1.log2)
    (hthreshold : ∀ q∈qs, 2*J<q →
      ((n-tau q)/q-1).choose (horizon n (tau q) q J P)<P^(K+1)) :
    R*mass w (fun _ => true) rows≤K*(8*D*n.log2) := by
  apply Erdos460.LabelMultiplicity.bounded_assignment_multiplicity hn hR hz rows sigma w qs hqs K hcomplete
  · intro q hq
    by_cases hlarge : 2*J<q
    · have hc := assigned_dyadic_choose_capacity h (by omega : J≤Z) hlarge hP rows hnd sigma hslots hlegal hstrict hprime hband
      exact choose_capacity_not_heavy (by omega : 1≤P) hc (hthreshold q hq hlarge)
    · have hempty : Erdos460.LabelMultiplicity.labelFibres sigma rows q=[] := by
        cases he : Erdos460.LabelMultiplicity.labelFibres sigma rows q with
        | nil => rfl
        | cons r rs =>
          have hr : r∈Erdos460.LabelMultiplicity.labelFibres sigma rows q := by simp [he]
          obtain ⟨hr',hσ⟩ := List.mem_filter.mp hr
          have hl := (hlegal r hr').2.2.2.1
          rw [of_decide_eq_true hσ] at hl
          omega
      simp [hempty]
  · intro r hr
    exact ⟨hlegal r hr,hweight r hr⟩

#print axioms assigned_dyadic_choose_capacity
#print axioms choose_capacity_not_heavy
#print axioms dyadic_retirement_of_choose

end Erdos460.BinomialFibre
