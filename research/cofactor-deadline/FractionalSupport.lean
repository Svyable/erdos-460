import DeadlinePacking
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.FractionalSupport
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions
open Erdos460.DeadlineSupport Erdos460.DeadlineMass Erdos460.DeadlinePacking

def rsum {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  match xs with
  | [] => 0
  | a::as => f a + rsum as f

theorem rsum_nonneg {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ rsum xs f := by
  induction xs with
  | nil => change (0 : Rat) ≤ 0; decide
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    change 0 ≤ f a + rsum as f
    have h1 : (0 : Rat) + 0 ≤ f a + 0 := Rat.add_le_add_right.mpr ha
    have h2 : f a + 0 ≤ f a + rsum as f := Rat.add_le_add_left.mpr hb
    simpa only [Rat.add_zero] using Rat.le_trans h1 h2

theorem rsum_le {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ a ∈ xs, f a ≤ g a) : rsum xs f ≤ rsum xs g := by
  induction xs with
  | nil => change (0 : Rat) ≤ 0; decide
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    exact Rat.le_trans (Rat.add_le_add_right.mpr ha) (Rat.add_le_add_left.mpr hb)

theorem rsum_member {α : Type} (xs : List α) (f : α → Rat) {a : α}
    (ha : a ∈ xs) (h : ∀ b ∈ xs, 0 ≤ f b) : f a ≤ rsum xs f := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with he | ht
    · subst b
      have hz := rsum_nonneg bs f (fun c hc => h c (List.mem_cons_of_mem a hc))
      change f a ≤ f a + rsum bs f
      simpa only [Rat.add_zero] using (Rat.add_le_add_left.mpr hz : f a + 0 ≤ _)
    · have hi := ih ht (fun c hc => h c (List.mem_cons_of_mem b hc))
      have hb := h b (by simp)
      have hz : (0 : Rat) + rsum bs f ≤ f b + rsum bs f := Rat.add_le_add_right.mpr hb
      change f a ≤ f b + rsum bs f
      exact Rat.le_trans hi (by simpa only [Rat.zero_add] using hz)

theorem rsum_zero {α : Type} (xs : List α) : rsum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [rsum, ih, Rat.zero_add]

theorem rsum_add {α : Type} (xs : List α) (f g : α → Rat) :
    rsum xs (fun a => f a + g a) = rsum xs f + rsum xs g := by
  induction xs with
  | nil => change (0 : Rat) = 0 + 0; rw [Rat.zero_add]
  | cons a as ih =>
    change f a + g a + rsum as (fun a => f a + g a) =
      (f a + rsum as f) + (g a + rsum as g)
    rw [ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g a) (rsum as f), Rat.add_comm (g a) (rsum as f),
      Rat.add_assoc (rsum as f), ← Rat.add_assoc]

theorem rsum_flip {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    rsum xs (fun a => rsum ys (f a)) =
    rsum ys (fun b => rsum xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (rsum_zero ys).symm
  | cons a as ih =>
    change rsum ys (f a) + rsum as (fun a => rsum ys (f a)) =
      rsum ys (fun b => f a b + rsum as (fun a => f a b))
    rw [ih, rsum_add]

theorem rsum_recip (xs : List Nat) : rsum xs recip = harmonic xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change recip a + rsum as recip = recip a + harmonic as
    rw [ih]

theorem rsum_filter {α : Type} (xs : List α) (P : α → Bool) (f : α → Rat) :
    rsum (xs.filter P) f = rsum xs (fun a => if P a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : P a <;> simp [h, rsum, ih, Rat.zero_add]

/-- A row passing the anchor forces an earlier conflicting selected
row, or selection of itself (including the unit mark). -/
def RowSupport (n : Nat) (U : Nat → Prop) (d a : Nat) : Prop :=
  0 < a ∧ a < n ∧ a ≤ d ∧ U a ∧ (a = d ∨ ¬ Nat.Coprime (n-d) (n-a))

theorem row_support_valid {n d : Nat} {U : Nat → Prop}
    (hU : ∀ a, 0 < a → selected n a → U a)
    (hd : Candidate n d) : (Ticket.mk d (RowSupport n U d)).Valid n := by
  classical
  by_cases hs : selected n d
  · exact ⟨d,hd.1,hd.2.1,hs,⟨hd.1,hd.2.1,Nat.le_refl d,hU d hd.1 hs,Or.inl rfl⟩,Nat.le_refl d⟩
  · have hb : ∃ a, a < d ∧ selected n a ∧ ¬ Nat.Coprime (n-d) (n-a) := by
      apply Classical.byContradiction
      intro h
      apply hs
      apply (selected_greedy n d).mpr
      refine ⟨hd.2.1,?_⟩
      intro a ha hsa
      apply Classical.byContradiction
      intro hc
      exact h ⟨a,ha,hsa,hc⟩
    obtain ⟨a,ha,hsa,hc⟩ := hb
    have hp : 0 < a := by
      by_cases hz : a = 0
      · subst a
        exact False.elim (hc (by simpa using hd.2.2))
      · omega
    have han : a < n := by have := hd.2.1; omega
    exact ⟨a,hp,han,hsa,⟨hp,han,Nat.le_of_lt ha,hU a hp hsa,Or.inr hc⟩,Nat.le_of_lt ha⟩

structure Charge where
  ticket : Ticket
  credit : Rat

noncomputable def contribution (t : Charge) (a : Nat) : Rat :=
  open Classical in if t.ticket.support a then t.credit else 0

def totalCredit (ts : List Charge) : Rat := rsum ts Charge.credit
noncomputable def load (ts : List Charge) (a : Nat) : Rat :=
  rsum ts (fun t => contribution t a)

/-- Weak duality of reciprocal-cost support cover, directly over Rat.
The cap is per offset, not per prime or per ticket. -/
theorem fractional_bound {n : Nat} (ts : List Charge)
    (hv : ∀ t ∈ ts, t.ticket.Valid n ∧ 0 ≤ t.credit)
    (hc : ∀ a, 0 < a → a < n → selected n a → load ts a ≤ recip a) :
    totalCredit ts ≤ S n := by
  classical
  let xs := greedySupport n (selected n)
  have hm : ∀ a, a ∈ xs ↔ a < n ∧ 0 < a ∧ selected n a := by
    intro a
    simp [xs,greedySupport,List.mem_filter,List.mem_range]
  have hcredit : totalCredit ts ≤ rsum ts (fun t => rsum xs (contribution t)) := by
    apply rsum_le
    intro t ht
    obtain ⟨a,ha,han,hs,hat,_⟩ := (hv t ht).1
    have ham := (hm a).mpr ⟨han,ha,hs⟩
    have hn : ∀ b ∈ xs, 0 ≤ contribution t b := by
      intro b _
      unfold contribution
      split
      · exact (hv t ht).2
      · decide
    have h := rsum_member xs (contribution t) ham hn
    simpa [contribution,hat] using h
  rw [rsum_flip] at hcredit
  apply Rat.le_trans hcredit
  change rsum xs (load ts) ≤ harmonic xs
  rw [← rsum_recip]
  apply rsum_le
  intro a ha
  obtain ⟨han,hp,hs⟩ := (hm a).mp ha
  exact hc a hp han hs

noncomputable def residualCap (P : Nat → Prop) (a : Nat) : Rat :=
  open Classical in if P a then 0 else recip a

/-- A stronger certificate includes already-forced mass and arbitrary
overlapping tickets, with zero ticket load on that baseline. -/
theorem fractional_bonus {n : Nat} (P : Nat → Prop) (ts : List Charge)
    (hP : ∀ a, 0 < a → a < n → P a → selected n a)
    (hv : ∀ t ∈ ts, t.ticket.Valid n ∧ 0 ≤ t.credit)
    (hc : ∀ a, 0 < a → a < n → selected n a →
      load ts a ≤ residualCap P a) :
    filterWeight n P + totalCredit ts ≤ S n := by
  classical
  let xs := greedySupport n (selected n)
  have hm : ∀ a, a ∈ xs ↔ a < n ∧ 0 < a ∧ selected n a := by
    intro a
    simp [xs,greedySupport,List.mem_filter,List.mem_range]
  have hcredit : totalCredit ts ≤ rsum ts (fun t => rsum xs (contribution t)) := by
    apply rsum_le
    intro t ht
    obtain ⟨a,ha,han,hs,hat,_⟩ := (hv t ht).1
    have ham := (hm a).mpr ⟨han,ha,hs⟩
    have hn : ∀ b ∈ xs, 0 ≤ contribution t b := by
      intro b _
      unfold contribution
      split
      · exact (hv t ht).2
      · decide
    have h := rsum_member xs (contribution t) ham hn
    simpa [contribution,hat] using h
  rw [rsum_flip] at hcredit
  have hbase : filterWeight n P = rsum xs (fun a => if P a then recip a else 0) := by
    have hfilter : xs.filter (fun a => decide (P a)) =
        (List.range n).filter (fun a => decide (0 < a ∧ P a)) := by
      unfold xs greedySupport
      rw [List.filter_filter]
      apply List.filter_congr
      intro a ha
      have han := List.mem_range.mp ha
      by_cases hp : 0 < a
      · by_cases hpa : P a
        · simp [hp,hpa,hP a hp han hpa]
        · simp [hp,hpa]
      · simp [hp]
    have hsum := rsum_filter xs (fun a => decide (P a)) recip
    rw [hfilter,rsum_recip] at hsum
    simpa [filterWeight] using hsum
  rw [hbase]
  apply Rat.le_trans (Rat.add_le_add_left.mpr hcredit)
  change rsum xs (fun a => if P a then recip a else 0) + rsum xs (load ts) ≤ harmonic xs
  rw [← rsum_add, ← rsum_recip]
  apply rsum_le
  intro a ha
  obtain ⟨han,hp,hs⟩ := (hm a).mp ha
  have hh := hc a hp han hs
  unfold residualCap at hh
  by_cases hpa : P a
  · simp only [hpa,ite_true] at hh ⊢
    simpa only [Rat.add_zero] using (Rat.add_le_add_left.mpr hh : recip a + load ts a ≤ recip a + 0)
  · simpa only [hpa,ite_false,Rat.zero_add] using hh

#print axioms row_support_valid
#print axioms fractional_bound
#print axioms fractional_bonus

/-- The two kinds of obligations may be mixed at one endpoint. -/
inductive Demand where
  | row (d : Nat)
  | prime (t : PrimeDemand)

def Demand.Certified (n : Nat) : Demand → Prop
  | .row d => Candidate n d ∧ d*d < n
  | .prime t => t.Certified n

def Demand.ticket (n : Nat) : Demand → Ticket
  | .row d => ⟨d, RowSupport n (deadlineUpper n 1) d⟩
  | .prime t => demandTicket n t

theorem demand_valid {n : Nat} {d : Demand} (h : d.Certified n) :
    (d.ticket n).Valid n := by
  cases d with
  | row d =>
    apply row_support_valid
    · intro a ha hs
      have hl := schedule_to_ledger (greedy_to_schedule (selected_greedy n))
      exact deadline_upper_sound hl 1 a ha ((greedy_iff_fresh (selected_greedy n) a).mp hs)
    · exact h.1
  | prime t => exact certified_ticket_valid h

structure WeightedDemand where
  demand : Demand
  credit : Rat

def WeightedDemand.charge (n : Nat) (t : WeightedDemand) : Charge :=
  ⟨t.demand.ticket n,t.credit⟩

/-- Oracle-free certificate: all cap constraints refer to the arithmetic
upper envelope, not the actual selected set. -/
def ValidFractional (n : Nat) (ts : List WeightedDemand) : Prop :=
  (∀ t ∈ ts, t.demand.Certified n ∧ 0 ≤ t.credit) ∧
  (∀ a, 0 < a → a < n → deadlineUpper n 1 a →
    load (ts.map (WeightedDemand.charge n)) a ≤ residualCap (baseline n) a)

def fractionalCredit (ts : List WeightedDemand) : Rat := rsum ts WeightedDemand.credit

theorem fractional_credit_eq (n : Nat) (ts : List WeightedDemand) :
    totalCredit (ts.map (WeightedDemand.charge n)) = fractionalCredit ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.credit + totalCredit (ts.map (WeightedDemand.charge n)) =
      t.credit + fractionalCredit ts
    rw [ih]

theorem arithmetic_fractional_bonus {n : Nat} {ts : List WeightedDemand}
    (h : ValidFractional n ts) : deadlineT n 1 + fractionalCredit ts ≤ S n := by
  have hb := fractional_bonus (baseline n) (ts.map (WeightedDemand.charge n))
    (fun _ _ _ hd => baseline_selected hd)
    (by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact ⟨demand_valid (h.1 u hu).1,(h.1 u hu).2⟩)
    (by
      intro a ha han hs
      have hl := schedule_to_ledger (greedy_to_schedule (selected_greedy n))
      exact h.2 a ha han (deadline_upper_sound hl 1 a ha
        ((greedy_iff_fresh (selected_greedy n) a).mp hs)))
  rw [fractional_credit_eq] at hb
  exact hb

def FractionalSupply : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n →
    ∃ ts, ValidFractional n ts ∧ (C : Rat) ≤ deadlineT n 1 + fractionalCredit ts

theorem fractional_supply_implies_full (h : FractionalSupply) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨ts,hv,hc⟩ := hN n hn
  exact Rat.le_trans hc (arithmetic_fractional_bonus hv)

theorem fractional_bounded_same_endpoint {n : Nat} {C : Rat}
    (hC : S n ≤ C) {ts : List WeightedDemand} (hv : ValidFractional n ts) :
    deadlineT n 1 + fractionalCredit ts ≤ C :=
  Rat.le_trans (arithmetic_fractional_bonus hv) hC

#print axioms demand_valid
#print axioms arithmetic_fractional_bonus
#print axioms fractional_supply_implies_full
#print axioms fractional_bounded_same_endpoint


theorem rsum_congr_zero {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ a ∈ xs, f a = 0) : rsum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change f a + rsum as f = 0
    rw [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem a hb)), Rat.zero_add]

/-- The original disjoint-support credit is subsumed by a per-offset cap. -/
theorem disjoint_load_cap (ts : List Charge) (a : Nat) (C : Rat)
    (hcap : ∀ t ∈ ts, t.ticket.support a → t.credit ≤ C)
    (hd : ts.Pairwise (fun t u => t.ticket.Disjoint u.ticket))
    (hC : 0 ≤ C) : load ts a ≤ C := by
  classical
  induction ts with
  | nil => exact hC
  | cons t ts ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hd
    have hi := ih (fun u hu => hcap u (List.mem_cons_of_mem t hu)) ht
    change contribution t a + load ts a ≤ C
    by_cases hs : t.ticket.support a
    · have hz : load ts a = 0 := by
        apply rsum_congr_zero
        intro u hu
        simp [contribution,hh u hu a hs]
      rw [hz,Rat.add_zero]
      simpa [contribution,hs] using hcap t (by simp) hs
    · have hz : contribution t a = 0 := by simp [contribution,hs]
      rw [hz,Rat.zero_add]
      exact hi

def liftDemand (t : PrimeDemand) : WeightedDemand :=
  ⟨Demand.prime t, recip t.deadline⟩

theorem lift_charge_eq (n : Nat) (ts : List PrimeDemand) :
    (ts.map liftDemand).map (WeightedDemand.charge n) =
      ts.map (fun t => ⟨demandTicket n t,recip t.deadline⟩) := by
  rw [List.map_map]
  rfl

theorem disjoint_lift_pairwise (n : Nat) (ts : List PrimeDemand)
    (h : (ts.map (demandTicket n)).Pairwise Ticket.Disjoint) :
    (ts.map (fun t => (⟨demandTicket n t,recip t.deadline⟩ : Charge))).Pairwise
      (fun t u => t.ticket.Disjoint u.ticket) := by
  induction ts with
  | nil => exact List.Pairwise.nil
  | cons t ts ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    constructor
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact hh (demandTicket n v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · exact ih ht

theorem disjoint_packing_lifts {n : Nat} {ts : List PrimeDemand}
    (h : ValidPacking n ts) : ValidFractional n (ts.map liftDemand) := by
  classical
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact ⟨h.1 u hu,recip_nonnegative u.deadline⟩
  · intro a ha _ _
    rw [lift_charge_eq]
    apply disjoint_load_cap
    · intro t ht hs
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have hn : ¬ baseline n a := fun hb => h.2.2 u hu a hb hs
      unfold residualCap
      simp only [hn,ite_false]
      exact recip_decreasing ha hs.2.2.1
    · exact disjoint_lift_pairwise n ts h.2.1
    · unfold residualCap
      split
      · decide
      · exact recip_nonnegative a

theorem lift_credit_eq (ts : List PrimeDemand) :
    fractionalCredit (ts.map liftDemand) = packingCredit ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change recip t.deadline + fractionalCredit (ts.map liftDemand) =
      recip t.deadline + packingCredit ts
    rw [ih]

theorem shallow_packing_implies_fractional (h : ShallowPackingDivergence) :
    FractionalSupply := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨ts,hv,hc⟩ := hN n hn
  refine ⟨ts.map liftDemand,disjoint_packing_lifts hv,?_⟩
  rwa [lift_credit_eq]

#print axioms disjoint_load_cap
#print axioms disjoint_packing_lifts
#print axioms shallow_packing_implies_fractional

end Erdos460.FractionalSupport
