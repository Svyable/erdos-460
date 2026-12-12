import OwnerCuts
import SupportDeadlines

set_option warningAsError true

/-! Signed owner-cut coupling. The complete Legal graph is supplied by
a membership equivalence; one global owner inventory is used. -/
namespace Erdos460.CutSynergy
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts Erdos460.SupportDeadlines

def forced (tau : Nat → Nat) (labels : Row → List Nat)
    (U : Nat → Bool) (r : Row) : Bool :=
  (labels r).all (fun q => U (tau q))

def join (U V : Nat → Bool) (b : Nat) : Bool := U b || V b
def meet (U V : Nat → Bool) (b : Nat) : Bool := U b && V b

/-- Newly forced rows in the union, not forced by either side alone. -/
def splitRows (tau : Nat → Nat) (labels : Row → List Nat)
    (U V : Nat → Bool) (r : Row) : Bool :=
  forced tau labels (join U V) r &&
    !(forced tau labels U r || forced tau labels V r)

private theorem forced_mono (tau : Nat → Nat) (labels : Row → List Nat)
    (U V : Nat → Bool) (r : Row)
    (hm : ∀ b, U b = true → V b = true)
    (h : forced tau labels U r = true) :
    forced tau labels V r = true := by
  unfold forced at h ⊢
  apply List.all_eq_true.mpr
  intro q hq
  exact hm _ ((List.all_eq_true.mp h) q hq)

theorem forced_meet (tau : Nat → Nat) (labels : Row → List Nat)
    (U V : Nat → Bool) (r : Row) :
    forced tau labels (meet U V) r =
      (forced tau labels U r && forced tau labels V r) := by
  apply Bool.eq_iff_iff.mpr
  change forced tau labels (meet U V) r = true ↔
    (forced tau labels U r && forced tau labels V r) = true
  rw [Bool.and_eq_true_iff]
  simp only [forced,List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun q hq => (Bool.and_eq_true_iff.mp (h q hq)).1,
      fun q hq => (Bool.and_eq_true_iff.mp (h q hq)).2⟩
  · rintro ⟨hU,hV⟩ q hq
    exact Bool.and_eq_true_iff.mpr ⟨hU q hq,hV q hq⟩

/-- Exact forced mass identity: the only extra union mass consists of
split rows. Both sides use the same complete row ledger. -/
theorem forced_mass_identity (tau : Nat → Nat) (labels : Row → List Nat)
    (w : Row → Nat) (U V : Nat → Bool) (rows : List Row) :
    mass w (forced tau labels (join U V)) rows +
      mass w (forced tau labels (meet U V)) rows =
    mass w (forced tau labels U) rows +
      mass w (forced tau labels V) rows +
      mass w (splitRows tau labels U V) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hi := forced_meet tau labels U V r
    have hl : forced tau labels U r = true →
        forced tau labels (join U V) r = true :=
      forced_mono tau labels U (join U V) r
        (fun b hb => Bool.or_eq_true_iff.mpr (Or.inl hb))
    have hr : forced tau labels V r = true →
        forced tau labels (join U V) r = true :=
      forced_mono tau labels V (join U V) r
        (fun b hb => Bool.or_eq_true_iff.mpr (Or.inr hb))
    simp only [mass]
    rw [hi]
    cases hu : forced tau labels U r <;>
      cases hv : forced tau labels V r <;>
      cases hj : forced tau labels (join U V) r <;>
      simp [splitRows,hu,hv,hj] at hl hr ⊢ <;> omega

def capMass (c : Nat → Nat) (U : Nat → Bool) : List Nat → Nat
  | [] => 0
  | b::bs => (if U b then c b else 0) + capMass c U bs

/-- Capacities are modular, on the one global owner inventory. -/
theorem capacity_identity (c : Nat → Nat) (U V : Nat → Bool)
    (owners : List Nat) :
    capMass c (join U V) owners + capMass c (meet U V) owners =
      capMass c U owners + capMass c V owners := by
  induction owners with
  | nil => rfl
  | cons b bs ih =>
    cases hu : U b <;> cases hv : V b <;>
      simp [capMass,join,meet,hu,hv] <;> omega

def signedDeficit (tau : Nat → Nat) (labels : Row → List Nat)
    (w : Row → Nat) (c : Nat → Nat) (U : Nat → Bool)
    (rows : List Row) (owners : List Nat) : Int :=
  (mass w (forced tau labels U) rows : Int) - (capMass c U owners : Int)

/-- Signed, not truncated, deficits obey an exact supermodularity
identity. It retains the entire interaction term rather than charging
a fresh owner capacity to each independent cut. -/
theorem signed_cut_identity (tau : Nat → Nat) (labels : Row → List Nat)
    (w : Row → Nat) (c : Nat → Nat) (U V : Nat → Bool)
    (rows : List Row) (owners : List Nat) :
    signedDeficit tau labels w c (join U V) rows owners +
      signedDeficit tau labels w c (meet U V) rows owners =
    signedDeficit tau labels w c U rows owners +
      signedDeficit tau labels w c V rows owners +
      (mass w (splitRows tau labels U V) rows : Int) := by
  have hm := forced_mass_identity tau labels w U V rows
  have hc := capacity_identity c U V owners
  unfold signedDeficit
  omega

theorem signed_cut_supermodular (tau : Nat → Nat) (labels : Row → List Nat)
    (w : Row → Nat) (c : Nat → Nat) (U V : Nat → Bool)
    (rows : List Row) (owners : List Nat) :
    signedDeficit tau labels w c U rows owners +
      signedDeficit tau labels w c V rows owners ≤
    signedDeficit tau labels w c (join U V) rows owners +
      signedDeficit tau labels w c (meet U V) rows owners := by
  have h := signed_cut_identity tau labels w c U V rows owners
  omega

/-- Complete labels, not an arbitrary chosen blocker, identify the actual
forced set from OwnerCuts.Legal. Co-owned primes map to the same offset. -/
theorem actual_forced_iff {n Z R : Nat} {tau : Nat → Nat}
    {labels : Row → List Nat} {r : Row}
    (hcomplete : ∀ q, q ∈ labels r ↔ Legal n Z R tau r q)
    (U : Nat → Bool) :
    forced tau labels U r = true ↔
      ∀ q, Legal n Z R tau r q → U (tau q) = true := by
  unfold forced
  rw [List.all_eq_true]
  constructor
  · intro h q hq
    exact h q ((hcomplete q).mpr hq)
  · intro h q hq
    exact h q ((hcomplete q).mp hq)

/-- The complete forced cut pays against the existing actual assignment
lower bound; no fractional-flow equivalence is asserted. -/
theorem actual_complete_cut_lower {n Z R : Nat} {tau : Nat → Nat}
    (rows : List Row) (labels : Row → List Nat)
    (w : Row → Nat) (cap : Nat → Nat)
    (hcomplete : ∀ r ∈ rows, ∀ q, q ∈ labels r ↔ Legal n Z R tau r q)
    (U : List Nat) (hn : U.Nodup) (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r)) :
    mass w (forced tau labels (fun b => decide (b ∈ U))) rows - sumBy cap U ≤
      sumBy (fun b => load w (fun r => tau (sigma r)) rows b-cap b) U := by
  refine actual_owner_cut_lower (n := n) (Z := Z) (R := R) (tau := tau)
    rows w cap U hn (forced tau labels (fun b => decide (b ∈ U))) ?_ sigma hlegal
  intro r hr hf q hq
  exact of_decide_eq_true ((actual_forced_iff (hcomplete r hr) _).mp hf q hq)

/-- The signed capacity uses the very same filtered list as the
existing actual cut theorem. -/
theorem capMass_eq_sumBy_filter (c : Nat → Nat) (U : Nat → Bool)
    (owners : List Nat) :
    capMass c U owners = sumBy c (owners.filter U) := by
  induction owners with
  | nil => rfl
  | cons b bs ih =>
    cases hu : U b <;> simp [capMass,hu,sumBy,ih]

theorem sumBy_filter_le (f : Nat → Nat) (U : Nat → Bool) (owners : List Nat) :
    sumBy f (owners.filter U) ≤ sumBy f owners := by
  induction owners with
  | nil => simp [sumBy]
  | cons b bs ih =>
    cases hu : U b <;> simp [hu,sumBy] <;> omega

/-- Use the complete label graph and a nodup owner inventory. The
SIGNED cut is bounded by the GLOBAL assignment excess, not a
fresh excess account for each cut. -/
theorem actual_signed_cut_le_global_excess {n Z R : Nat} {tau : Nat → Nat}
    (rows : List Row) (owners : List Nat) (labels : Row → List Nat)
    (w : Row → Nat) (cap : Nat → Nat)
    (hcomplete : ∀ r ∈ rows, ∀ q, q ∈ labels r ↔ Legal n Z R tau r q)
    (howners : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → tau q ∈ owners)
    (hn : owners.Nodup) (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r))
    (U : Nat → Bool) :
    signedDeficit tau labels w cap U rows owners ≤
      (sumBy (fun b => load w (fun r => tau (sigma r)) rows b-cap b) owners : Int) := by
  have hnd : (owners.filter U).Nodup := List.Pairwise.filter U hn
  have hf : ∀ r ∈ rows, forced tau labels U r = true →
      ∀ q, Legal n Z R tau r q → tau q ∈ owners.filter U := by
    intro r hr hh q hq
    exact List.mem_filter.mpr ⟨howners r hr q hq,
      (actual_forced_iff (hcomplete r hr) U).mp hh q hq⟩
  have hcut := actual_owner_cut_lower (n := n) (Z := Z) (R := R) (tau := tau)
    rows w cap (owners.filter U) hnd (forced tau labels U) hf sigma hlegal
  have hm := sumBy_filter_le
    (fun b => load w (fun r => tau (sigma r)) rows b-cap b) U owners
  have hc := capMass_eq_sumBy_filter cap U owners
  unfold signedDeficit
  omega

/-- The exact split-row interaction appears directly in a lower bound
on global excess for EVERY actual legal whole-row assignment. -/
theorem actual_coupled_cut_lower {n Z R : Nat} {tau : Nat → Nat}
    (rows : List Row) (owners : List Nat) (labels : Row → List Nat)
    (w : Row → Nat) (cap : Nat → Nat)
    (hcomplete : ∀ r ∈ rows, ∀ q, q ∈ labels r ↔ Legal n Z R tau r q)
    (howners : ∀ r ∈ rows, ∀ q, Legal n Z R tau r q → tau q ∈ owners)
    (hn : owners.Nodup) (sigma : Row → Nat)
    (hlegal : ∀ r ∈ rows, Legal n Z R tau r (sigma r))
    (U V : Nat → Bool) :
    signedDeficit tau labels w cap U rows owners +
      signedDeficit tau labels w cap V rows owners +
      (mass w (splitRows tau labels U V) rows : Int) -
      signedDeficit tau labels w cap (meet U V) rows owners ≤
      (sumBy (fun b => load w (fun r => tau (sigma r)) rows b-cap b) owners : Int) := by
  have h := signed_cut_identity tau labels w cap U V rows owners
  have hc := actual_signed_cut_le_global_excess rows owners labels w cap
    hcomplete howners hn sigma hlegal (join U V)
  omega

/-- An abstract split row of mass 3, two owners of capacity 1. Both
singletons have negative deficit, while their union has deficit 1. -/
theorem separate_cuts_falsifier :
    signedDeficit id (fun _ => [1,2]) (fun _ => 3) (fun _ => 1)
      (fun b => decide (b=1)) [(5,1)] [1,2] = -1 ∧
    signedDeficit id (fun _ => [1,2]) (fun _ => 3) (fun _ => 1)
      (fun b => decide (b=2)) [(5,1)] [1,2] = -1 ∧
    signedDeficit id (fun _ => [1,2]) (fun _ => 3) (fun _ => 1)
      (join (fun b => decide (b=1)) (fun b => decide (b=2))) [(5,1)] [1,2] = 1 := by
  decide

theorem empty_rows_control :
    mass (fun _ => 7) (splitRows id (fun _ => [1,2])
      (fun _ => true) (fun _ => false)) [] = 0 := by decide

/-- Actual anchored n=35, including offset zero. -/
def offsets35 (a : Nat) : Prop :=
  a=0 ∨ a=1 ∨ a=2 ∨ a=4 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=22 ∨ a=34
instance : DecidablePred offsets35 := fun a => by unfold offsets35; infer_instance

theorem greedy35 : Greedy 35 offsets35 := by
  apply greedy_of_finite_check
  · intro d hd hs
    simp only [offsets35] at hs
    omega
  · decide

noncomputable def tau35 : Nat → Nat := owner 35 offsets35

theorem tau35_two : tau35 2 = 1 :=
  (owner_spec greedy35 prime2 (by decide : 1 < 35)).mpr ⟨by decide,by decide⟩

theorem tau35_three : tau35 3 = 2 :=
  (owner_spec greedy35 prime3 (by decide : 2 < 35)).mpr ⟨by decide,by decide⟩

/-- The two labels at row (5,1) are the COMPLETE Legal neighborhood,
not just a convenient choice of two witnesses. -/
theorem actual35_complete (q : Nat) :
    q ∈ ([2,3] : List Nat) ↔ Legal 35 1 1 tau35 (5,1) q := by
  constructor
  · intro h
    have hq : q=2 ∨ q=3 := by simpa using h
    rcases hq with rfl | rfl
    · refine ⟨prime2,by decide,by decide,by decide,?_,?_,by decide⟩
      · have := tau35_two; omega
      · change tau35 2 < 5
        have := tau35_two; omega
    · refine ⟨prime3,by decide,by decide,by decide,?_,?_,by decide⟩
      · have := tau35_three; omega
      · change tau35 3 < 5
        have := tau35_three; omega
  · intro h
    obtain ⟨hp,_,hd,_,_,_,hb⟩ := h
    have hq : q=2 ∨ q=3 ∨ q=4 := by
      have := hp.1
      simp at hb
      omega
    rcases hq with hq | hq | hq
    · subst q; decide
    · subst q; decide
    · subst q
      exact False.elim ((by decide : ¬ 4 ∣ 6) hd)

/-- The actual row has a split-owner neighborhood. -/
theorem actual35_split :
    splitRows tau35 (fun _ => [2,3])
      (fun b => decide (b=1)) (fun b => decide (b=2)) (5,1) = true := by
  simp [splitRows,forced,join,tau35_two,tau35_three]

#print axioms forced_meet
#print axioms forced_mass_identity
#print axioms capacity_identity
#print axioms signed_cut_identity
#print axioms signed_cut_supermodular
#print axioms actual_forced_iff
#print axioms actual_complete_cut_lower
#print axioms capMass_eq_sumBy_filter
#print axioms sumBy_filter_le
#print axioms actual_signed_cut_le_global_excess
#print axioms actual_coupled_cut_lower
#print axioms separate_cuts_falsifier
#print axioms empty_rows_control
#print axioms greedy35
#print axioms tau35_two
#print axioms tau35_three
#print axioms actual35_complete
#print axioms actual35_split
end Erdos460.CutSynergy
