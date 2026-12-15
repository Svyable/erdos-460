import SupportReuseBridge

/-! A genuine complete anchored n106 history with a two-row surviving
prime-reuse core and no future-prime witness at the first cofactor step.
Minimality in a fixed search grid is computational, not claimed here. -/
namespace Erdos460.CoreCorridorFalsifier
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts
open Erdos460.PrimeReuseCore Erdos460.SupportDeadlines

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def offsets106 (a : Nat) : Prop :=
  a=0 ∨ a=1 ∨ a=3 ∨ a=5 ∨ a=9 ∨ a=17 ∨ a=23 ∨ a=27 ∨
  a=33 ∨ a=35 ∨ a=39 ∨ a=45 ∨ a=47 ∨ a=59 ∨ a=63 ∨
  a=65 ∨ a=69 ∨ a=75 ∨ a=77 ∨ a=83 ∨ a=87 ∨ a=89 ∨
  a=93 ∨ a=95 ∨ a=105

instance : DecidablePred offsets106 := fun a => by unfold offsets106; infer_instance

theorem greedy106 : Greedy 106 offsets106 := by
  apply greedy_of_finite_check
  · intro d hd hs
    simp only [offsets106] at hs
    omega
  · decide

noncomputable def tau106 : Nat → Nat := owner 106 offsets106

private theorem prime11 : Prime 11 := prime_of_finite_check (by decide) (by decide)
private theorem prime13 : Prime 13 := prime_of_finite_check (by decide) (by decide)

theorem actual_acquisitions :
    tau106 2 = 0 ∧ tau106 3 = 1 ∧ tau106 7 = 1 ∧
      tau106 13 = 93 ∧ tau106 11 = 95 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (owner_spec greedy106 prime2 (by decide : 0 < 106)).mpr
      ⟨by decide,by decide⟩
  · exact (owner_spec greedy106 prime3 (by decide : 1 < 106)).mpr
      ⟨by decide,by decide⟩
  · exact (owner_spec greedy106 prime7 (by decide : 1 < 106)).mpr
      ⟨by decide,by decide⟩
  · exact (owner_spec greedy106 prime13 (by decide : 93 < 106)).mpr
      ⟨by decide,by decide⟩
  · exact (owner_spec greedy106 prime11 (by decide : 95 < 106)).mpr
      ⟨by decide,by decide⟩

/-- These are the COMPLETE Legal label sets, not chosen witnesses. -/
theorem legal_labels_exact (q : Nat) :
    (Legal 106 5 1 tau106 (13,1) q ↔ q=7) ∧
      (Legal 106 5 1 tau106 (11,2) q ↔ q=7) := by
  have h7 := actual_acquisitions.2.2.1
  constructor
  · constructor
    · intro hl
      obtain ⟨hq,_hne,hdiv,_⟩ := hl
      change q ∣ 7 at hdiv
      exact (prime7.2 q hdiv).resolve_left (by have := hq.1; omega)
    · intro he
      subst q
      refine ⟨prime7,by decide,by decide,by decide,?_,?_,by decide⟩
      · omega
      · change tau106 7 < 15
        omega
  · constructor
    · intro hl
      obtain ⟨hq,_hne,hdiv,_⟩ := hl
      change q ∣ 7 at hdiv
      exact (prime7.2 q hdiv).resolve_left (by have := hq.1; omega)
    · intro he
      subst q
      refine ⟨prime7,by decide,by decide,by decide,?_,?_,by decide⟩
      · omega
      · change tau106 7 < 29
        omega

/-- First intermediate cofactors for the two targets have only earlier
prime factors. Hence no nontrivial future-prime corridor is forced here. -/
theorem old_corridor_factors :
    (∀ p, Prime p → p ∣ 14 → tau106 p < 15) ∧
      (∀ p, Prime p → p ∣ 12 → tau106 p < 29) := by
  obtain ⟨h2,h3,h7,_⟩ := actual_acquisitions
  constructor
  · intro p hp hpd
    by_cases he : p=2
    · subst p; omega
    · have hp7 : p ∣ 7 :=
        (prime_coprime_ne hp prime2 he).dvd_of_dvd_mul_left hpd
      have he7 : p=7 := (prime7.2 p hp7).resolve_left (by have := hp.1; omega)
      subst p
      omega
  · intro p hp hpd
    by_cases he : p=2
    · subst p; omega
    · have hc := prime_coprime_ne hp prime2 he
      have hp6 : p ∣ 6 := hc.dvd_of_dvd_mul_left hpd
      have hp3 : p ∣ 3 := hc.dvd_of_dvd_mul_left hp6
      have he3 : p=3 := (prime3.2 p hp3).resolve_left (by have := hp.1; omega)
      subst p
      omega

/-- Both legal rows survive deletion of periods k≤1, but an unlicensed
third period at the first target (or fifth at the second) is false. -/
theorem two_target_long_period_falsifier :
    Legal 106 5 1 tau106 (13,1) 7 ∧
      Legal 106 5 1 tau106 (11,2) 7 ∧
      hit 106 13 1 = 15 ∧ hit 106 11 2 = 29 ∧
      tau106 7 + 2*7 = 15 ∧ tau106 7 + 4*7 = 29 ∧
      tau106 7 + 3*7 > 15 ∧ tau106 7 + 5*7 > 29 := by
  have h7 := actual_acquisitions.2.2.1
  exact ⟨(legal_labels_exact 7).1.mpr rfl,
    (legal_labels_exact 7).2.mpr rfl,by decide,by decide,
    by omega,by omega,by omega,by omega⟩

def rows : List Row := [(13,1),(11,2)]
def edge (r : Row) (q : Nat) : Bool := decide (r ∈ rows ∧ q=7)

theorem graph_complete : ∀ r ∈ rows, ∀ q,
    edge r q = true ↔ Legal 106 5 1 tau106 r q := by
  intro r hr q
  have he : r=(13,1) ∨ r=(11,2) := by simpa [rows] using hr
  rcases he with rfl | rfl
  · simpa [edge,rows] using (legal_labels_exact q).1.symm
  · simpa [edge,rows] using (legal_labels_exact q).2.symm

/-- No K=1 complete-neighborhood prime peel can remove either row:
label7 has degree2 and every other label has degree0. -/
theorem stable_two_row_core {qs : List Nat} {rest : List Row}
    (h : Peel edge 1 rows qs rest) : rest=rows := by
  have go {xs : List Row} {labels : List Nat} {ys : List Row}
      (hp : Peel edge 1 xs labels ys) : xs=rows → ys=rows := by
    induction hp with
    | done xs => exact fun he => he
    | step xs q labels ys hsmall _ht ih =>
      intro hxs
      subst xs
      by_cases hq : q=7
      · subst q
        simp [rows,edge] at hsmall
      · apply ih
        simp [rows,edge,hq]
  exact go h rfl

#print axioms greedy106
#print axioms actual_acquisitions
#print axioms legal_labels_exact
#print axioms old_corridor_factors
#print axioms two_target_long_period_falsifier
#print axioms graph_complete
#print axioms stable_two_row_core

end Erdos460.CoreCorridorFalsifier
