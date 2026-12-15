import OwnerCuts

/-! A finite counterexample to transferring rough forward demand to
nonanchor backward shadows. All scan facts use the unchanged anchored
Acquisition.Greedy/Ledger model. No asymptotic parameter or bounded-cost
sequence claim is made. -/
namespace Erdos460.RoughShadowControl
open Acquisition SeedRetirement OwnerCuts

private theorem prime_of_trial {p : Nat} (hp : 1 < p)
    (h : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) :
    Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  exact h ⟨d, by omega⟩ hd

theorem prime_seven : Prime 7 :=
  prime_of_trial (by decide) (by decide)

theorem prime_fortyseven : Prime 47 :=
  prime_of_trial (by decide) (by decide)

private def initialScan : List Nat :=
  [0, 1, 7, 11, 13, 17, 19, 23, 29, 37, 43, 47, 49, 53, 61,
   67, 77, 79, 83, 89, 91, 97, 103, 109, 119, 121, 127, 131,
   133, 137, 149, 161, 163, 167, 169, 179, 181, 187]

private theorem prefix_certificate :
    ∀ d : Fin 193,
      d.val ∈ initialScan ↔
        ∀ a ∈ initialScan, a < d.val → Nat.Coprime (360-d.val) (360-a) := by
  decide

private theorem no_fortyseven_in_prefix :
    ∀ a ∈ initialScan, ¬ 47 ∣ 360-a := by
  decide

/-- The certificate is transported to any actual anchored greedy scan. -/
theorem actual_prefix {S : Nat → Prop} (g : Greedy 360 S)
    {d : Nat} (hd : d < 193) : S d ↔ d ∈ initialScan := by
  have H : ∀ e, e < 193 → (S e ↔ e ∈ initialScan) := by
    intro e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro he
      constructor
      · intro hs
        apply (prefix_certificate ⟨e, he⟩).mpr
        intro a ha hae
        exact ((g e).mp hs).2 a hae ((ih a hae (by omega)).mpr ha)
      · intro hm
        apply (g e).mpr
        refine ⟨by omega, ?_⟩
        intro a hae hsa
        exact (prefix_certificate ⟨e, he⟩).mp hm a
          ((ih a hae (by omega)).mp hsa) hae
  exact H d hd

theorem selected_seventeen {S : Nat → Prop} (g : Greedy 360 S) : S 17 :=
  (actual_prefix g (by decide)).mpr (by decide)

theorem forward_rejected {S : Nat → Prop} (g : Greedy 360 S) : ¬ S 31 := by
  intro hs
  have hm := (actual_prefix g (by decide)).mp hs
  exact (by decide : ¬ (31 ∈ initialScan)) hm

/-- The first owner of prime 7 is forced by the actual ledger. -/
theorem ledger_owner_seven {tau : Nat → Nat} (h : Ledger 360 tau) :
    tau 7 = 17 := by
  have hs := ledger_to_schedule h
  have g := schedule_to_greedy hs
  exact (hs.owns 7 prime_seven 17 (by decide)).mpr
    ⟨selected_seventeen g, by decide⟩

/-- Target 47 remains unacquired through the complete window H=192. -/
theorem ledger_target_late {tau : Nat → Nat} (h : Ledger 360 tau) :
    192 < tau 47 := by
  by_cases ht : 192 < tau 47
  · exact ht
  · have hsmall : tau 47 < 193 := by omega
    have hn : tau 47 < 360 := by omega
    have hs := ledger_to_schedule h
    have g := schedule_to_greedy hs
    have hf : Fresh 360 tau (tau 47) :=
      ((hs.owns 47 prime_fortyseven (tau 47) hn).mp rfl).1
    have hm := (actual_prefix g hsmall).mp hf
    exact False.elim (no_fortyseven_in_prefix (tau 47) hm
      (h.incidence 47 prime_fortyseven hn))

/-- This is the complete legal prime neighborhood, not a selected edge. -/
theorem exact_legal_neighborhood {tau : Nat → Nat} (h : Ledger 360 tau)
    (q : Nat) : Legal 360 5 5 tau (47,0) q ↔ q = 7 := by
  constructor
  · rintro ⟨hq, _, hdiv, _, _, _, _⟩
    change q ∣ 7 at hdiv
    have he := prime_seven.2 q hdiv
    have hp := hq.1
    omega
  · rintro rfl
    refine ⟨prime_seven, by decide, by decide, by decide, ?_, ?_, by decide⟩
    · rw [ledger_owner_seven h]
      decide
    · rw [ledger_owner_seven h]
      decide

theorem exact_owner_neighborhood {tau : Nat → Nat} (h : Ledger 360 tau)
    {q : Nat} (hq : Legal 360 5 5 tau (47,0) q) : tau q = 17 := by
  have he := (exact_legal_neighborhood h q).mp hq
  rw [he, ledger_owner_seven h]

/-- Both positive backward hits of the delayed q are blocked by zero. -/
theorem backward_hits_anchor_blocked :
    2*7 < 17 ∧ 17 < 3*7 ∧ 17-7 = 10 ∧ 17-2*7 = 3 ∧
    ¬ Nat.Coprime (360-10) 360 ∧
    ¬ Nat.Coprime (360-3) 360 := by
  decide

theorem backward_no_positive_blocker {S : Nat → Prop} (g : Greedy 360 S)
    {a d : Nat} (hd : d = 3 ∨ d = 10) (ha : 0 < a)
    (had : a < d) (hs : S a) : Nat.Coprime (360-d) (360-a) := by
  have hm := (actual_prefix g (by omega : a < 193)).mp hs
  rcases hd with rfl | rfl
  · exact (by decide : ∀ x ∈ initialScan, 0 < x → x < 3 →
      Nat.Coprime (360-3) (360-x)) a hm ha had
  · exact (by decide : ∀ x ∈ initialScan, 0 < x → x < 10 →
      Nat.Coprime (360-10) (360-x)) a hm ha had

theorem backward_earlier_owners_are_zero {tau : Nat → Nat}
    (h : Ledger 360 tau) {d q : Nat} (hd : d = 3 ∨ d = 10)
    (hq : Prime q) (hqd : q ∣ 360-d) (hqt : tau q < d) :
    tau q = 0 := by
  by_cases hz : tau q = 0
  · exact hz
  · have hn : tau q < 360 := by omega
    have hs := ledger_to_schedule h
    have g := schedule_to_greedy hs
    have hf := ((hs.owns q hq (tau q) hn).mp rfl).1
    have hc := backward_no_positive_blocker g hd (by omega) hqt hf
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqd
      (h.incidence q hq hn) hc)

theorem forward_arithmetic :
    hit 360 47 0 = 31 ∧ cofactor 360 47 0 = 7 ∧
    360-31 = 7*47 ∧ Nat.Coprime 7 360 ∧
    (∀ r, Prime r → r ≤ 5 → ¬ r ∣ cofactor 360 47 0) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro r hr hb hd
  change r ∣ 7 at hd
  have he := prime_seven.2 r hd
  have hp := hr.1
  omega

theorem row_window :
    32 < 47 ∧ 47 ≤ 2*32 ∧ 0 < 3 ∧ 2*3*32 = 192 ∧
    hit 360 47 0 < 192 ∧ 5*7 < 47 := by
  decide

#print axioms prime_seven
#print axioms prime_fortyseven
#print axioms actual_prefix
#print axioms selected_seventeen
#print axioms forward_rejected
#print axioms ledger_owner_seven
#print axioms ledger_target_late
#print axioms exact_legal_neighborhood
#print axioms exact_owner_neighborhood
#print axioms backward_hits_anchor_blocked
#print axioms backward_no_positive_blocker
#print axioms backward_earlier_owners_are_zero
#print axioms forward_arithmetic
#print axioms row_window
end Erdos460.RoughShadowControl
