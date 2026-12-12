import PrimeCore

/-! Exact fixtures use the anchored Ledger, not an invented owner map. -/
namespace Erdos460.PrimeCoreExamples
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.OwnerCuts

private theorem prime_small (p : Nat) (hp : 1 < p)
    (hcheck : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) : Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  exact hcheck ⟨d,by omega⟩ hd

private theorem prime_two : Prime 2 :=
  prime_small 2 (by decide) (by decide)
private theorem prime_three : Prime 3 :=
  prime_small 3 (by decide) (by decide)
private theorem prime_five : Prime 5 :=
  prime_small 5 (by decide) (by decide)

theorem owner_at_one_61 {tau : Nat → Nat} (h : Ledger 61 tau)
    {q : Nat} (hq : Prime q) (hd : q ∣ 60) : tau q = 1 := by
  have hs := ledger_to_schedule h
  have hg := schedule_to_greedy hs
  have hf : Fresh 61 tau 1 := (hg 1).mpr ⟨by decide, by
    intro a ha _
    have he : a = 0 := by omega
    subst a
    decide⟩
  exact (hs.owns q hq 1 (by decide)).mpr ⟨hf, hd⟩

def fibres61 (q : Nat) : List Row :=
  if q = 2 then [(23,0),(29,0)]
  else if q = 3 then [(17,0)] else if q = 5 then [(11,0)] else []

theorem legal_fixture_61 {tau : Nat → Nat} (h : Ledger 61 tau) :
    Legal 61 1 1 tau (11,0) 5 ∧ Legal 61 1 1 tau (17,0) 3 ∧
    Legal 61 1 1 tau (23,0) 2 ∧ Legal 61 1 1 tau (29,0) 2 := by
  have h2 := owner_at_one_61 h prime_two (by decide : 2 ∣ 60)
  have h3 := owner_at_one_61 h prime_three (by decide : 3 ∣ 60)
  have h5 := owner_at_one_61 h prime_five (by decide : 5 ∣ 60)
  have hl2 (p : Nat) (hc : 2 ≠ p ∧ 2 ∣ cofactor 61 p 0 ∧
      1 < 2 ∧ 0 < 1 ∧ 1 < hit 61 p 0 ∧ 1*2 < p) :
      Legal 61 1 1 tau (p,0) 2 := by
    unfold Legal
    rw [h2]
    exact ⟨prime_two,hc⟩
  refine ⟨?_,?_,hl2 23 (by decide),hl2 29 (by decide)⟩
  · unfold Legal
    rw [h5]
    exact ⟨prime_five,by decide⟩
  · unfold Legal
    rw [h3]
    exact ⟨prime_three,by decide⟩

/-- Two low-use prime fibres can have the same actual selected owner. -/
theorem same_owner_low_fibres {tau : Nat → Nat} (h : Ledger 61 tau) :
    tau 3 = 1 ∧ tau 5 = 1 ∧
    ([2,3,5] : List Nat).filter (fun q => decide ((fibres61 q).length ≤ 1)) = [3,5] := by
  exact ⟨owner_at_one_61 h prime_three (by decide),
    owner_at_one_61 h prime_five (by decide),by decide⟩

theorem owner_at_one_73 {tau : Nat → Nat} (h : Ledger 73 tau)
    {q : Nat} (hq : Prime q) (hd : q ∣ 72) : tau q = 1 := by
  have hs := ledger_to_schedule h
  have hg := schedule_to_greedy hs
  have hf : Fresh 73 tau 1 := (hg 1).mpr ⟨by decide, by
    intro a ha _
    have he : a = 0 := by omega
    subst a
    decide⟩
  exact (hs.owns q hq 1 (by decide)).mpr ⟨hf,hd⟩

private theorem prime_dvd_six {q : Nat} (hq : Prime q) (hd : q ∣ 6) :
    q = 2 ∨ q = 3 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hp := hq.1
  have h4 : q ≠ 4 := by intro he; subst q; exact (by decide : ¬4 ∣ 6) hd
  have h5 : q ≠ 5 := by intro he; subst q; exact (by decide : ¬5 ∣ 6) hd
  have h6 : q ≠ 6 := by
    intro he
    subst q
    have hh := hq.2 2 (by decide)
    omega
  omega

/-- These are the COMPLETE legal neighborhoods, at the same endpoint. -/
theorem complete_neighbors_73 {tau : Nat → Nat} (h : Ledger 73 tau) (q : Nat) :
    (Legal 73 1 1 tau (11,0) q ↔ q = 2 ∨ q = 3) ∧
    (Legal 73 1 1 tau (29,0) q ↔ q = 2) := by
  have h2 := owner_at_one_73 h prime_two (by decide : 2 ∣ 72)
  have h3 := owner_at_one_73 h prime_three (by decide : 3 ∣ 72)
  constructor
  · constructor
    · intro hl
      exact prime_dvd_six hl.1 hl.2.2.1
    · rintro (rfl | rfl)
      · unfold Legal
        rw [h2]
        exact ⟨prime_two,by decide⟩
      · unfold Legal
        rw [h3]
        exact ⟨prime_three,by decide⟩
  · constructor
    · intro hl
      have hh := prime_two.2 q hl.2.2.1
      have hp := hl.1.1
      omega
    · intro he
      subst q
      unfold Legal
      rw [h2]
      exact ⟨prime_two,by decide⟩

def rows73 : List Row := [(11,0),(29,0)]
def edge73 (q : Nat) (r : Row) : Bool :=
  (q == 2 && (r == (11,0) || r == (29,0))) || (q == 3 && r == (11,0))

/-- Initially only label 3 has degree one; deleting it makes label 2 deletable.
The core theorem must allow this cascade, with no repeated charge. -/
theorem genuine_two_step_cascade :
    (rows73.filter (edge73 2)).length = 2 ∧
    (rows73.filter (edge73 3)).length = 1 ∧
    rows73.filter (fun r => !edge73 3 r) = [(29,0)] ∧
    ((rows73.filter (fun r => !edge73 3 r)).filter (edge73 2)).length = 1 ∧
    ((rows73.filter (fun r => !edge73 3 r)).filter (fun r => !edge73 2 r)) = [] := by
  decide

/-- The finite Boolean graph above neither invents nor drops a legal edge. -/
theorem edge73_exact {tau : Nat → Nat} (h : Ledger 73 tau) :
    ∀ r ∈ rows73, ∀ q, edge73 q r = true ↔ Legal 73 1 1 tau r q := by
  intro r hr q
  simp only [rows73,List.mem_cons,List.mem_singleton] at hr
  rcases hr with rfl | rfl
  · rw [(complete_neighbors_73 h q).1]
    simp [edge73]
  · rw [(complete_neighbors_73 h q).2]
    simp [edge73]

theorem global_count_does_not_reset_by_block :
    ([2,2,2] : List Nat).count 2 = 3 ∧
    ([2] : List Nat).count 2 = 1 ∧
    Nat.log2 5 ≠ Nat.log2 17 := by decide

#print axioms owner_at_one_61
#print axioms legal_fixture_61
#print axioms same_owner_low_fibres
#print axioms owner_at_one_73
#print axioms complete_neighbors_73
#print axioms genuine_two_step_cascade
#print axioms edge73_exact
#print axioms global_count_does_not_reset_by_block
end Erdos460.PrimeCoreExamples
