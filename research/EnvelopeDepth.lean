import AcquisitionFixedPoint

namespace Erdos460.EnvelopeDepth
open Acquisition

/-- Antitone compatibility operator on offsets, including zero. -/
def step (n : Nat) (U : Nat → Prop) (d : Nat) : Prop :=
  d < n ∧ ∀ a, a < d → U a → Nat.Coprime (n-d) (n-a)

def upper (n : Nat) (U : Nat → Prop) : Nat → Prop :=
  step n (step n U)

theorem step_antitone {n : Nat} {U V : Nat → Prop}
    (h : ∀ a, U a → V a) : ∀ d, step n V d → step n U d := by
  intro d hd
  exact ⟨hd.1,fun a ha hu => hd.2 a ha (h a hu)⟩

theorem step_lower {n : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (h : ∀ a, S a → U a) :
    ∀ d, step n U d → S d := by
  intro d hd
  exact (g d).mpr ⟨hd.1,fun a ha hs => hd.2 a ha (h a hs)⟩

theorem upper_sound {n : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (h : ∀ a, S a → U a) :
    ∀ d, S d → upper n U d := by
  intro d hd
  exact ⟨((g d).mp hd).1,fun a ha hl =>
    ((g d).mp hd).2 a ha (step_lower g h a hl)⟩

/-- An unresolved rejection after a double pass needs a strictly earlier
unresolved rejection before the pass. The intermediate offset is selected. -/
theorem defect_descent {n d : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (hd : upper n U d) (hr : ¬ S d) :
    ∃ b e, e < b ∧ b < d ∧ S b ∧ U e ∧ ¬ S e ∧
      ¬ Nat.Coprime (n-d) (n-b) ∧ ¬ Nat.Coprime (n-b) (n-e) := by
  classical
  have hb : ∃ b, b < d ∧ S b ∧ ¬ Nat.Coprime (n-d) (n-b) := by
    by_cases h : ∃ b, b < d ∧ S b ∧ ¬ Nat.Coprime (n-d) (n-b)
    · exact h
    · exfalso
      apply hr
      apply (g d).mpr
      refine ⟨hd.1,?_⟩
      intro b hlt hs
      by_cases hc : Nat.Coprime (n-d) (n-b)
      · exact hc
      · exact False.elim (h ⟨b,hlt,hs,hc⟩)
  obtain ⟨b,hbd,hs,hc⟩ := hb
  have hnot : ¬ step n U b := fun ht => hc (hd.2 b hbd ht)
  have he : ∃ e, e < b ∧ U e ∧ ¬ Nat.Coprime (n-b) (n-e) := by
    by_cases h : ∃ e, e < b ∧ U e ∧ ¬ Nat.Coprime (n-b) (n-e)
    · exact h
    · exfalso
      apply hnot
      refine ⟨((g b).mp hs).1,?_⟩
      intro e hlt hu
      by_cases he : Nat.Coprime (n-b) (n-e)
      · exact he
      · exact False.elim (h ⟨e,hlt,hu,he⟩)
  obtain ⟨e,heb,hu,hec⟩ := he
  exact ⟨b,e,heb,hbd,hs,hu,fun hse => hec (((g b).mp hs).2 e heb hse),hc,hec⟩

/-- Retaining the previous upper bound makes the refinement nested,
including when initialized by a stronger arithmetic deadline envelope. -/
def rounds (n : Nat) (U : Nat → Prop) : Nat → Nat → Prop
  | 0 => U
  | k+1 => fun d => rounds n U k d ∧ upper n (rounds n U k) d

theorem rounds_sound {n : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (h : ∀ a, S a → U a) (k : Nat) :
    ∀ d, S d → rounds n U k d := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro d hd
    exact ⟨ih d hd,upper_sound g ih d hd⟩

/-- A chain alternates rejected offsets and genuine earlier selected
blockers. It is a necessary obstruction to finite-round certification,
not a sufficient model of an actual greedy scan. -/
def Chain (n : Nat) (S U : Nat → Prop) : Nat → Nat → Prop
  | 0,d => U d ∧ ¬ S d
  | k+1,d => ¬ S d ∧ ∃ b e, e < b ∧ b < d ∧ S b ∧
      ¬ Nat.Coprime (n-d) (n-b) ∧ ¬ Nat.Coprime (n-b) (n-e) ∧ Chain n S U k e

theorem defect_chain {n : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (k : Nat) {d : Nat}
    (hd : rounds n U k d) (hr : ¬ S d) : Chain n S U k d := by
  induction k generalizing d with
  | zero => exact ⟨hd,hr⟩
  | succ k ih =>
    obtain ⟨b,e,heb,hbd,hs,hu,he,c₁,c₂⟩ := defect_descent g hd.2 hr
    exact ⟨hr,b,e,heb,hbd,hs,c₁,c₂,ih hu he⟩

theorem chain_length {n : Nat} {S U : Nat → Prop}
    (k : Nat) {d : Nat} (h : Chain n S U k d) : 2*k ≤ d := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,b,e,heb,hbd,_,_,_,he⟩ := h
    have hle := ih he
    omega

theorem exact_below_depth {n : Nat} {S U : Nat → Prop}
    (g : Greedy n S) (h : ∀ a, S a → U a)
    {k d : Nat} (hd : d < 2*k) :
    rounds n U k d ↔ S d := by
  classical
  constructor
  · intro hu
    by_cases hs : S d
    · exact hs
    · have hh := chain_length k (defect_chain g k hu hs)
      omega
  · exact rounds_sound g h k d

end Erdos460.EnvelopeDepth

#print axioms Erdos460.EnvelopeDepth.step_antitone
#print axioms Erdos460.EnvelopeDepth.step_lower
#print axioms Erdos460.EnvelopeDepth.upper_sound
#print axioms Erdos460.EnvelopeDepth.defect_descent
#print axioms Erdos460.EnvelopeDepth.rounds_sound
#print axioms Erdos460.EnvelopeDepth.defect_chain
#print axioms Erdos460.EnvelopeDepth.chain_length
#print axioms Erdos460.EnvelopeDepth.exact_below_depth
