module
public import HalfScaleAcquisition

@[expose] public section
namespace Erdos460

/-- A fixed prime can occur in at most floor(H/p) positive gaps
of length at most H from a fixed owner, even before sifting. -/
theorem short_gap_card_le (S : Finset ℕ) (a p H : ℕ) (hp : 0 < p)
    (hS : ∀ d ∈ S, a < d ∧ d-a ≤ H ∧ p ∣ d-a) :
    S.card ≤ H/p := by
  classical
  have hpos : ∀ d ∈ S, 0 < (d-a)/p := by
    intro d hd
    have h := hS d hd
    have hc := Nat.div_mul_cancel h.2.2
    by_contra hn
    have he : (d-a)/p = 0 := Nat.eq_zero_of_not_pos hn
    exact (Nat.ne_of_gt (Nat.sub_pos_of_lt h.1)) (by simpa [he] using hc.symm)
  have hc : S.card ≤ (Finset.range (H/p)).card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ => (d-a)/p-1)
    · intro d hd
      have h := hS d hd
      have hle : (d-a)/p ≤ H/p := Nat.div_le_div_right h.2.1
      apply Finset.mem_range.mpr
      change (d-a)/p-1 < H/p
      exact (Nat.sub_lt (hpos d hd) (by decide : 0 < (1 : ℕ))).trans_le hle
    · intro d hd e he hde
      have hd' := hS d hd
      have he' := hS e he
      have hq : (d-a)/p = (e-a)/p := by
        have hdpos := hpos d hd
        have hepos := hpos e he
        change (d-a)/p-1 = (e-a)/p-1 at hde
        calc
          (d-a)/p = ((d-a)/p-1)+1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt hdpos)).symm
          _ = ((e-a)/p-1)+1 := congrArg (fun t : ℕ => t+1) hde
          _ = (e-a)/p := Nat.sub_add_cancel (Nat.succ_le_of_lt hepos)
      have hdc := Nat.div_mul_cancel hd'.2.2
      have hec := Nat.div_mul_cancel he'.2.2
      rw [hq] at hdc
      have hg := hdc.symm.trans hec
      omega
  simpa using hc

/-- Global integer capacity for short gaps: each rejected hit can be
assigned to one prime with one owner, avoiding repeated charges. -/
theorem short_gap_cover_card (R P : Finset ℕ) (owner : ℕ → ℕ) (H : ℕ)
    (hp : ∀ p ∈ P, 0 < p)
    (hcover : ∀ d ∈ R, ∃ p ∈ P, owner p < d ∧ d-owner p ≤ H ∧ p ∣ d-owner p) :
    R.card ≤ ∑ p ∈ P, H/p := by
  classical
  let f (p d : ℕ) : Bool :=
    decide (owner p < d ∧ d-owner p ≤ H ∧ p ∣ d-owner p)
  have hcover' : ∀ d ∈ R, d ∈ (∅ : Finset ℕ) ∨ ∃ p ∈ P, f p d = true := by
    intro d hd
    obtain ⟨p,hp',h⟩ := hcover d hd
    exact Or.inr ⟨p,hp',by simpa [f] using h⟩
  have hb := acquisition_deficit_card R ∅ P f hcover'
  simp only [Finset.card_empty, zero_add] at hb
  apply hb.trans
  apply Finset.sum_le_sum
  intro p hp'
  apply short_gap_card_le _ (owner p) p H (hp p hp')
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  simpa [f] using h

end Erdos460
