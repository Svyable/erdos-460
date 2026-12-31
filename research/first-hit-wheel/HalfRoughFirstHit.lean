import CausalPeeling

/-! PR #104 already uses half-roughness as a sufficient condition for
selection. This module transports that condition to PR #119's first-round
minorant. The factor two is not a new cutoff. -/

namespace Erdos460.CausalPeeling
open Erdos460.Acquisition

/-- Parity separation doubles the rough cutoff for first-round membership.
The candidate hypothesis includes coprimality with the anchor. -/
theorem half_rough_in_first {n d : Nat} (hn : 2 ∣ n)
    (hd : Candidate n d)
    (hr : ∀ p, Prime p → p ∣ n-d → d ≤ 2*p) :
    lower n 1 d := by
  refine ⟨hd, ?_⟩
  intro a _ had ha
  by_cases hc : Nat.Coprime (n-d) (n-a)
  · exact hc
  · obtain ⟨p, hp, _, hpd, _, hgap⟩ :=
      collision_gap hn (q := 0) (by intro p _ hp; omega) ha hd had hc
    have hbound := hr p hp hpd
    have hapos := ha.1
    omega

/-- A sharp-boundary control strictly below the square-root cutoff.
Here d=2*p+1 and offset one already owns p. This finite control does not
stand in for PR #113's unbounded owner-amplification construction. -/
theorem half_rough_boundary_control :
    2 ∣ 88 ∧ Candidate 88 7 ∧ 7*7 < 88 ∧
    Prime 3 ∧ 3 ∣ 88-7 ∧ 7 = 2*3+1 ∧ ¬lower 88 1 7 := by
  refine ⟨by decide, by unfold Candidate; decide, by decide,
    first_round_strict.2.1, by decide, by decide, ?_⟩
  intro h
  have hb := ((bool_bounds_spec 88 1).1 7).mpr h
  exact (by decide : ¬(boolBounds 88 1).1 7=true) hb

#print axioms half_rough_in_first
#print axioms half_rough_boundary_control

end Erdos460.CausalPeeling
