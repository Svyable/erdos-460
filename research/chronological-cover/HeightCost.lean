import Prefix
import Rational

namespace ChronologicalCover

/-- A genuinely CHEAP anchored scan is primorial-rigid.
If the exact scaled reciprocal cost is at most D, no additional
offset 2..D can have been selected: each would add at least 1 to
the compulsory contribution D from offset 1. -/
theorem cheap_scaled_prefix_forces_primorial (n D : Nat)
    (hD : D < n) (hn : 2 ≤ n)
    (hcheap : CausalCut.scaledWeight D (CausalCut.Anchored n) ≤ D) :
    CausalCut.primorial D ∣ n := by
  apply (anchored_prefix_rigidity n D hD).mp
  intro b hb hbd
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  by_cases hb1 : b = 1
  · exact Or.inr hb1
  have h2b : 2 ≤ b := by omega
  have h1 := PrimeCapacity.one_in_anchored n hn
  have hpair := CausalCut.scaledWeight_two_members D 1 b
    (CausalCut.Anchored n) h1 hb (by omega) (by decide) hb0
  have hpos : 0 < b := by omega
  have hunit : 1 ≤ D / b :=
    (Nat.le_div_iff_mul_le hpos).mpr (by simp [hbd])
  have hone : D / 1 = D := by simp
  omega

/-- Exact quantified height obstruction to a CRT construction
that aims to keep the GREEDY scaled weight at its minimum D. -/
theorem cheap_scaled_prefix_height_falsifier (n D : Nat)
    (hD : D < n) (hn : 2 ≤ n)
    (hshort : n < CausalCut.primorial D) :
    D+1 ≤ CausalCut.scaledWeight D (CausalCut.Anchored n) := by
  by_cases hlarge : D+1 ≤ CausalCut.scaledWeight D (CausalCut.Anchored n)
  · exact hlarge
  · have hcheap : CausalCut.scaledWeight D (CausalCut.Anchored n) ≤ D := by omega
    have hp := cheap_scaled_prefix_forces_primorial n D hD hn hcheap
    have hheight := Nat.le_of_dvd (by omega : 0 < n) hp
    omega

/-- The first-height rigidity becomes a quantitative inequality
for the ORIGINAL exact rational harmonic sum W(n).
The denominator D need not be prime, and the argument holds for
any n satisfying n<P(D) and D<n. -/
theorem rational_height_excess (n D : Nat)
    (hD : D < n) (hn : 2 ≤ n)
    (hshort : n < CausalCut.primorial D) :
    ((D+1 : Nat) : Rat) ≤
      (D : Rat) * CausalCut.weight (CausalCut.Anchored n) := by
  have hcost := cheap_scaled_prefix_height_falsifier n D hD hn hshort
  have hcast : ((D+1 : Nat) : Rat) ≤
      ((CausalCut.scaledWeight D (CausalCut.Anchored n) : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hcost
  have hweight := CausalCut.scaledWeight_le_rat_weight D
    (CausalCut.Anchored n)
  exact Rat.le_trans hcast hweight

/-- Jacobsthal-prefix height forces at least one genuine
positive selected owner below the square cutoff. This is one
escape, NOT the unbounded number/reciprocal mass requested for
full Erdős #460. -/
theorem square_cutoff_forced_escape (n D : Nat)
    (hD : 2 ≤ D) (hsq : D*D < n)
    (hshort : n < CausalCut.primorial D) :
    ∃ b ∈ CausalCut.Middle n 1,
      2 ≤ b ∧ b ≤ D ∧ b*b < n := by
  have hDle : D ≤ D*D := by
    calc
      D = D*1 := by simp
      _ ≤ D*D := Nat.mul_le_mul_left D (by omega)
  have hDlt : D < n := by omega
  obtain ⟨b,hb,hb2,hbD⟩ :=
    no_one_owner_below_primorial_height n D hDlt (by omega) hshort
  have hbb : b*b < n := by
    have hle : b*b ≤ D*D := Nat.mul_le_mul hbD hbD
    omega
  have hgt : 1 < b := by omega
  have hmid : b ∈ CausalCut.Middle n 1 := by
    simp [CausalCut.Middle, List.mem_filter, hb, hgt, hbb]
  exact ⟨b,hmid,hb2,hbD,hbb⟩

#print axioms square_cutoff_forced_escape

#print axioms cheap_scaled_prefix_forces_primorial
#print axioms cheap_scaled_prefix_height_falsifier
#print axioms rational_height_excess
end ChronologicalCover
