import ActualPrefix

namespace PrimeCausalCRT

open CausalCut

/-- The actual anchored greedy harmonic sum, restricted to the FIRST
D positive candidate offsets, computed from full-scan membership.
The contribution of every selected offset is counted exactly once. -/
def prefixWeight (n D : Nat) : Rat :=
  (((List.range (D+1)).drop 1).map fun b =>
    if b ∈ Anchored n then (1 : Rat)/(b : Rat) else 0).sum

/-- The finite reciprocal mass from the *actual full greedy run*
depends only on the endpoint modulo P(D). No inference is made
about the unexamined positive offsets greater than D. -/
theorem prefix_weight_crt_periodic
    (n D M : Nat) (hD : D < n)
    (hm : CausalCut.primorial D ∣ M) :
    prefixWeight n D = prefixWeight (n+M) D := by
  unfold prefixWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have hbD : b ≤ D := by
    have hbrange := List.mem_range.mp (List.mem_of_mem_drop hb)
    omega
  have hiff := actual_anchored_prefix_periodicity n D M b hD hm hbD
  by_cases hselected : b ∈ Anchored n
  · have hselected' : b ∈ Anchored (n+M) := hiff.mp hselected
    simp [hselected,hselected']
  · have hselected' : b ∉ Anchored (n+M) :=
      fun h => hselected (hiff.mpr h)
    simp [hselected,hselected']

/-- Exact falsifier to the tempting but invalid extrapolation:
P(2)=2 divides 6-4, so the FULL greedy histories at n=4 and n=6
share the first two decisions, yet offset 3 differs. -/
theorem finite_prefix_does_not_control_tail :
    CausalCut.primorial 2 = 2 ∧
    prefixWeight 4 2 = prefixWeight 6 2 ∧
    3 ∈ Anchored 4 ∧
    3 ∉ Anchored 6 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact prefix_weight_crt_periodic 4 2 2 (by decide) (by decide)

/-- An explicit full-sum counterexample to treating the CRT
prefix residue as a global harmonic invariant. -/
theorem finite_prefix_does_not_control_full_weight :
    prefixWeight 4 2 = prefixWeight 6 2 ∧
    CausalCut.weight (Anchored 4) ≠ CausalCut.weight (Anchored 6) := by
  constructor
  · exact prefix_weight_crt_periodic 4 2 2 (by decide) (by decide)
  · decide +kernel

#print axioms prefix_weight_crt_periodic
#print axioms finite_prefix_does_not_control_tail
#print axioms finite_prefix_does_not_control_full_weight

end PrimeCausalCRT
