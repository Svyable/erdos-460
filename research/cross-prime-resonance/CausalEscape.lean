import HitCover

namespace PrimeResonance
open PrimeCapacity PrimeCausalCRT ChronologicalCover CausalCut

/-- Every admissible candidate on the p-residue progression
is divisible by p in the original translate. -/
theorem progression_factor (n r p i : Nat)
    (hbound : r+i*p ≤ n)
    (hpr : p ∣ n-r) :
    p ∣ n-(r+i*p) := by
  have hi : i*p ≤ n-r := by omega
  have hdiff : (n-r)-(i*p)=n-(r+i*p) := by omega
  rw [←hdiff]
  exact Nat.dvd_sub hpr (Nat.dvd_mul_left p i)

/-- Explicit causal-to-cover certificate for a LIST of candidate
p-hits. This is the exact unproved input needed when applying
the Jacobsthal-style cover-deficit theorem to greedy dynamics. -/
def BlockerComplete (n r p L : Nat) (qs : List Nat) : Prop :=
  ∀ i : Nat, i < L → r+i*p ∉ Anchored n →
    ∃ q ∈ qs, q ∣ n-(r+i*p)

/-- The central quantitative FLIP LEMMA: on the SAME endpoint n,
if all actually rejected p-hit candidates are covered by a list
of fewer than L coprime blockers q≥L, then one p-hit MUST be
selected. No independent residue randomization is assumed. -/
theorem sparse_causal_blockers_force_selection
    (n r p L : Nat) (qs : List Nat)
    (hwithin : ∀ i : Nat, i < L → r+i*p < n)
    (hqs : ∀ q ∈ qs, L ≤ q ∧ Nat.Coprime q p)
    (hfew : qs.length < L)
    (hcomplete : BlockerComplete n r p L qs) :
    ∃ i : Nat, i < L ∧ r+i*p ∈ Anchored n := by
  obtain ⟨i,hi,hfree⟩ :=
    coprime_blocker_escape n r p L qs hwithin hqs hfew
  refine ⟨i,hi,?_⟩
  apply Classical.byContradiction
  intro hnot
  obtain ⟨q,hq,hdiv⟩ := hcomplete i hi hnot
  exact hfree q hq hdiv

/-- The forced selected p-hit automatically ACQUIRES p if
the base residue r satisfies p | n-r. This turns missing
cross-prime blockers into an actual greedy resource acquisition
before the deadline r+(L-1)p. -/
theorem sparse_causal_blockers_force_acquisition
    (n r p L : Nat) (qs : List Nat)
    (hwithin : ∀ i : Nat, i < L → r+i*p < n)
    (hpr : p ∣ n-r)
    (hqs : ∀ q ∈ qs, L ≤ q ∧ Nat.Coprime q p)
    (hfew : qs.length < L)
    (hcomplete : BlockerComplete n r p L qs) :
    ∃ i : Nat, i < L ∧
      r+i*p ∈ Anchored n ∧ p ∣ n-(r+i*p) := by
  obtain ⟨i,hi,hsel⟩ :=
    sparse_causal_blockers_force_selection n r p L qs
      hwithin hqs hfew hcomplete
  exact ⟨i,hi,hsel,progression_factor n r p i
    (Nat.le_of_lt (hwithin i hi)) hpr⟩

#print axioms progression_factor
#print axioms sparse_causal_blockers_force_selection
#print axioms sparse_causal_blockers_force_acquisition
end PrimeResonance

namespace PrimeResonance

/-- Positive test with genuine greedy history: for n=13, the
p=5 progression begins at r=3; index 0 is rejected by q=2,
while index 1 yields selected offset 8, which acquires p=5.
The blocker list [2] is complete for the actual two candidates. -/
theorem n13_resonance_acquisition :
    ∃ i : Nat, i < 2 ∧
      3+i*5 ∈ CausalCut.Anchored 13 ∧
      5 ∣ (13:Nat)-(3+i*5) := by
  apply sparse_causal_blockers_force_acquisition
    13 3 5 2 [2]
  · intro i hi
    omega
  · decide
  · intro q hq
    have hq2 : q = 2 := by simpa using hq
    subst q
    exact ⟨by decide, by decide⟩
  · decide
  · intro i hi hreject
    by_cases hi0 : i=0
    · subst i
      exact ⟨2, by simp, by decide⟩
    · have hi1 : i=1 := by omega
      subst i
      have hs : 8 ∈ CausalCut.Anchored 13 := by decide
      exact False.elim (hreject (by simpa using hs))

#print axioms n13_resonance_acquisition
end PrimeResonance
