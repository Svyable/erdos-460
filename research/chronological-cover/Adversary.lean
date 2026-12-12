import SpacingBudget

namespace ChronologicalCover

/-- Greedy offset 2 is ALWAYS selected at odd anchors n≥3,
by the arithmetic fact that n-2 is odd and 2 is the only
possible nontrivial divisor at most the offset 2. -/
theorem second_offset_selected_odd (n : Nat)
    (hn : 3 ≤ n) (hodd : n%2=1) :
    2 ∈ CausalCut.Anchored n := by
  have hmem : 2 ∈ (List.range n |>.drop 1) :=
    positive_mem_candidates n 2 (by omega) (by omega)
  apply CausalCut.rough_anchored n 2 hmem
  intro g hg hdiv
  by_cases heq : g=2
  · subst g
    have heven : (n-2)%2=0 := Nat.mod_eq_zero_of_dvd hdiv
    have hodd2 : (n-2)%2=1 := by omega
    omega
  · omega

/-- Offset 3 is ALWAYS rejected at odd anchors n≥4:
selected owner 1 owns divisor 2 of n-1, which also
belongs to n-3. The fact that n-3 may have other fresh
prime factors does not rescue candidate 3. -/
theorem third_offset_rejected_odd (n : Nat)
    (hn : 4 ≤ n) (hodd : n%2=1) :
    3 ∉ CausalCut.Anchored n := by
  have h1 : 1 ∈ CausalCut.Anchored n :=
    PrimeCapacity.one_in_anchored n (by omega)
  have h2a : 2 ∣ n-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2b : 2 ∣ n-3 := Nat.dvd_of_mod_eq_zero (by omega)
  exact owner_blocks_later_candidate n 1 3 2 h1 (by omega)
    (by decide) h2a h2b

/-- INFINITE adversarial CRT family: for n=10k+13, factor 5
is present in n-3 but absent from the anchor and BOTH
previously selected translates n-1 and n-2. Nevertheless,
offset 3 is rejected because factor 2 is already owned.
This kills the spurious inference 'fresh prime available at d
=> the actual greedy scan accepts d'. -/
theorem infinite_fresh_factor_rejection (k : Nat) :
    let n := 10*k+13
    1 ∈ CausalCut.Anchored n ∧
    2 ∈ CausalCut.Anchored n ∧
    3 ∉ CausalCut.Anchored n ∧
    5 ∣ n-3 ∧
    ¬ 5 ∣ n ∧
    ¬ 5 ∣ n-1 ∧
    ¬ 5 ∣ n-2 := by
  dsimp
  have hn : 4 ≤ 10*k+13 := by omega
  have hodd : (10*k+13)%2=1 := by omega
  refine ⟨PrimeCapacity.one_in_anchored (10*k+13) (by omega),
    second_offset_selected_odd (10*k+13) (by omega) hodd,
    third_offset_rejected_odd (10*k+13) hn hodd, ?_, ?_, ?_, ?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    omega
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega

#print axioms second_offset_selected_odd
#print axioms third_offset_rejected_odd
#print axioms infinite_fresh_factor_rejection
end ChronologicalCover
