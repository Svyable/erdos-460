import CausalEscape

namespace DynamicPrimeColumn
open PrimeCapacity PrimeCausalCRT PrimeResonance ChronologicalCover CausalCut

/-- Every genuine owner of factor p lies in the same fixed residue
column as the first hit r=n mod p. This is a *single endpoint* fact:
owners cannot be placed freely by an abstract CRT assignment. -/
theorem prime_owner_residue_column (n p r c : Nat)
    (_hp : 0 < p) (hr : r = n % p)
    (hc : c ≤ n) (hpc : p ∣ n-c) :
    ∃ j : Nat, c = r+j*p := by
  have hmod : c%p = r := by
    have hn : n-c+c = n := Nat.sub_add_cancel hc
    have hx : n%p = c%p := by
      rw [←hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpc]
      simp
    omega
  refine ⟨c/p,?_⟩
  have hh : (c/p)*p + c%p = c := by
    simpa only [Nat.mul_comm p (c/p)] using (Nat.div_add_mod c p)
  omega

/-- Ordered ownership has an EXACT earlier progression index:
a p-owner c preceding the ith p-hit r+i*p must equal r+j*p
for some j<i. The zero anchor is excluded automatically when
r>0. -/
theorem prime_owner_earlier_index (n p r i c : Nat)
    (hp : 0 < p) (hr : r = n%p)
    (hc : c ≤ n) (hpc : p ∣ n-c)
    (hearly : c < r+i*p) :
    ∃ j : Nat, j < i ∧ c = r+j*p := by
  obtain ⟨j,hjc⟩ := prime_owner_residue_column n p r c hp hr hc hpc
  refine ⟨j,?_,hjc⟩
  by_cases hji : j<i
  · exact hji
  · have hmul : i*p ≤ j*p := Nat.mul_le_mul_right p (by omega)
    omega

/-- Entire p-hit prefix rejected => no p-owner can exist
before its last candidate. This removes the previously unproved
'not yet acquired p' condition from the prime-cover dichotomy. -/
theorem no_p_owner_before_unselected_hits
    (n p r L : Nat)
    (hp : 0 < p) (hr : r = n%p)
    (_hwithin : ∀ i < L, r+i*p < n)
    (hnone : ∀ i < L, r+i*p ∉ Anchored n) :
    ∀ c ∈ Anchored n, c < r+L*p → ¬p ∣ n-c := by
  intro c hc hcb hpdiv
  have hcn : c ≤ n := by
    have hsub := CausalCut.scan_subset n [0]
      (List.range n |>.drop 1) c hc
    rcases hsub with hzero | hcand
    · have hz : c=0 := by simpa using hzero
      omega
    · have hlt := List.mem_range.mp (List.mem_of_mem_drop hcand)
      omega
  obtain ⟨j,hj,hjc⟩ :=
    prime_owner_earlier_index n p r L c hp hr hcn hpdiv hcb
  have hsel : r+j*p ∈ Anchored n := by
    simpa only [←hjc] using hc
  exact hnone j hj hsel

#print axioms prime_owner_residue_column
#print axioms prime_owner_earlier_index
#print axioms no_p_owner_before_unselected_hits
end DynamicPrimeColumn
