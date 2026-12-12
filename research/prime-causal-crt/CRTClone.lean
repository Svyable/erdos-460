import PrefixCost

namespace PrimeCausalCRT

open PrimeCapacity CausalCut

private theorem positive_product (xs : List Nat)
    (h : ∀ p ∈ xs, 0 < p) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp : 0 < p := h p (by simp)
    have htail := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.prod_cons] using Nat.mul_pos hp htail

/-- The CRT period P(D) is nonzero for EVERY D, verified against
the executable trial-division predicate used by the original scan. -/
theorem primorial_positive (D : Nat) :
    0 < CausalCut.primorial D := by
  unfold CausalCut.primorial
  apply positive_product
  intro p hp
  have ht := (List.mem_filter.mp hp).2
  have hprime := (primeTest_atomic p ht).1
  omega

/-- Fixed-prefix CRT adversary: for ANY endpoint n>D and ANY height
threshold N, there is an endpoint m>=N whose ACTUAL greedy accept/
reject decisions up to D exactly match those of n.
The theorem does not say the tail weight is bounded. -/
theorem clone_prefix_above_any_height
    (n D : Nat) (hD : D < n) :
    ∀ N : Nat, ∃ m : Nat, N ≤ m ∧
      ∀ b : Nat, b ≤ D →
        (b ∈ CausalCut.Anchored n ↔ b ∈ CausalCut.Anchored m) := by
  intro N
  let P := CausalCut.primorial D
  let m := n+N*P
  refine ⟨m, ?_, ?_⟩
  · have hpos : 0 < P := primorial_positive D
    have hmul : N ≤ N*P := Nat.le_mul_of_pos_right N hpos
    omega
  · intro b hb
    exact actual_anchored_prefix_periodicity n D (N*P) b
      hD (Nat.dvd_mul_left P N) hb

/-- Exact reciprocal counterpart of arbitrary-height cloning:
the SAME fixed initial harmonic cost is attained at arbitrarily
large endpoints. This is the rigorous reason finite-prefix CRT
tests cannot prove full all-n weight divergence. -/
theorem clone_prefix_weight_above_any_height
    (n D : Nat) (hD : D < n) :
    ∀ N : Nat, ∃ m : Nat, N ≤ m ∧
      prefixWeight m D = prefixWeight n D := by
  intro N
  let P := CausalCut.primorial D
  let m := n+N*P
  refine ⟨m, ?_, ?_⟩
  · have hpos : 0 < P := primorial_positive D
    have hmul : N ≤ N*P := Nat.le_mul_of_pos_right N hpos
    omega
  · exact (prefix_weight_crt_periodic n D (N*P)
      hD (Nat.dvd_mul_left P N)).symm

#print axioms primorial_positive
#print axioms clone_prefix_above_any_height
#print axioms clone_prefix_weight_above_any_height

end PrimeCausalCRT
