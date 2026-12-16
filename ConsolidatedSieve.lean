module
public import WeightedDivisorBudget
public import UnequalCutoff

@[expose] public section
open scoped BigOperators
namespace Erdos460.ConsolidatedSieve
open Erdos460.WeightedDivisorBudget Erdos460.UnequalCutoff

/-- The mean contribution of an offset, including its activated
single-coordinate survival factors. -/
noncomputable def meanWeight (Q : Finset ℕ) (b : ℕ → ℝ)
    (A : ℕ → ℕ → Bool) (i : ℕ) : ℝ :=
  b i * ∏ q ∈ Q, single q (A i q)

/-- A complete off-diagonal bound for normalized counts in the finite
residue assignment space, with arbitrary offset-dependent activation.
The remaining probabilistic step is to identify the actual weighted
random-variable second moment and diagonal contribution. -/
theorem normalized_offDiagonal_bound (Q : Finset ℕ) (Y k h : ℕ)
    (hY : 0 < Y) (hQ : ∀ q ∈ Q, Y < q ∧ q ≤ Y+k)
    (hp : ∀ q ∈ Q, q.Prime)
    (b : ℕ → ℝ) (A : ℕ → ℕ → Bool)
    (hb : ∀ i, 0 ≤ b i) (hw : Antitone (meanWeight Q b A)) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (b i * b (i+t+1)) *
        (((jointAssignments Q i (i+t+1) (A i) (A (i+t+1))).card : ℝ) /
          ((Erdos460.SieveCounts.assignments Q).card : ℝ))) ≤
      Real.exp (1/(Y:ℝ)) * allPairs (meanWeight Q b A) h := by
  have htwo : ∀ q ∈ Q, 2 ≤ q := fun q hq => (hp q hq).two_le
  have hn : ∀ i, 0 ≤ meanWeight Q b A i := by
    intro i
    unfold meanWeight
    apply mul_nonneg (hb i)
    apply Finset.prod_nonneg
    intro q hq
    exact single_nonneg (htwo q hq) (A i q)
  calc
    _ ≤ ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
        (meanWeight Q b A i * meanWeight Q b A (i+t+1)) *
          (∏ p ∈ Q.filter (fun p => p ∣ t+1), (1+1/((p:ℝ)-1))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro t _
      have hle := normalized_joint_le Q htwo i (i+t+1)
        (show i ≤ i+t+1 by omega) (A i) (A (i+t+1))
      rw [show i+t+1-i = t+1 by omega] at hle
      calc
        _ ≤ (b i*b (i+t+1)) *
            ((∏ q ∈ Q, single q (A i q)) *
             (∏ q ∈ Q, single q (A (i+t+1) q)) *
             (∏ p ∈ Q.filter (fun p => p ∣ t+1), (1+1/((p:ℝ)-1)))) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (hb i) (hb _))
        _ = _ := by unfold meanWeight; ring
    _ ≤ _ := weighted_prime_correlation_bound Q Y k h hY hQ hp
      (meanWeight Q b A) hw hn

end Erdos460.ConsolidatedSieve

#print axioms Erdos460.ConsolidatedSieve.normalized_offDiagonal_bound
