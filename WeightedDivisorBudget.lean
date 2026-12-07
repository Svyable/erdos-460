module
public import SieveMoments

@[expose] public section
open scoped BigOperators

namespace Erdos460.WeightedDivisorBudget

open Erdos460.SieveMoments

/-- All strictly ordered pairs of positions in a prefix of length h. -/
noncomputable def allPairs (w : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i), w i * w (i+t+1)

/-- The same rows, sampled at positive multiples of s. The index
j enumerates differences (j+1)*s, not the zero difference. -/
noncomputable def multiplePairs (w : ℕ → ℝ) (h s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h,
    ∑ j ∈ Finset.range ((h-1-i)/s), w i * w (i+(j+1)*s)

theorem allPairs_nonneg (w : ℕ → ℝ) (h : ℕ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ allPairs w h := by
  unfold allPairs
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (hw i) (hw _)

/-- Global weighted ordered-pair bound, summed from the existing
row inequality. No assumption that the weights are constant. -/
theorem multiplePairs_mul_le (w : ℕ → ℝ) (h s : ℕ)
    (hw : Antitone w) (hn : ∀ i, 0 ≤ w i) (hs : 0 < s) :
    (s : ℝ) * multiplePairs w h s ≤ allPairs w h := by
  unfold multiplePairs allPairs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact decreasing_pair_row_bound w hw hn i s (h-1-i) hs

/-- The full weighted divisor budget for any finite set of positive
divisors and any nonnegative coefficients. For the sieve, take the
squarefree coefficients c(s)=prod_{p|s} 1/(p-1). The separate arithmetic
Euler-product bound supplies the final bound on sum c(s)/s. -/
theorem divisor_budget (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s) :
    (∑ s ∈ S, c s * multiplePairs w h s) ≤
      (∑ s ∈ S, c s / (s : ℝ)) * allPairs w h := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hsm
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs s hsm
  have hm := multiplePairs_mul_le w h s hw hn (hs s hsm)
  have hd : multiplePairs w h s ≤ allPairs w h / (s : ℝ) :=
    (le_div_iff₀ hsR).2 (by simpa only [mul_comm] using hm)
  calc
    _ ≤ c s * (allPairs w h / (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (hc s hsm)
    _ = c s / (s : ℝ) * allPairs w h := by ring

/-- Separate the combinatorial proof from the Euler-product estimate:
any nonnegative upper budget on the divisor coefficients transfers to
the weighted pair sum. -/
theorem divisor_budget_of_sum_le (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (C : ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hC : (∑ s ∈ S, c s / (s : ℝ)) ≤ C) :
    (∑ s ∈ S, c s * multiplePairs w h s) ≤ C * allPairs w h :=
  (divisor_budget w h S c hw hn hs hc).trans
    (mul_le_mul_of_nonneg_right hC (allPairs_nonneg w h hn))

end Erdos460.WeightedDivisorBudget

#print axioms Erdos460.WeightedDivisorBudget.allPairs_nonneg
#print axioms Erdos460.WeightedDivisorBudget.multiplePairs_mul_le
#print axioms Erdos460.WeightedDivisorBudget.divisor_budget
#print axioms Erdos460.WeightedDivisorBudget.divisor_budget_of_sum_le
