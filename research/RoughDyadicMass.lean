module
public import ProblemSpec
public import Mathlib.Data.Nat.Log

@[expose] public section

open scoped BigOperators
open Filter

namespace Erdos460.RoughDyadicMass

/-!
# Pointwise rough divergence via dyadic counts

Partition the genuine forced rough sum by the base-two logarithm of the
offset. The count in a shell divided by its lower endpoint captures its
reciprocal mass within a factor two, in both directions and at the same
input. No distribution of endpoints is assumed.
-/

/-- Replace each reciprocal by the inverse of its shell's lower endpoint. -/
noncomputable def normalizedCount (n : ℕ) : ℝ :=
  ∑ m ∈ roughSet n, (1 : ℝ) / ((2 : ℕ) ^ Nat.log 2 (n-m) : ℕ)

/-- Count of rough translates whose offsets lie in the kth dyadic shell. -/
noncomputable def shellCount (n k : ℕ) : ℕ :=
  ((roughSet n).filter fun m => Nat.log 2 (n-m) = k).card

/-- A fixed-cutoff sieve in one shell, still at the very same endpoint. -/
noncomputable def siftedShell (n k cutoff : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m => Nat.log 2 (n-m) = k ∧ Rough m cutoff

theorem shell_bracket (n k : ℕ) :
    (siftedShell n k (2^(k+1))).card ≤ shellCount n k ∧
      shellCount n k ≤ (siftedShell n k (2^k)).card := by
  classical
  have mono {m a b : ℕ} (hab : a ≤ b) (h : Rough m b) : Rough m a := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (fun p hp hpd => hab.trans_lt (h p hp hpd))
  constructor
  · apply Finset.card_le_card
    intro m hm
    obtain ⟨hi, hk, hr⟩ := Finset.mem_filter.mp hm
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n-m)
    rw [hk] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, mono h.le hr⟩, hk⟩
  · apply Finset.card_le_card
    intro m hm
    obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hr
    have hd : n-m ≠ 0 := by have := (Finset.mem_Ico.mp hi).2; omega
    have h := Nat.pow_log_le_self 2 hd
    rw [hk] at h
    exact Finset.mem_filter.mpr ⟨hi, hk, mono h hr⟩

/-- The normalized sum is literally a sum of independently countable shells. -/
theorem normalizedCount_eq_sum (n : ℕ) :
    normalizedCount n =
      ∑ k ∈ Finset.range (Nat.log 2 n + 1), (shellCount n k : ℝ) / ((2 : ℕ)^k : ℕ) := by
  classical
  unfold normalizedCount shellCount
  have hm (m : ℕ) (_ : m ∈ roughSet n) :
      Nat.log 2 (n-m) ∈ Finset.range (Nat.log 2 n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le _ _)))
  rw [← Finset.sum_fiberwise_of_maps_to' hm (fun k => (1 : ℝ) / ((2 : ℕ)^k : ℕ))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- The weight of every shell lies between half and all of its normalized
count. This formulation simultaneously handles incomplete final shells. -/
theorem count_sandwich (n : ℕ) :
    ProblemSpec.forcedWeight n ≤ normalizedCount n ∧
      normalizedCount n ≤ 2 * ProblemSpec.forcedWeight n := by
  unfold ProblemSpec.forcedWeight normalizedCount weight
  have hbounds (m : ℕ) (hm : m ∈ roughSet n) :
      0 < n-m ∧ 2 ^ Nat.log 2 (n-m) ≤ n-m ∧ n-m ≤ 2 * 2 ^ Nat.log 2 (n-m) := by
    classical
    have hmn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    have hd : 0 < n-m := by omega
    refine ⟨hd, Nat.pow_log_le_self 2 (by omega), ?_⟩
    have hh := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n-m)
    rw [pow_succ, Nat.mul_comm] at hh
    exact hh.le
  constructor
  · apply Finset.sum_le_sum
    intro m hm
    obtain ⟨_, hd, _⟩ := hbounds m hm
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hd)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hp, _, hd⟩ := hbounds m hm
    have ha : (0 : ℝ) < ((2 : ℕ) ^ Nat.log 2 (n-m) : ℕ) := by positivity
    have hb : (0 : ℝ) < ((n-m : ℕ) : ℝ) := by exact_mod_cast hp
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ha hb, one_mul]
    exact_mod_cast hd

/-- Pointwise divergence of the actual rough sum is equivalent to that of
normalized counts; the reverse direction requires no probability estimate. -/
theorem tendsto_normalizedCount_iff (F : Filter ℕ) :
    Tendsto normalizedCount F atTop ↔
      Tendsto ProblemSpec.forcedWeight F atTop := by
  rw [tendsto_atTop, tendsto_atTop]
  constructor
  · intro h C
    filter_upwards [h (2*C)] with n hn
    linarith [(count_sandwich n).2]
  · intro h C
    filter_upwards [h C] with n hn
    exact hn.trans (count_sandwich n).1

/-- Divergence of normalized shell counts closes the exact pointwise rough
question for either greedy convention. -/
theorem roughDiverges_iff (b : Bool) :
    ProblemSpec.RoughDiverges b ↔ Tendsto normalizedCount atTop atTop := by
  rw [tendsto_normalizedCount_iff, tendsto_atTop]
  unfold ProblemSpec.RoughDiverges ProblemSpec.Diverges
  constructor
  · intro h C
    obtain ⟨K, hK⟩ := h C
    rw [eventually_atTop]
    refine ⟨K, fun n hn => ?_⟩
    obtain ⟨A, hA⟩ := greedy_exists b n
    exact (hK n hn A hA).le
  · intro h C
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h (C+1))
    exact ⟨K, fun n hn _ _ => by linarith [hK n hn]⟩

/-- The fixed stronger cutoff suffices. Only shells selected by `keep n`
need lower-bound certificates; throwing away any other shells is safe. -/
theorem roughDiverges_of_fixedShells (b : Bool) (keep : ℕ → Finset ℕ)
    (hk : ∀ n, keep n ⊆ Finset.range (Nat.log 2 n + 1))
    (h : Tendsto (fun n => ∑ k ∈ keep n,
      ((siftedShell n k (2^(k+1))).card : ℝ) / ((2 : ℕ)^k : ℕ)) atTop atTop) :
    ProblemSpec.RoughDiverges b := by
  rw [roughDiverges_iff, tendsto_atTop]
  rw [tendsto_atTop] at h
  intro C
  filter_upwards [h C] with n hn
  refine hn.trans ?_
  rw [normalizedCount_eq_sum]
  calc
    _ ≤ ∑ k ∈ keep n, (shellCount n k : ℝ) / ((2 : ℕ)^k : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      exact div_le_div_of_nonneg_right (by exact_mod_cast (shell_bracket n k).1)
        (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hk n) (fun k _ _ => by positivity)

end Erdos460.RoughDyadicMass

#print axioms Erdos460.RoughDyadicMass.normalizedCount_eq_sum
#print axioms Erdos460.RoughDyadicMass.count_sandwich
#print axioms Erdos460.RoughDyadicMass.tendsto_normalizedCount_iff
#print axioms Erdos460.RoughDyadicMass.shell_bracket
#print axioms Erdos460.RoughDyadicMass.roughDiverges_iff
#print axioms Erdos460.RoughDyadicMass.roughDiverges_of_fixedShells
