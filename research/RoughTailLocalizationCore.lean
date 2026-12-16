module
public import ProblemSpec

@[expose] public section
open scoped BigOperators
open Filter

namespace Erdos460.RoughTailLocalization

noncomputable def shortWeight (θ : ℝ) (n : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m => ((n-m : ℕ) : ℝ) < (n : ℝ)^θ)

noncomputable def longWeight (θ : ℝ) (n : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m => (n : ℝ)^θ ≤ ((n-m : ℕ) : ℝ))

theorem split (θ : ℝ) (n : ℕ) :
    shortWeight θ n + longWeight θ n = ProblemSpec.forcedWeight n := by
  unfold shortWeight longWeight ProblemSpec.forcedWeight weight
  simpa only [not_lt] using
    (Finset.sum_filter_add_sum_filter_not (roughSet n)
      (fun m => ((n-m : ℕ) : ℝ) < (n : ℝ)^θ)
      (fun m => (1 : ℝ) / ((n-m : ℕ) : ℝ)))

/-- Transfer a bound on offset-indexed reciprocals to translated coordinates.
This lemma uses the inclusive lower cutoff, including the translate one. -/
noncomputable def offsetTail (n Y : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Ico Y n).filter (fun d => Rough (n-d) d), (1 : ℝ) / d

theorem longWeight_le_offsetTail (θ : ℝ) (n Y : ℕ)
    (hY : (Y : ℝ) ≤ (n : ℝ)^θ) :
    longWeight θ n ≤ offsetTail n Y := by
  classical
  unfold longWeight weight offsetTail
  let A := (roughSet n).filter (fun m => (n : ℝ)^θ ≤ ((n-m : ℕ) : ℝ))
  change (∑ m ∈ A, (1 : ℝ) / ((n-m : ℕ) : ℝ)) ≤ _
  have hinj : Set.InjOn (fun m : ℕ => n-m) (A : Set ℕ) := by
    intro a ha b hb he
    have ha' := (Finset.mem_Ico.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (show a ∈ A from ha)).1).1).2
    have hb' := (Finset.mem_Ico.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (show b ∈ A from hb)).1).1).2
    change n-a = n-b at he
    omega
  rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / d) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hi
    have hcut : Y ≤ n-m := by exact_mod_cast hY.trans hc
    have hlt' : n-m < n := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hcut, hlt'⟩, by
      simpa only [Nat.sub_sub_self hlt.le] using hr⟩
  · intro d _ _
    positivity

theorem tendsto_iff_of_longWeight_bounded (θ : ℝ) (C : ℝ)
    (hC : ∀ᶠ n in atTop, longWeight θ n ≤ C) :
    Tendsto ProblemSpec.forcedWeight atTop atTop ↔
      Tendsto (shortWeight θ) atTop atTop := by
  simp only [tendsto_atTop]
  constructor
  · intro h B
    filter_upwards [h (B+C), hC] with n hn hc
    linarith [split θ n]
  · intro h B
    filter_upwards [h B] with n hn
    have hp : 0 ≤ longWeight θ n := ProblemSpec.weight_nonneg n _
    linarith [split θ n]

/-- The only analytic input needed from a dyadic upper sieve is a uniform
offset-tail bound at an integer cutoff lying below the intended real cutoff. -/
theorem tendsto_iff_of_offsetTail_bounded (θ C : ℝ) (Y : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, (Y n : ℝ) ≤ (n : ℝ)^θ ∧ offsetTail n (Y n) ≤ C) :
    Tendsto ProblemSpec.forcedWeight atTop atTop ↔
      Tendsto (shortWeight θ) atTop atTop := by
  apply tendsto_iff_of_longWeight_bounded θ C
  filter_upwards [h] with n hn
  exact (longWeight_le_offsetTail θ n (Y n) hn.1).trans hn.2

end Erdos460.RoughTailLocalization

#print axioms Erdos460.RoughTailLocalization.split
#print axioms Erdos460.RoughTailLocalization.longWeight_le_offsetTail
#print axioms Erdos460.RoughTailLocalization.tendsto_iff_of_longWeight_bounded
#print axioms Erdos460.RoughTailLocalization.tendsto_iff_of_offsetTail_bounded
