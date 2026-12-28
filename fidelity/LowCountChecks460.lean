/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import DensityOne

/-!
# Erdős #460: fidelity checks for `lowCount`

`Erdos460.DensityOne.lowCount f T N` appears in the conclusion of the landed density
theorem `RoughDensityOne460.roughSum_lowCount_density_zero`, so it is a statement-facing
definition and its fidelity caps that theorem's trust.

Source reading: the counting function of the low set `{n < N : f n ≤ T}`, whose ratio to `N`
is the natural density of that set.  The tests below were written from that sentence before
being run against the definition (method credit: the cataloger/referee split of Anthropic and
David Jordan's Golden Library).

* frozen tests: two hand-computed values;
* planted wrong definitions: strict inequality, and the range `n ≤ N`; each fails a test;
* nondegenerate witness: for a constant sequence the density ratio tends to `1`, so the
  conclusion "ratio tends to `0`" is not true of every sequence.
-/

open Filter Topology Erdos460.DensityOne

namespace Fidelity460.LowCount

theorem frozen_const_zero : lowCount (fun _ => (0 : ℝ)) 0 5 = 5 := by
  unfold lowCount; simp

theorem frozen_id_two_ten : lowCount (fun n => (n : ℝ)) 2 10 = 3 := by
  unfold lowCount
  have h : (Finset.range 10).filter (fun n : ℕ => (n : ℝ) ≤ 2) =
      (Finset.range 10).filter (fun n : ℕ => n ≤ 2) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  rw [h]; decide

/-- Planted wrong definition: strict inequality. -/
noncomputable def lowCountLt (f : ℕ → ℝ) (T : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ f n < T).card

/-- Planted wrong definition: counts `n ≤ N` instead of `n < N`. -/
noncomputable def lowCountLe (f : ℕ → ℝ) (T : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun n ↦ f n ≤ T).card

theorem lowCountLt_rejected : lowCountLt (fun n => (n : ℝ)) 2 10 ≠ 3 := by
  unfold lowCountLt
  have h : (Finset.range 10).filter (fun n : ℕ => (n : ℝ) < 2) =
      (Finset.range 10).filter (fun n : ℕ => n < 2) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  rw [h]; decide

theorem lowCountLe_rejected : lowCountLe (fun _ => (0 : ℝ)) 0 5 ≠ 5 := by
  unfold lowCountLe; simp

theorem lowCount_const (N : ℕ) : lowCount (fun _ => (0 : ℝ)) 0 N = N := by
  unfold lowCount; simp

/-- Nondegenerate witness: the density-zero conclusion fails for a constant sequence. -/
theorem witness_density_conclusion_nontrivial :
    ¬ Tendsto (fun N : ℕ => (lowCount (fun _ => (0 : ℝ)) 0 N : ℝ) / N) atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun N : ℕ => (lowCount (fun _ => (0 : ℝ)) 0 N : ℝ) / N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [lowCount_const]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  exact one_ne_zero (tendsto_nhds_unique h1 h)

end Fidelity460.LowCount

#print axioms Fidelity460.LowCount.frozen_const_zero
#print axioms Fidelity460.LowCount.frozen_id_two_ten
#print axioms Fidelity460.LowCount.lowCountLt_rejected
#print axioms Fidelity460.LowCount.lowCountLe_rejected
#print axioms Fidelity460.LowCount.witness_density_conclusion_nontrivial
