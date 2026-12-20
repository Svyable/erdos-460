/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import DensityOneUnconditional
import RoughLevBridge

/-!
# Erdős 460(iii) holds on a set of natural density one (unconditional)

Exact labels.  This is **not** a solution of Erdős 460(iii) and not a
Palomar submission: (iii) asks for divergence along *every* `n`.  The
almost-all statement proved here is already known on paper (Li,
arXiv:2606.17955); what is new in this file is a Lean proof about the
exact Formal Conjectures function `FCReference.Erdos460.roughSum true`.

* `roughTrunc_le_roughSum`: the periodic truncation `R_D(n)` of
  `DensityOne.lean` is a pointwise minorant of the FC rough sum once
  `n > D` (every rough offset is greedy-selected).
* `roughSum_lowCount_density_zero`: for every real `T`, the set
  `{n : roughSum true n ≤ T}` has natural density zero.  This reuses the
  repository's unconditional periodic-minorant transfer
  (`density_zero_of_periodic_minorants`), the CRT mean formula with the
  Tau Ceti Mertens lower bound (`mertensLower_holds`), and the bounded
  period variance (`hVar_roughTrunc`).
* `falsifier_density_zero`: if (iii) fails, some level `C` is undercut
  infinitely often, and the set of such `n` has density zero.  So every
  falsifier of (iii) lives in a density-zero set.
* `exists_density_one_tendsto`: the diagonal step (gap B2 of
  `research/TheoremBConditional.md`).  There is one exceptional set `E`
  of natural density zero such that `roughSum true n → ∞` as `n → ∞`
  outside `E`.
-/

open Filter Finset
open scoped Topology
open Erdos460.DensityOne

namespace RoughDensityOne460

/-- The residue-form predicate `RoughOffset a n` gives the FC `Rough n a` for `a < n`. -/
theorem roughOffset_rough {a n : ℕ} (han : a < n) (h : RoughOffset a n) :
    FCReference.Erdos460.Rough n a := by
  rintro ⟨p, hp, hpa, hpd⟩
  apply h p hp hpa
  have he : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by omega
  rw [← he]
  exact Int.natCast_dvd_natCast.mpr hpd

/-- The periodic truncation is a minorant of the FC rough sum once `n > D`. -/
theorem roughTrunc_le_roughSum {D n : ℕ} (hDn : D < n) :
    roughTrunc D n ≤ FCReference.Erdos460.roughSum true n := by
  classical
  unfold roughTrunc FCReference.Erdos460.roughSum
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, hD⟩ := Finset.mem_Icc.mp ha1
    have han : a < n := by omega
    have hr := roughOffset_rough han ha2
    exact Finset.mem_filter.mpr
      ⟨FCReference.Erdos460.RoughTail.rough_mem_selected true h1 han hr, hr⟩
  · intro _ _ _
    positivity

/-- **Density-zero low sets.** For every real `T`, the number of `n < N` with
`roughSum true n ≤ T` is `o(N)`. -/
theorem roughSum_lowCount_density_zero (T : ℝ) :
    Tendsto (fun N : ℕ ↦
        (lowCount (FCReference.Erdos460.roughSum true) T N : ℝ) / N) atTop (𝓝 0) :=
  density_zero_of_periodic_minorants (FCReference.Erdos460.roughSum true) roughTrunc primorial
    (fun D ↦ D + 1) primorial_pos roughTrunc_periodic
    (fun _ _ hn ↦ roughTrunc_le_roughSum (by omega))
    (tendsto_periodMean_of_mertens Erdos460.PeriodVariance.mertensLower_holds)
    Erdos460.PeriodVariance.hVar_roughTrunc T

/-- **Falsifiers are sparse.** If 460(iii) fails, some level `C` is undercut at
infinitely many `n`, and those `n` form a set of natural density zero. -/
theorem falsifier_density_zero
    (h : ¬ Tendsto (FCReference.Erdos460.roughSum true) atTop atTop) :
    ∃ C : ℝ, {n | FCReference.Erdos460.roughSum true n ≤ C}.Infinite ∧
      Tendsto (fun N : ℕ ↦
        (lowCount (FCReference.Erdos460.roughSum true) C N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := not_forall.mp fun h' ↦ h (tendsto_atTop.mpr h')
  refine ⟨C, ?_, roughSum_lowCount_density_zero C⟩
  have hfreq : ∃ᶠ n in atTop, FCReference.Erdos460.roughSum true n ≤ C :=
    (Filter.not_eventually.mp hC).mono fun n hn ↦ le_of_lt (not_le.mp hn)
  exact Nat.frequently_atTop_iff_infinite.mp hfreq

open Classical in
/-- **Divergence along a density-one set.** There is a set `E` of natural density
zero such that the FC rough sum tends to infinity along the complement of `E`. -/
theorem exists_density_one_tendsto :
    ∃ E : Set ℕ,
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter (fun n ↦ n ∈ E)).card : ℝ) / N)
        atTop (𝓝 0) ∧
      Tendsto (FCReference.Erdos460.roughSum true) (atTop ⊓ 𝓟 Eᶜ) atTop := by
  -- Thresholds: past `M k`, the level `k + 1` is undercut by fewer than `N / (k + 1)`
  -- values `n < N`.
  choose M hM using fun k : ℕ ↦
    Metric.tendsto_atTop.mp (roughSum_lowCount_density_zero ((k : ℝ) + 1))
      (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨B, hMB, hkB⟩ : ∃ B : ℕ → ℕ, (∀ k, M k ≤ B k) ∧ ∀ k, k ≤ B k := by
    refine ⟨fun k ↦ (Finset.range (k + 1)).sup M + k, fun k ↦ ?_, fun k ↦ ?_⟩
    · have := Finset.le_sup (f := M) (Finset.self_mem_range_succ k)
      dsimp only
      omega
    · dsimp only
      omega
  -- `G n` is the largest `k ≤ n` whose threshold `B k` has been passed.
  obtain ⟨G, hGspec, hGge⟩ : ∃ G : ℕ → ℕ,
      (∀ n, G n = 0 ∨ B (G n) ≤ n) ∧ ∀ n k, B k ≤ n → k ≤ G n := by
    refine ⟨fun n ↦ Nat.findGreatest (fun k ↦ k = 0 ∨ B k ≤ n) n, fun n ↦ ?_, fun n k h ↦ ?_⟩
    · dsimp only
      exact Nat.findGreatest_spec (P := fun k ↦ k = 0 ∨ B k ≤ n) (Nat.zero_le n) (Or.inl rfl)
    · dsimp only
      exact Nat.le_findGreatest (P := fun k ↦ k = 0 ∨ B k ≤ n) ((hkB k).trans h) (Or.inr h)
  have hGmono : ∀ n N, n ≤ N → G n ≤ G N := by
    intro n N h
    rcases hGspec n with h0 | hB
    · rw [h0]
      exact Nat.zero_le _
    · exact hGge N (G n) (hB.trans h)
  have hG : Tendsto G atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (B k)] with N hN
    exact hGge N k hN
  refine ⟨{n | FCReference.Erdos460.roughSum true n ≤ (G n : ℝ) + 1}, ?_, ?_⟩
  · have hzero : Tendsto (fun N : ℕ ↦ 1 / ((G N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hG
    have hupper : ∀ᶠ N : ℕ in atTop,
        (((Finset.range N).filter (fun n ↦
            n ∈ {n | FCReference.Erdos460.roughSum true n ≤ (G n : ℝ) + 1})).card : ℝ) / N
          ≤ 1 / ((G N : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop (B 1)] with N hN
      have hg1 : 1 ≤ G N := hGge N 1 hN
      have hBg : B (G N) ≤ N := (hGspec N).resolve_left (by omega)
      have hlt : (lowCount (FCReference.Erdos460.roughSum true) ((G N : ℝ) + 1) N : ℝ) / N
          < 1 / ((G N : ℝ) + 1) := by
        have := hM (G N) N ((hMB (G N)).trans hBg)
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      have hcard : ((Finset.range N).filter (fun n ↦
            n ∈ {n | FCReference.Erdos460.roughSum true n ≤ (G n : ℝ) + 1})).card
          ≤ lowCount (FCReference.Erdos460.roughSum true) ((G N : ℝ) + 1) N := by
        unfold lowCount
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hn ⊢
        refine ⟨hn.1, ?_⟩
        have h2 : (G n : ℝ) ≤ G N := by exact_mod_cast hGmono n N hn.1.le
        linarith [hn.2]
      have hcard' : (((Finset.range N).filter (fun n ↦
            n ∈ {n | FCReference.Erdos460.roughSum true n ≤ (G n : ℝ) + 1})).card : ℝ)
          ≤ (lowCount (FCReference.Erdos460.roughSum true) ((G N : ℝ) + 1) N : ℝ) := by
        exact_mod_cast hcard
      have hdiv : (((Finset.range N).filter (fun n ↦
            n ∈ {n | FCReference.Erdos460.roughSum true n ≤ (G n : ℝ) + 1})).card : ℝ) / N
          ≤ (lowCount (FCReference.Erdos460.roughSum true) ((G N : ℝ) + 1) N : ℝ) / N :=
        div_le_div_of_nonneg_right hcard' (Nat.cast_nonneg N)
      exact hdiv.trans hlt.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Filter.Eventually.of_forall fun N ↦ by positivity) hupper
  · rw [tendsto_atTop]
    intro b
    rw [eventually_inf_principal]
    have hGR : Tendsto (fun n : ℕ ↦ (G n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hG
    filter_upwards [hGR.eventually_ge_atTop b] with n hn hnE
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hnE
    linarith

end RoughDensityOne460
