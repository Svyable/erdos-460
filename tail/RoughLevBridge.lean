/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module

public import RoughTail460

/-!
# Erdős 460(iii): LEV-deficit bridge (conditional)

This file formalizes the *conditional* bridge from a dyadic band-weight
deficit hypothesis to divergence of the rough sum, composing the uniform
tail reduction `RoughTail.roughSum_tendsto_iff` at `ε = 1/4`.

The hypothesis `LevDeficit c ρ` is the band-weight consequence extracted
from Hypothesis LEV + a lower linear sieve in the (written, not
machine-checked) Theorem C of PR #275's research note: on a positive
harmonic proportion `ρ` of the dyadic scales `k` in `scaleSet n`, the
rough reciprocal weight on the band `[2^k, 2^(k+1))` is at least `c / k`.
Here `scaleSet n = Icc (2 * log₂ log₂ n + 1) (log₂ n / 4 - 1)` is the
nat-native form of the scale range `(log n)^2 ≲ 2^k`, `2^(k+1) ≤ n^(1/4)`
(the `C₀ = 2` case). The almost-all form of the underlying lower bound is
Eric Li's (arXiv:2606.17955v2, Thm 1.4); credit stays there and with the
#275 note. Nothing here proves `LevDeficit`, and parts (i)/(iii) remain
open. This is a conditional reduction, not a closure.

Unconditional content: every rough `a` is greedy-selected
(`rough_mem_selected`), dyadic band weights sum to at most the low rough
sum (`sum_bandWeight_le_lowRoughSum`), each band weight is at most `1`
(`bandWeight_le_one`, so the hypothesis forces `c ≤ k` on good scales),
and the harmonic mass of `scaleSet n` tends to infinity
(`tendsto_scaleSet_harmonic`).

Weakening (this file, second half): the positive harmonic *proportion* in
`LevDeficit` is far more than the bridge needs. It suffices that the good
scales (band weight at least `c / k`, `c > 0`) carry *unbounded* harmonic
mass eventually (`GoodScaleMassUnbounded`), over the wider range
`lowBandScales n` of all dyadic scales below `n^(1/4)`; and the exact wall
of the whole dyadic-band route is `BandMassUnbounded`, equivalent to
divergence of the low-band weight sum. Contrapositives give the falsifier
shape: a bounded subsequence for (iii) forces bounded low-band mass, and
bounded good-scale harmonic mass for every `c > 0`, along a subsequence.
`LevDeficit` itself remains unproved; (i)/(iii) remain open.
-/

@[expose] public section

open Filter Finset

namespace FCReference.Erdos460.RoughTail

/-- Every element of a greedy prefix is at most the prefix length. -/
theorem greedyPrefix_le (b : Bool) (n t : ℕ) :
    ∀ x ∈ greedyPrefix b n t, x ≤ t := by
  induction t with
  | zero =>
    intro x hx
    by_cases hb : b
    · simp [greedyPrefix, hb] at hx
      omega
    · simp [greedyPrefix, hb] at hx
  | succ t ih =>
    intro x hx
    by_cases hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
        Nat.Coprime (n - (t + 1)) (n - b')
    · simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact (ih x hx).trans (Nat.le_succ t)
    · simp only [greedyPrefix, hcond, ↓reduceIte] at hx
      exact (ih x hx).trans (Nat.le_succ t)

/-- **Rough implies selected (unconditional).** A rough `a` with `1 ≤ a < n`
is inserted by the greedy algorithm under either zero convention: any
common prime divisor of `n - a` and an earlier `n - b` divides `a - b`,
hence is at most `a`, contradicting roughness. -/
theorem rough_mem_selected (b : Bool) {n a : ℕ} (ha1 : 1 ≤ a) (han : a < n)
    (hrough : Rough n a) : a ∈ selected b n := by
  have hmem : ∀ t, a ≤ t → a ∈ greedyPrefix b n t := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro hat
      by_cases hEq : a = t + 1
      · subst hEq
        have hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
            Nat.Coprime (n - (t + 1)) (n - b') := by
          by_cases h1 : t + 1 = 1
          · exact Or.inl h1
          · refine Or.inr fun b' hb' ↦ ?_
            have hb'le : b' ≤ t := greedyPrefix_le b n t b' hb'
            -- Suppose a prime divides both `n - (t+1)` and `n - b'`.
            by_contra hcop
            have hgcd : Nat.gcd (n - (t + 1)) (n - b') ≠ 1 := hcop
            obtain ⟨p, hpPrime, hpDvd⟩ := Nat.exists_prime_and_dvd hgcd
            have hp : p.Prime := hpPrime
            have hpA : p ∣ n - (t + 1) :=
              hpDvd.trans (Nat.gcd_dvd_left _ _)
            have hpB : p ∣ n - b' :=
              hpDvd.trans (Nat.gcd_dvd_right _ _)
            -- `p ∣ (n - b') - (n - (t+1)) = t + 1 - b'`, so `p ≤ t + 1`.
            have hdiff : n - b' = (n - (t + 1)) + (t + 1 - b') := by omega
            have hpDiff : p ∣ t + 1 - b' := by
              have h := Nat.dvd_sub hpB hpA
              rwa [show n - b' - (n - (t + 1)) = t + 1 - b' by omega] at h
            have hpPos : 0 < t + 1 - b' := by omega
            have hpLe : p ≤ t + 1 := (Nat.le_of_dvd hpPos hpDiff).trans (by omega)
            exact hrough ⟨p, hp, hpLe, hpA⟩
        simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert]
        exact Or.inl trivial
      · have hat' : a ≤ t := by omega
        have ih' := ih hat'
        by_cases hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
            Nat.Coprime (n - (t + 1)) (n - b')
        · simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert]
          exact Or.inr ih'
        · simp only [greedyPrefix, hcond, ↓reduceIte]
          exact ih'
  simp only [selected, mem_filter]
  exact ⟨hmem (n - 1) (by omega), ha1, han⟩

open Classical in
/-- Rough reciprocal weight on the dyadic band `[2^k, 2^(k+1))`. -/
noncomputable def bandWeight (n k : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun a ↦ a < n ∧ Rough n a),
    (1 : ℝ) / a

/-- Band weights are nonnegative. -/
theorem bandWeight_nonneg (n k : ℕ) : 0 ≤ bandWeight n k := by
  unfold bandWeight
  exact Finset.sum_nonneg fun a _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg a)

/-- **Boundary control.** Every band weight is at most `1`: at most `2^k`
terms, each at most `1 / 2^k`. Hence `c / k ≤ bandWeight n k` with `k ≥ 1`
forces `c ≤ k`; the deficit hypothesis is a non-vacuous constraint. -/
theorem bandWeight_le_one (n k : ℕ) : bandWeight n k ≤ 1 := by
  classical
  unfold bandWeight
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc ∑ a ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun a ↦ a < n ∧ Rough n a),
        (1 : ℝ) / a
      ≤ ∑ _a ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun a ↦ a < n ∧ Rough n a),
          (1 : ℝ) / 2 ^ k := by
        apply Finset.sum_le_sum
        intro a ha
        rw [mem_filter, mem_Ico] at ha
        apply one_div_le_one_div_of_le h2k
        exact_mod_cast ha.1.1
    _ = (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun a ↦ a < n ∧ Rough n a)).card : ℝ) / 2 ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (2 ^ k : ℝ) / 2 ^ k := by
        gcongr
        · have hcard : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun a ↦ a < n ∧ Rough n a)).card ≤ 2 ^ k := by
            refine (Finset.card_filter_le _ _).trans_eq ?_
            rw [Nat.card_Ico]
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            omega
          exact_mod_cast hcard
    _ = 1 := div_self h2k.ne'

/-- The nat-native LEV scale range: `2 * log₂ log₂ n + 1 ≤ k ≤ log₂ n / 4 - 1`,
i.e. `(log n)^2 ≲ 2^k` and `2^(k+1) ≤ n^(1/4)` (see `pow_succ_le_rpow`). -/
def scaleSet (n : ℕ) : Finset ℕ :=
  Finset.Icc (2 * Nat.log 2 (Nat.log 2 n) + 1) (Nat.log 2 n / 4 - 1)

/-- All dyadic scales `k ≥ 1` whose band lies below `n^(1/4)`, with no lower
cutoff: the widest range the band-disjointness comparison supports. The
`k = 0` band (weight at most `1`) is excluded, a bounded loss. The LEV
range `scaleSet n` is a subset. -/
def lowBandScales (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.log 2 n / 4 - 1)

theorem scaleSet_subset_lowBandScales (n : ℕ) :
    scaleSet n ⊆ lowBandScales n := by
  intro k hk
  rw [scaleSet, mem_Icc] at hk
  rw [lowBandScales, mem_Icc]
  exact ⟨by omega, hk.2⟩

/-- For `k` a low band scale, the whole band lies below `n^(1/4)`. Only the
upper cutoff is used. -/
theorem pow_succ_le_rpow_of_mem_lowBandScales {n k : ℕ}
    (hk : k ∈ lowBandScales n) :
    (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [lowBandScales, mem_Icc] at hk
  have hL : 4 * (k + 1) ≤ Nat.log 2 n := by
    have h1 : k + 1 ≤ Nat.log 2 n / 4 := by
      by_cases h : Nat.log 2 n / 4 = 0
      · omega
      · omega
    have h2 := (Nat.le_div_iff_mul_le (show 0 < 4 by norm_num)).mp h1
    omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Nat.log_zero_right] at hk
    omega
  have hpow : 2 ^ (4 * (k + 1)) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hL).trans (Nat.pow_log_le_self 2 hn0)
  have h1 : ((2 : ℝ) ^ (4 * (k + 1))) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    apply Real.rpow_le_rpow _ _ (by norm_num)
    · positivity
    · exact_mod_cast hpow
  have h2 : ((2 : ℝ) ^ (4 * (k + 1))) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : ((4 * (k + 1) : ℕ) : ℝ) * (1 / 4) = (k + 1 : ℕ) := by
      push_cast
      ring
    rw [this, Real.rpow_natCast]
  rwa [h2] at h1

/-- For `k` in the LEV scale range, the whole band lies below `n^(1/4)`. -/
theorem pow_succ_le_rpow {n k : ℕ} (hk : k ∈ scaleSet n) :
    (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
  pow_succ_le_rpow_of_mem_lowBandScales (scaleSet_subset_lowBandScales n hk)

/-- **Band disjointness / sum comparison (unconditional).** The band weights
over any set of scales in `scaleSet n` sum to at most the low rough sum at
`ε = 1/4`: dyadic bands are disjoint, and every rough band element is
selected and below `n^(1/4)`. -/
theorem sum_bandWeight_le_lowRoughSum_of_subset_lowBandScales
    {n : ℕ} {G : Finset ℕ} (hG : G ⊆ lowBandScales n) :
    ∑ k ∈ G, bandWeight n k ≤ lowRoughSum true (1 / 4) n := by
  classical
  have hdisj : (G : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun a ↦ a < n ∧ Rough n a)) := by
    intro k _ j _ hkj
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    rw [mem_filter, mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hkj with h | h
    · have : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      omega
  unfold bandWeight lowRoughSum
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rw [mem_biUnion] at ha
    obtain ⟨k, hkG, hak⟩ := ha
    rw [mem_filter, mem_Ico] at hak
    obtain ⟨⟨hlo, hhi⟩, han, hrough⟩ := hak
    rw [mem_filter]
    refine ⟨?_, hrough, ?_⟩
    · exact rough_mem_selected true (by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega) han hrough
    · have hband : (a : ℝ) < (2 : ℝ) ^ (k + 1) := by
        have h : a < 2 ^ (k + 1) := hhi
        exact_mod_cast h
      exact hband.trans_le (pow_succ_le_rpow_of_mem_lowBandScales (hG hkG))
  · intro a _ _
    positivity

/-- Band weights over LEV scales sum to at most the low rough sum. -/
theorem sum_bandWeight_le_lowRoughSum {n : ℕ} {G : Finset ℕ}
    (hG : G ⊆ scaleSet n) :
    ∑ k ∈ G, bandWeight n k ≤ lowRoughSum true (1 / 4) n :=
  sum_bandWeight_le_lowRoughSum_of_subset_lowBandScales
    (hG.trans (scaleSet_subset_lowBandScales n))

/-- Harmonic block: `M` dyadic doublings contribute at least `M / 2`. -/
theorem harmonic_block (a M : ℕ) (ha : 1 ≤ a) :
    (M : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hB : 1 ≤ 2 ^ M * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : (∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k) +
        (∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k) =
        ∑ k ∈ Finset.Ico a (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      apply Finset.sum_Ico_consecutive
      · exact Nat.le_mul_of_pos_left a (pow_pos (by norm_num) M)
      · apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
    have hblock : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      have hcard : (Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a)).card = 2 ^ M * a := by
        rw [Nat.card_Ico]
        have : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
        omega
      have hterm : ∀ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a),
          (1 : ℝ) / (2 * (2 ^ M * a)) ≤ 1 / k := by
        intro k hk
        rw [mem_Ico] at hk
        apply one_div_le_one_div_of_le (by exact_mod_cast (hB.trans hk.1))
        have h : k ≤ 2 * (2 ^ M * a) := by
          have heq : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
          omega
        exact_mod_cast h
      calc (1 : ℝ) / 2 = (2 ^ M * a : ℕ) • ((1 : ℝ) / (2 * (2 ^ M * a))) := by
            rw [nsmul_eq_mul]
            have hpos : ((2 ^ M * a : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show 2 ^ M * a ≠ 0 by omega)
            field_simp
            push_cast
            ring
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
            nth_rewrite 1 [← hcard]
            exact Finset.card_nsmul_le_sum _ _ _ hterm
    have hcast : ((M + 1 : ℕ) : ℝ) / 2 = (M : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    rw [hcast, ← hsplit]
    linarith

/-- `x^2 ≤ 2^x` for `x ≥ 4` (elementary; drives the scale-ratio estimate). -/
theorem sq_le_two_pow {x : ℕ} (hx : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h1 : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by nlinarith [hx]
    calc (x + 1) ^ 2 ≤ 2 * x ^ 2 := h1
      _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (x + 1) := by rw [pow_succ]; ring

/-- **Harmonic mass of the scale range diverges (unconditional).** The ratio
`(log₂ n / 4) / (2 log₂ log₂ n + 1)` tends to infinity, so the scale range
contains arbitrarily many dyadic harmonic blocks. -/
theorem tendsto_scaleSet_harmonic :
    Tendsto (fun n ↦ ∑ k ∈ scaleSet n, (1 : ℝ) / k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  -- It suffices to reach harmonic mass `M`; use `2 * M` dyadic blocks.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (M : ℝ) ≤ m := exists_nat_ge M
  refine ⟨2 ^ (2 ^ (12 * 2 ^ (2 * m))), fun n hn ↦ ?_⟩
  set L := Nat.log 2 n with hLdef
  set x := Nat.log 2 L with hxdef
  have hLge : 2 ^ (12 * 2 ^ (2 * m)) ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact hn
  have hxge : 12 * 2 ^ (2 * m) ≤ x := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact hLge
  have hx4 : 4 ≤ x := by
    have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    omega
  have hxL : x ^ 2 ≤ L := (sq_le_two_pow hx4).trans (Nat.pow_log_le_self 2 (by
    intro hL0
    rw [hL0] at hLge
    simp at hLge))
  -- `4 * 2^(2m) * (2x + 1) ≤ L`, i.e. the block interval fits in `scaleSet n`.
  have hC : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have hfit : 4 * (2 ^ (2 * m) * (2 * x + 1)) ≤ L := by
    have h1 : 4 * (2 ^ (2 * m) * (2 * x + 1)) ≤ x ^ 2 := by nlinarith [hxge, hC, hx4]
    exact h1.trans hxL
  have hsub : Finset.Ico (2 * x + 1) (2 ^ (2 * m) * (2 * x + 1)) ⊆ scaleSet n := by
    intro k hk
    rw [mem_Ico] at hk
    rw [scaleSet, mem_Icc]
    refine ⟨hk.1, ?_⟩
    have hkL : k + 1 ≤ L / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
      have : 4 * (k + 1) ≤ 4 * (2 ^ (2 * m) * (2 * x + 1)) := by
        apply Nat.mul_le_mul_left
        omega
      have h4 := this.trans hfit
      omega
    by_cases h : L / 4 = 0
    · omega
    · omega
  calc (M : ℝ) ≤ m := hm
    _ = (2 * m : ℕ) / 2 := by push_cast; ring
    _ ≤ ∑ k ∈ Finset.Ico (2 * x + 1) (2 ^ (2 * m) * (2 * x + 1)), (1 : ℝ) / k :=
        harmonic_block _ _ (by omega)
    _ ≤ ∑ k ∈ scaleSet n, (1 : ℝ) / k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ by positivity)

/-- **LEV-deficit hypothesis (explicit premise, never an axiom).** Eventually,
a set `G` of scales carrying at least a `ρ` harmonic proportion of
`scaleSet n` has band weight at least `c / k` at every `k ∈ G`. This is the
band-weight consequence of LEV + lower linear sieve in #275 Theorem C;
proving it is the remaining analytic wall. -/
def LevDeficit (c ρ : ℝ) : Prop :=
  0 < c ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∃ G ⊆ scaleSet n,
    (∀ k ∈ G, c / (k : ℝ) ≤ bandWeight n k) ∧
    ρ * (∑ k ∈ scaleSet n, (1 : ℝ) / k) ≤ ∑ k ∈ G, (1 : ℝ) / k

/-- **Conditional bridge.** `LevDeficit c ρ` implies part (iii)'s rough sum
tends to infinity, via the `ε = 1/4` tail reduction. Conditional only:
`LevDeficit` itself is unproved, so (iii) remains open. -/
theorem roughSum_tendsto_of_levDeficit {c ρ : ℝ} (h : LevDeficit c ρ) :
    Tendsto (roughSum true) atTop atTop := by
  obtain ⟨hc, hρ, -, hev⟩ := h
  rw [roughSum_tendsto_iff true (by norm_num : (0 : ℝ) < 1 / 4)]
  have hmain : Tendsto (fun n ↦ (∑ k ∈ scaleSet n, (1 : ℝ) / k) * (c * ρ))
      atTop atTop :=
    tendsto_scaleSet_harmonic.atTop_mul_const (mul_pos hc hρ)
  refine tendsto_atTop_mono' atTop ?_ hmain
  filter_upwards [hev] with n hn
  obtain ⟨G, hGsub, hGband, hGprop⟩ := hn
  calc (∑ k ∈ scaleSet n, (1 : ℝ) / k) * (c * ρ)
      = c * (ρ * ∑ k ∈ scaleSet n, (1 : ℝ) / k) := by ring
    _ ≤ c * ∑ k ∈ G, (1 : ℝ) / k :=
        mul_le_mul_of_nonneg_left hGprop hc.le
    _ = ∑ k ∈ G, c / (k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_one_div]
    _ ≤ ∑ k ∈ G, bandWeight n k := Finset.sum_le_sum hGband
    _ ≤ lowRoughSum true (1 / 4) n := sum_bandWeight_le_lowRoughSum hGsub

/-! ### Weakening the deficit hypothesis: unbounded mass, not proportion

The proportion `ρ` in `LevDeficit` is not what the bridge consumes: since
the harmonic mass of the scale range tends to infinity, a positive
proportion is one way to get *unbounded* good-scale harmonic mass, but any
unbounded mass (e.g. the square root of the total mass, a proportion
tending to `0`) composes identically. The good scales may also range over
all of `lowBandScales n`, not only the LEV window. Both weakenings are
proved below; the converse (weak hypothesis ⇒ `LevDeficit`) is *not*
asserted — for the concrete `bandWeight` both are unproved, and (iii)
remains open. -/

/-- **Weak deficit hypothesis.** Eventually, good scales (band weight at
least `c / k`) inside `lowBandScales n` carry harmonic mass at least `M`,
for every threshold `M`. No proportion of the total scale mass is demanded.
For `c ≤ 0` this is vacuous (see `goodScaleMassUnbounded_of_nonpos`); the
content is at `c > 0`. -/
def GoodScaleMassUnbounded (c : ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G ⊆ lowBandScales n,
    (∀ k ∈ G, c / (k : ℝ) ≤ bandWeight n k) ∧
    M ≤ ∑ k ∈ G, (1 : ℝ) / k

/-- **Exact wall of the dyadic-band route.** Eventually, some set of low
band scales carries total band weight at least `M`, for every `M`. -/
def BandMassUnbounded : Prop :=
  ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G ⊆ lowBandScales n,
    M ≤ ∑ k ∈ G, bandWeight n k

/-- The harmonic mass of all low band scales tends to infinity (it contains
the LEV window). -/
theorem tendsto_lowBandScales_harmonic :
    Tendsto (fun n ↦ ∑ k ∈ lowBandScales n, (1 : ℝ) / k) atTop atTop :=
  tendsto_atTop_mono
    (fun n ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (scaleSet_subset_lowBandScales n) fun k _ _ ↦ by positivity)
    tendsto_scaleSet_harmonic

/-- **Sharpness of the band route.** `BandMassUnbounded` is exactly
divergence of the full low-band weight sum: no weaker hypothesis phrased
in terms of these band weights can drive the comparison with
`lowRoughSum`. -/
theorem bandMassUnbounded_iff_tendsto_lowBandSum :
    BandMassUnbounded ↔
      Tendsto (fun n ↦ ∑ k ∈ lowBandScales n, bandWeight n k) atTop atTop := by
  constructor
  · intro h
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h M)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨G, hG, hM⟩ := hN n hn
    exact hM.trans (Finset.sum_le_sum_of_subset_of_nonneg hG
      fun k _ _ ↦ bandWeight_nonneg n k)
  · intro h M
    filter_upwards [h.eventually_ge_atTop M] with n hn
    exact ⟨lowBandScales n, subset_rfl, hn⟩

/-- **Conditional bridge, weakest band form.** Unbounded low-band mass
implies part (iii)'s rough sum tends to infinity, via the `ε = 1/4` tail
reduction. `BandMassUnbounded` itself is unproved; (iii) remains open. -/
theorem roughSum_tendsto_of_bandMassUnbounded (h : BandMassUnbounded) :
    Tendsto (roughSum true) atTop atTop := by
  rw [roughSum_tendsto_iff true (by norm_num : (0 : ℝ) < 1 / 4)]
  refine tendsto_atTop_mono' atTop ?_
    (bandMassUnbounded_iff_tendsto_lowBandSum.mp h)
  filter_upwards with n
  exact sum_bandWeight_le_lowRoughSum_of_subset_lowBandScales subset_rfl

/-- Good scales with unbounded harmonic mass give unbounded band mass
(each good scale contributes at least `c / k`). -/
theorem bandMassUnbounded_of_goodScaleMassUnbounded {c : ℝ} (hc : 0 < c)
    (h : GoodScaleMassUnbounded c) : BandMassUnbounded := by
  intro M
  filter_upwards [h (M / c)] with n hn
  obtain ⟨G, hG, hband, hM⟩ := hn
  refine ⟨G, hG, ?_⟩
  calc M = c * (M / c) := by field_simp
    _ ≤ c * ∑ k ∈ G, (1 : ℝ) / k :=
        mul_le_mul_of_nonneg_left hM hc.le
    _ = ∑ k ∈ G, c / (k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_one_div]
    _ ≤ ∑ k ∈ G, bandWeight n k := Finset.sum_le_sum hband

/-- **The weakening.** `LevDeficit c ρ` (positive harmonic proportion of
the LEV window) implies `GoodScaleMassUnbounded c` (unbounded good-scale
harmonic mass over all low band scales): the proportion times the
diverging total mass clears every threshold. -/
theorem goodScaleMassUnbounded_of_levDeficit {c ρ : ℝ}
    (h : LevDeficit c ρ) : GoodScaleMassUnbounded c := by
  obtain ⟨-, hρ, -, hev⟩ := h
  intro M
  filter_upwards [hev,
    tendsto_scaleSet_harmonic.eventually_ge_atTop (M / ρ)] with n hn htot
  obtain ⟨G, hGsub, hband, hprop⟩ := hn
  refine ⟨G, hGsub.trans (scaleSet_subset_lowBandScales n), hband, ?_⟩
  calc M = ρ * (M / ρ) := by field_simp
    _ ≤ ρ * ∑ k ∈ scaleSet n, (1 : ℝ) / k :=
        mul_le_mul_of_nonneg_left htot hρ.le
    _ ≤ ∑ k ∈ G, (1 : ℝ) / k := hprop

/-- **Conditional bridge, weak form.** `GoodScaleMassUnbounded c` with
`c > 0` implies part (iii)'s rough sum tends to infinity. This strictly
weakens the hypothesis shape of `roughSum_tendsto_of_levDeficit` (no
proportion, wider scale range); the hypothesis itself is unproved. -/
theorem roughSum_tendsto_of_goodScaleMassUnbounded {c : ℝ} (hc : 0 < c)
    (h : GoodScaleMassUnbounded c) :
    Tendsto (roughSum true) atTop atTop :=
  roughSum_tendsto_of_bandMassUnbounded
    (bandMassUnbounded_of_goodScaleMassUnbounded hc h)

/-- **Falsifier shape (band mass).** If (iii)'s rough sum does not tend to
infinity, the total low-band weight is bounded along a subsequence: a
bounded-subsequence construction must deplete essentially all low bands
simultaneously, not merely move weight between them. -/
theorem exists_frequently_lowBandSum_lt_of_not_tendsto
    (h : ¬ Tendsto (roughSum true) atTop atTop) :
    ∃ M : ℝ, ∃ᶠ n : ℕ in atTop,
      ∑ k ∈ lowBandScales n, bandWeight n k < M := by
  by_contra hcon
  simp only [not_exists, not_frequently, not_lt] at hcon
  exact h (roughSum_tendsto_of_bandMassUnbounded fun M ↦
    (hcon M).mono fun n hn ↦ ⟨lowBandScales n, subset_rfl, hn⟩)

/-- **Falsifier shape (good scales).** If (iii)'s rough sum does not tend
to infinity, then for every `c > 0` the good scales (`c / k ≤ bandWeight`)
carry bounded harmonic mass along a subsequence — while the total
low-band harmonic mass tends to infinity, so the good proportion tends to
`0` along that subsequence. This is the exact depletion a refutation of
(iii) must achieve. -/
theorem exists_frequently_goodScaleMass_lt_of_not_tendsto {c : ℝ}
    (hc : 0 < c) (h : ¬ Tendsto (roughSum true) atTop atTop) :
    ∃ M : ℝ, ∃ᶠ n : ℕ in atTop, ∀ G ⊆ lowBandScales n,
      (∀ k ∈ G, c / (k : ℝ) ≤ bandWeight n k) →
      ∑ k ∈ G, (1 : ℝ) / k < M := by
  by_contra hcon
  push Not at hcon
  exact h (roughSum_tendsto_of_goodScaleMassUnbounded hc hcon)

/-- **Boundary control.** For `c ≤ 0` the weak hypothesis is vacuous:
every scale is "good" and the total harmonic mass already diverges. The
hypothesis `0 < c` in the bridge is essential. -/
theorem goodScaleMassUnbounded_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    GoodScaleMassUnbounded c := by
  intro M
  filter_upwards [tendsto_lowBandScales_harmonic.eventually_ge_atTop M]
    with n hn
  refine ⟨lowBandScales n, subset_rfl, fun k _ ↦ ?_, hn⟩
  exact (div_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg k)).trans
    (bandWeight_nonneg n k)

/-! ### Valuable tests: positive, falsifier/boundary controls -/

/-- Positive control: `a = 1` is always rough. -/
theorem rough_one (n : ℕ) : Rough n 1 := by
  rintro ⟨p, hp, hp1, -⟩
  have := hp.two_le
  omega

/-- Positive control: `a = n - 1` is rough for `n ≥ 2` (`n - a = 1`). -/
theorem rough_pred {n : ℕ} (hn : 2 ≤ n) : Rough n (n - 1) := by
  rintro ⟨p, hp, -, hpdvd⟩
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1] at hpdvd
  have := hp.two_le
  have : p ≤ 1 := Nat.le_of_dvd one_pos hpdvd
  omega

/-- Positive control: `1` is selected whenever `1 < n`, both conventions. -/
theorem one_mem_selected (b : Bool) {n : ℕ} (hn : 1 < n) :
    1 ∈ selected b n :=
  rough_mem_selected b le_rfl hn (rough_one n)

/-- Falsifier control: a good scale `k ≥ 1` forces `c ≤ k`; in particular no
fixed `c` can work at bounded scales, matching `bandWeight ≤ 1`. -/
theorem levDeficit_c_le {c : ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (h : c / (k : ℝ) ≤ bandWeight n k) : c ≤ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : c / (k : ℝ) ≤ 1 := h.trans (bandWeight_le_one n k)
  rw [div_le_one hkpos] at h1
  exact h1

/-- Boundary control: the scale range is empty for small `n` (`k = 0` is
never a scale). -/
theorem scaleSet_two : scaleSet 2 = ∅ := by decide

/-- Boundary control: every scale is at least `1`, so `1 / k` is a genuine
harmonic term. -/
theorem one_le_of_mem_scaleSet {n k : ℕ} (hk : k ∈ scaleSet n) : 1 ≤ k := by
  rw [scaleSet, mem_Icc] at hk
  omega

/-! ### Primorial suppression is confined to small scales (unconditional)

The bounded-subsequence candidates `n = k·y#` and `n = k·y# + 1` kill
every rough `a` up to `y` (resp. `y + 1`, except `a ∈ {1, 2}`): a prime
divisor of `a` (resp. of `a - 1`) divides both `n` (resp. `n - 1`) and
`a` (resp. `a - 1`), hence `n - a`. In band language the whole band
weight vanishes as soon as every prime below the band top divides `n`
(resp. `n - 1`). Suppression therefore reaches only scales
`2^(k+1) ≲ y`, while `lowBandScales n` reaches `k ≈ log₂ n / 4` with
`log n ≈ y` for primorial `n`: the killed scales are a vanishing
initial segment. Computation (`research/check_460_primorial_recovery.py`,
computational only) confirms recovery above the suppression scale:
`k · bandWeight ≥ 0.47` for every `10 ≤ k ≤ k_max` at `67#`, against an
exact residue-mean `k · mean ≈ 0.53–0.54`, and good-scale mass at
`c = 1/4` grows `0.250 → 1.264` from `19#` to `67#` (one dip at `53#`
when suppression reaches band `k = 5`). This falsifies the primorial
stall as a bounded-subsequence lead in the tested range; it is not a
proof for all primorials, let alone all `n`, and (i)/(iii) remain open. -/

/-- **Primorial band kill (unconditional).** If every prime below the band
top `2^(k+1)` divides `n` (e.g. `n` a multiple of the primorial `y#` with
`2^(k+1) ≤ y + 1`) and `k ≥ 1`, the band weight is exactly `0`: every
`a` in the band has a prime divisor `p ≤ a` dividing both `n` and `a`,
hence `n - a`, so no `a` in the band is rough. -/
theorem bandWeight_eq_zero_of_forall_prime_dvd {n k : ℕ} (hk : 1 ≤ k)
    (h : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ n) :
    bandWeight n k = 0 := by
  classical
  unfold bandWeight
  apply Finset.sum_eq_zero
  intro a ha
  rw [mem_filter, mem_Ico] at ha
  obtain ⟨⟨hlo, hhi⟩, _han, hrough⟩ := ha
  exfalso
  have ha2 : 2 ≤ a := le_trans (by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk) hlo
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hple : p ≤ a := Nat.le_of_dvd (by omega) hpa
  exact hrough ⟨p, hp, hple, Nat.dvd_sub (h p hp (by omega)) hpa⟩

/-- **Shifted primorial band kill (unconditional).** If every prime below
the band top divides `n - 1` (e.g. `n = k·y# + 1`) and `k ≥ 2`, the band
weight is exactly `0`: every `a ≥ 4` in the band has `a - 1 ≥ 3` with a
prime divisor `p ≤ a - 1` dividing both `n - 1` and `a - 1`, hence
`n - a`. The boundary survivors are `a = 1` (weight `1`) and `a = 2`
(weight `1/2`), the exact `3/2` control. -/
theorem bandWeight_eq_zero_of_forall_prime_dvd_pred {n k : ℕ} (hk : 2 ≤ k)
    (h : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ n - 1) :
    bandWeight n k = 0 := by
  classical
  unfold bandWeight
  apply Finset.sum_eq_zero
  intro a ha
  rw [mem_filter, mem_Ico] at ha
  obtain ⟨⟨hlo, hhi⟩, han, hrough⟩ := ha
  exfalso
  have ha4 : 4 ≤ a := le_trans (by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk) hlo
  obtain ⟨p, hp, hpa⟩ :=
    Nat.exists_prime_and_dvd (show a - 1 ≠ 1 by omega)
  have hple : p ≤ a - 1 := Nat.le_of_dvd (by omega) hpa
  have hdvd : p ∣ n - a := by
    have hsub := Nat.dvd_sub (h p hp (by omega)) hpa
    rwa [show n - 1 - (a - 1) = n - a by omega] at hsub
  exact hrough ⟨p, hp, by omega, hdvd⟩

/-- **Good scales escape primorial suppression.** A good scale
(`c / k ≤ bandWeight n k`, `c > 0`, `k ≥ 1`) forces some prime below the
band top to *not* divide `n`: primorial-type `n` can only lose the
initial scales, never a good scale above the suppression range. -/
theorem exists_prime_not_dvd_of_goodScale {c : ℝ} {n k : ℕ} (hc : 0 < c)
    (hk : 1 ≤ k) (hgood : c / (k : ℝ) ≤ bandWeight n k) :
    ∃ p : ℕ, p.Prime ∧ p < 2 ^ (k + 1) ∧ ¬ p ∣ n := by
  by_contra hcon
  push Not at hcon
  rw [bandWeight_eq_zero_of_forall_prime_dvd hk hcon] at hgood
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  exact absurd hgood (not_le.mpr (div_pos hc hkpos))

/-! ### What averaging can and cannot give

Part (iii) is pointwise: *every* large `n`. Averaging `bandWeight · k`
over a window of `n` can at best deliver existence and a small
*proportion* of bad `n` (reverse Markov below, using `bandWeight ≤ 1`);
it can never by itself empty the exceptional set, since a mean
arbitrarily close to the cap is compatible with a zero in every window
(`mean_ge_not_forall_pos`). The exact residue-mean of `bandWeight · k`
is `∑ a ∈ band, (1/a) ∏_{p ≤ a} (1 - 1/p)` (CRT independence per `a`),
computationally `k · mean ≈ 0.53–0.54` for `8 ≤ k ≤ 16`, so a mean lower
bound `≳ c/k` is the plausible analytic input — but converting it to
`GoodScaleMassUnbounded` for every `n` needs an exceptional-set
elimination step that averaging does not provide. That is the wall. -/

/-- **Averaging gives existence.** Some member of a nonempty window
attains at least the window mean. -/
theorem exists_ge_mean {ι : Type*} {W : Finset ι} (hW : W.Nonempty)
    (f : ι → ℝ) :
    ∃ i ∈ W, (∑ j ∈ W, f j) / W.card ≤ f i := by
  by_contra hcon
  push Not at hcon
  have hcard : (0 : ℝ) < W.card := by
    exact_mod_cast Finset.card_pos.mpr hW
  have hlt : ∑ j ∈ W, f j < ∑ _j ∈ W, (∑ j ∈ W, f j) / W.card :=
    Finset.sum_lt_sum_of_nonempty hW fun j hj ↦ hcon j hj
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at hlt
  exact lt_irrefl _ hlt

/-- **Reverse Markov: bad proportion from a mean lower bound.** For
`f ≤ 1` on a window `W` and threshold `t`, the bad set `{i ∈ W | f i < t}`
satisfies `(1 - t) · |bad| ≤ ∑ i ∈ W, (1 - f i)`. With a mean lower bound
`μ ≤ mean f` this bounds the bad proportion by `(1 - μ) / (1 - t)`;
it never shows the bad set is empty. -/
theorem one_sub_mul_card_bad_le {ι : Type*} {W : Finset ι} {f : ι → ℝ}
    {t : ℝ} (hf : ∀ i ∈ W, f i ≤ 1) :
    (1 - t) * ((W.filter (fun i ↦ f i < t)).card : ℝ) ≤
      ∑ i ∈ W, (1 - f i) := by
  classical
  calc (1 - t) * ((W.filter (fun i ↦ f i < t)).card : ℝ)
      = ∑ _i ∈ W.filter (fun i ↦ f i < t), (1 - t) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ W.filter (fun i ↦ f i < t), (1 - f i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mem_filter] at hi
        linarith [hi.2]
    _ ≤ ∑ i ∈ W, (1 - f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i hi _ ↦ by linarith [hf i hi]

/-- **Bad-`n` proportion at a fixed scale.** Instantiating reverse Markov
at `f n = bandWeight n k ≤ 1`: in any window `W` of `n`, the count of
`n` whose band `k` is below threshold `t` is controlled by the total
deficit `∑ n ∈ W, (1 - bandWeight n k)`. A mean lower bound
`bandWeight · k ≳ c/k` on average would make most `n` good at scale `k`;
pointwise (iii) needs every `n`, which this does not give. -/
theorem one_sub_mul_card_bad_bandWeight_le {W : Finset ℕ} {k : ℕ} {t : ℝ} :
    (1 - t) * ((W.filter (fun n ↦ bandWeight n k < t)).card : ℝ) ≤
      ∑ n ∈ W, (1 - bandWeight n k) :=
  one_sub_mul_card_bad_le fun n _ ↦ bandWeight_le_one n k

/-- **Falsifier control: mean does not imply pointwise.** For every `m`
there is `f : ℕ → ℝ` with `0 ≤ f ≤ 1`, window sum at least `m` over
`range (m + 1)` (mean at least `m / (m + 1)`, arbitrarily close to the
cap `1`), yet `f 0 = 0`. Averaging alone can never prove a pointwise
statement like (iii); an exceptional-set argument is indispensable. -/
theorem mean_ge_not_forall_pos (m : ℕ) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      (m : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), f i ∧ f 0 = 0 := by
  refine ⟨fun i ↦ if i = 0 then 0 else 1, fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi], ?_, by simp⟩
  have hsum : ∑ i ∈ Finset.range (m + 1), (if i = 0 then (0 : ℝ) else 1) = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp
  rw [hsum]

/-! ### Exceptional sets are periodic; second moments alone cannot empty them

At a fixed scale `k`, `bandWeight n k` depends on `n` only through the
residues `n mod p` for primes `p < 2^(k+1)`: shifting `n` by any common
multiple `M` of those primes (e.g. the primorial) leaves the band weight
unchanged, once the band lies below `n`. Hence a single bad `n` at scale
`k` propagates to the whole arithmetic progression `n + jM`: in a window
of `J` periods the bad count is at least `J`, i.e. bad density at least
`1 / M`. Exceptional-set elimination by averaging over `n` therefore
needs a bad-density bound *below* `1 / M` — with `M` primorial in
`2^(k+1)`, far beyond what first/second moments over feasible windows
deliver, and `secondMoment_ge_not_forall_pos` shows moment data alone
(mean and second moment at the cap, total squared deficit `≤ 1`) is
compatible with a zero in every window. The finite Paley–Zygmund bound
below is what the second moment *does* give: a lower bound on the good
count, never emptiness. The usable elimination criterion is exact:
`good_of_deficit_lt` — if the total deficit over `J` periods is below
`(1 - t) * J`, then `n` itself is good at threshold `t`. Proving that
deficit bound for the concrete `bandWeight` at some `t = c / k`, for
every large `n` and unboundedly many scales, is the remaining wall;
(i)/(iii) remain open. -/

/-- **Roughness is periodic in `n`.** If every prime `p ≤ a` divides `M`
and `a ≤ n`, then `a` is rough for `n + M` iff it is rough for `n`:
`p ∣ n + M - a = (n - a) + M` iff `p ∣ n - a`. -/
theorem rough_add_period {n a M : ℕ} (ha : a ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p ≤ a → p ∣ M) :
    Rough (n + M) a ↔ Rough n a := by
  have hsub : n + M - a = (n - a) + M := by omega
  constructor
  · intro h ⟨p, hp, hpa, hpdvd⟩
    exact h ⟨p, hp, hpa, by
      rw [hsub]
      exact dvd_add hpdvd (hM p hp hpa)⟩
  · intro h ⟨p, hp, hpa, hpdvd⟩
    exact h ⟨p, hp, hpa, by
      rw [hsub] at hpdvd
      have hsub' := Nat.dvd_sub' hpdvd (hM p hp hpa)
      rwa [Nat.add_sub_cancel] at hsub'⟩

/-- **Band weight is periodic in `n` (unconditional).** If the band lies
below `n` and every prime below the band top divides `M`, then
`bandWeight (n + M) k = bandWeight n k`. -/
theorem bandWeight_add_period {n k M : ℕ} (hn : 2 ^ (k + 1) ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ M) :
    bandWeight (n + M) k = bandWeight n k := by
  classical
  unfold bandWeight
  congr 1
  apply Finset.filter_congr
  intro a ha
  rw [mem_Ico] at ha
  have han : a < n := lt_of_lt_of_le ha.2 hn
  have hrough : Rough (n + M) a ↔ Rough n a :=
    rough_add_period han.le fun p hp hpa ↦ hM p hp (lt_of_le_of_lt hpa ha.2)
  constructor
  · rintro ⟨-, hr⟩
    exact ⟨han, hrough.mp hr⟩
  · rintro ⟨-, hr⟩
    exact ⟨lt_of_lt_of_le han (Nat.le_add_right n M), hrough.mpr hr⟩

/-- Iterated period shift: `bandWeight (n + j * M) k = bandWeight n k`. -/
theorem bandWeight_add_mul_period {n k M : ℕ} (hn : 2 ^ (k + 1) ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ M) (j : ℕ) :
    bandWeight (n + j * M) k = bandWeight n k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : n + (j + 1) * M = (n + j * M) + M := by ring
    rw [h1, bandWeight_add_period (le_trans hn (Nat.le_add_right n (j * M))) hM, ih]

/-- **Bad `n` propagates: bad count over `J` periods is at least `J`.**
If `bandWeight n k < t` and `M > 0` is a period as above, the window
`[n, n + J * M)` contains at least `J` bad values `n + j * M`, `j < J`:
bad density at scale `k` is at least `1 / M` in every such window
anchored at a bad `n`. -/
theorem card_bad_translates_le {n k M J : ℕ} {t : ℝ} (hMpos : 0 < M)
    (hn : 2 ^ (k + 1) ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ M)
    (hbad : bandWeight n k < t) :
    J ≤ ((Finset.Ico n (n + J * M)).filter
      (fun m ↦ bandWeight m k < t)).card := by
  classical
  have hsub : (Finset.range J).image (fun j ↦ n + j * M) ⊆
      (Finset.Ico n (n + J * M)).filter (fun m ↦ bandWeight m k < t) := by
    intro m hm
    rw [mem_image] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    rw [mem_range] at hj
    rw [mem_filter, mem_Ico]
    refine ⟨⟨Nat.le_add_right n (j * M), ?_⟩, ?_⟩
    · have : j * M < J * M := (Nat.mul_lt_mul_right hMpos).mpr hj
      omega
    · rw [bandWeight_add_mul_period hn hM j]
      exact hbad
  have hinj : Set.InjOn (fun j ↦ n + j * M) (Finset.range J) := by
    intro i _ j _ hij
    change n + i * M = n + j * M at hij
    have hmul : i * M = j * M := by omega
    exact Nat.eq_of_mul_eq_mul_right hMpos hmul
  calc J = ((Finset.range J).image (fun j ↦ n + j * M)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ ((Finset.Ico n (n + J * M)).filter
        (fun m ↦ bandWeight m k < t)).card :=
        Finset.card_le_card hsub

/-- **Exact elimination criterion (count form).** Contrapositive of
propagation: if the bad count in `[n, n + J * M)` is below `J`, then `n`
itself is good at threshold `t`. Averaging must beat bad density
`1 / M` to eliminate the exceptional set at scale `k`. -/
theorem good_of_bad_card_lt {n k M J : ℕ} {t : ℝ} (hMpos : 0 < M)
    (hn : 2 ^ (k + 1) ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ M)
    (hcard : ((Finset.Ico n (n + J * M)).filter
      (fun m ↦ bandWeight m k < t)).card < J) :
    t ≤ bandWeight n k := by
  by_contra h
  push Not at h
  exact absurd (card_bad_translates_le hMpos hn hM h) (not_le.mpr hcard)

/-- **Exact elimination criterion (deficit form).** If the total deficit
`∑ m ∈ [n, n + J * M), (1 - bandWeight m k)` is below `(1 - t) * J`
(with `t < 1`), then `n` is good at threshold `t`: otherwise reverse
Markov plus propagation force deficit at least `(1 - t) * J`. In density
terms the mean deficit over the window must be below `(1 - t) / M`.
This is the precise input an averaging proof of (iii) would need at
unboundedly many scales; it is unproved, and (iii) remains open. -/
theorem good_of_deficit_lt {n k M J : ℕ} {t : ℝ} (hMpos : 0 < M)
    (hn : 2 ^ (k + 1) ≤ n)
    (hM : ∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ∣ M)
    (ht : t < 1)
    (hdef : ∑ m ∈ Finset.Ico n (n + J * M), (1 - bandWeight m k) <
      (1 - t) * J) :
    t ≤ bandWeight n k := by
  by_contra h
  push Not at h
  have hcard : J ≤ ((Finset.Ico n (n + J * M)).filter
      (fun m ↦ bandWeight m k < t)).card :=
    card_bad_translates_le hMpos hn hM h
  have hrev := one_sub_mul_card_bad_bandWeight_le
    (W := Finset.Ico n (n + J * M)) (k := k) (t := t)
  have hJ : (1 - t) * (J : ℝ) ≤
      (1 - t) * (((Finset.Ico n (n + J * M)).filter
        (fun m ↦ bandWeight m k < t)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith)
  linarith

/-- **Finite Paley–Zygmund (second moment gives good count, not
emptiness).** For nonnegative `f` on a window `W` and threshold `t ≥ 0`,
either the total is at most `t * |W|`, or
`(∑ f - t * |W|)^2 ≤ |{i ∈ W | t ≤ f i}| * ∑ f^2` (Cauchy–Schwarz on
the good set). A mean lower bound plus a second-moment upper bound thus
lower-bounds the good count; it never shows the bad set is empty. -/
theorem paleyZygmund_good_card {ι : Type*} {W : Finset ι} {f : ι → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hf : ∀ i ∈ W, 0 ≤ f i) :
    (∑ i ∈ W, f i) ≤ t * W.card ∨
      ((∑ i ∈ W, f i) - t * W.card) ^ 2 ≤
        ((W.filter (fun i ↦ t ≤ f i)).card : ℝ) * ∑ i ∈ W, f i ^ 2 := by
  classical
  by_cases hle : (∑ i ∈ W, f i) ≤ t * W.card
  · exact Or.inl hle
  · refine Or.inr ?_
    push Not at hle
    set G := W.filter (fun i ↦ t ≤ f i) with hG
    have hsplit : ∑ i ∈ W, f i =
        (∑ i ∈ W \ G, f i) + ∑ i ∈ G, f i :=
      (Finset.sum_sdiff (s₁ := G) (s₂ := W) (f := f)
        (Finset.filter_subset _ _)).symm
    have hbad : ∑ i ∈ W \ G, f i ≤ t * W.card := by
      calc ∑ i ∈ W \ G, f i ≤ ∑ _i ∈ W \ G, t := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_sdiff, hG, mem_filter] at hi
            by_contra hlt
            push Not at hlt
            exact hi.2 ⟨hi.1, hlt.le⟩
        _ = t * (W \ G).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ t * W.card :=
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset))
              ht
    have hgood_nonneg : 0 ≤ ∑ i ∈ G, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_of_mem_filter i hi)
    have hle_good : (∑ i ∈ W, f i) - t * W.card ≤ ∑ i ∈ G, f i := by
      linarith [hsplit, hbad]
    have hcs : (∑ i ∈ G, f i) ^ 2 ≤
        (G.card : ℝ) * ∑ i ∈ G, f i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ)) f
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one] at h
      exact h
    have hsq_le : ∑ i ∈ G, f i ^ 2 ≤ ∑ i ∈ W, f i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ sq_nonneg (f i)
    have hcard_nonneg : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
    calc ((∑ i ∈ W, f i) - t * W.card) ^ 2
        ≤ (∑ i ∈ G, f i) ^ 2 :=
          sq_le_sq' (by linarith) hle_good
      _ ≤ (G.card : ℝ) * ∑ i ∈ G, f i ^ 2 := hcs
      _ ≤ (G.card : ℝ) * ∑ i ∈ W, f i ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hcard_nonneg

/-- **Falsifier control: second moment does not imply pointwise.** For
every `m` there is `f : ℕ → ℝ` with `0 ≤ f ≤ 1`, first moment and
second moment over `range (m + 1)` both at least `m` (mean and mean
square within `1 / (m + 1)` of the cap), total squared deficit
`∑ (1 - f i)^2 ≤ 1`, yet `f 0 = 0`. No first/second-moment data over a
window can by itself empty the exceptional set; the period structure
above (bad density `≥ 1 / M`) is the obstruction any elimination must
beat. -/
theorem secondMoment_ge_not_forall_pos (m : ℕ) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      (m : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), f i ∧
      (m : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), f i ^ 2 ∧
      ∑ i ∈ Finset.range (m + 1), (1 - f i) ^ 2 ≤ 1 ∧ f 0 = 0 := by
  refine ⟨fun i ↦ if i = 0 then 0 else 1, fun i ↦ by
    by_cases hi : i = 0 <;> simp [hi], ?_, ?_, ?_, by simp⟩
  · have hsum : ∑ i ∈ Finset.range (m + 1), (if i = 0 then (0 : ℝ) else 1)
        = m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    rw [hsum]
  · have hsum : ∑ i ∈ Finset.range (m + 1),
        (if i = 0 then (0 : ℝ) else 1) ^ 2 = m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    rw [hsum]
  · have hsum : ∑ i ∈ Finset.range (m + 1),
        (1 - (if i = 0 then (0 : ℝ) else 1)) ^ 2 = 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    rw [hsum]

end FCReference.Erdos460.RoughTail
