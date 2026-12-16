/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module

public import FC460Reference
public import PrimeNumberTheoremAnd.BrunTitchmarsh

/-!
# Erdős 460(iii): the rough tail above `n^ε` is uniformly bounded

Definitions are the verbatim Formal Conjectures ones in `FC460Reference`
(`FCReference.Erdos460.Rough`, `selected`, `roughSum`).

`Rough n a` says that no prime `p ≤ a` divides `n - a`. So for a rough `a` in a
dyadic band `[A, 2A)`, the number `n - a` has no prime factor `≤ A`, and the values
`n - a` lie in an interval of length `A`. The Selberg-sieve (Brun–Titchmarsh) count of
`PrimeNumberTheoremAnd.BrunTitchmarsh` (Arend Mellendijk, Apache 2.0; see
`LICENSE-PNT.txt`) with sifting level `z = A^(1/5)` gives at most `35 A / log A` such
`a`, hence reciprocal weight at most `35 / log A` on the band. Summing over the dyadic
bands from `A₀` to `n` gives

  `∑_{A₀ ≤ a < n, Rough n a} 1/a ≤ (70 / log 2) · (1 + log (log n / log A₀))`

for all `2 ≤ A₀ ≤ n`, with no dependence on the greedy selection. With `A₀ ≈ n^ε` the
right side is a constant depending only on `ε`, which gives the reduction
`roughSum_tendsto_iff`: part (iii) holds iff the selected rough sum restricted to
`a < n^ε` tends to infinity, for any fixed `ε > 0` and either zero convention.

This is a reduction lemma. It does not decide part (iii).
-/

@[expose] public section

open Filter Finset

namespace FCReference.Erdos460.RoughTail

open Classical in
/-- The PNT+ Brun–Titchmarsh sifted count for an interval, restated as a cardinality. -/
theorem sifted_card_le (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    ((((Finset.Icc (Nat.ceil x) (Nat.floor (x + y))).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ d)).card : ℕ) : ℝ) ≤
      2 * y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
  have h1 := BrunTitchmarsh.siftedSum_eq_card x y z (le_of_lt hz)
  have h2 := BrunTitchmarsh.siftedSum_le x y z hx hy hz
  rw [h1] at h2
  exact h2

/-- **Band count.** At most `35 A / log A` rough `a` lie in `[A, 2A)` below `n`. -/
theorem band_card_le (n A : ℕ) (hA : 2 ≤ A) (t : Finset ℕ)
    (ht : ∀ a ∈ t, A ≤ a ∧ a < 2 * A ∧ a < n ∧ Rough n a) :
    (t.card : ℝ) ≤ 35 * (A : ℝ) / Real.log A := by
  have hA1 : (1 : ℝ) < A := by exact_mod_cast (show 1 < A by omega)
  have hA0 : (0 : ℝ) < A := by linarith
  have hLA : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = (A : ℝ) ^ ((1 : ℝ) / 5) := ⟨_, rfl⟩
  have hz1 : 1 < z := by rw [hzdef]; exact Real.one_lt_rpow hA1 (by norm_num)
  have hz0 : 0 < z := by linarith
  have hzA : z ≤ A := by
    rw [hzdef]
    calc (A : ℝ) ^ ((1 : ℝ) / 5) ≤ (A : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1.le (by norm_num)
      _ = A := Real.rpow_one _
  have hz5 : z ^ 5 = (A : ℝ) := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have hlogz : Real.log z = Real.log A / 5 := by
    rw [hzdef, Real.log_rpow hA0]
    ring
  have hL : 0 < Real.log z := Real.log_pos hz1
  have hxpos : (0 : ℝ) < ((n - 2 * A : ℕ) : ℝ) + 1 / 2 := by positivity
  have hcard := sifted_card_le (((n - 2 * A : ℕ) : ℝ) + 1 / 2) (A : ℝ) z hxpos hA0 hz1
  have hmain : (t.card : ℝ) ≤ 2 * (A : ℝ) / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
    refine le_trans ?_ hcard
    rw [Nat.cast_le]
    apply Finset.card_le_card_of_injOn (fun a ↦ n - a)
    · intro a ha
      have ha' : a ∈ t := by simpa using ha
      obtain ⟨h1, h2, h3, h4⟩ := ht a ha'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · apply Nat.ceil_le.mpr
        have hle : n - 2 * A + 1 ≤ n - a := by omega
        have hle' : ((n - 2 * A + 1 : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_add, Nat.cast_one] at hle'
        linarith
      · apply Nat.le_floor
        have hle : n - a ≤ n - 2 * A + A := by omega
        have hle' : ((n - a : ℕ) : ℝ) ≤ ((n - 2 * A + A : ℕ) : ℝ) := by exact_mod_cast hle
        rw [Nat.cast_add] at hle'
        linarith
      · intro p hp hpz hdvd
        have hpA : (p : ℝ) ≤ A := hpz.trans hzA
        have hpA' : p ≤ A := by exact_mod_cast hpA
        unfold Rough Proper at h4
        exact h4 ⟨p, hp, by omega, hdvd⟩
    · intro a ha b hb hab
      have ha' : a ∈ t := by simpa using ha
      have hb' : b ∈ t := by simpa using hb
      have hab' : n - a = n - b := hab
      have := (ht a ha').2.2.1
      have := (ht b hb').2.2.1
      omega
  refine hmain.trans ?_
  have hu : 1 + Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos hz0]
  have hlz : Real.log z ≤ z := by linarith
  have h3 : (1 + Real.log z) ^ 3 ≤ z ^ 3 := by
    have h0 : 0 ≤ 1 + Real.log z := by linarith
    exact pow_le_pow_left₀ h0 hu 3
  have key : (1 + Real.log z) ^ 3 * Real.log z ≤ z ^ 4 := by
    calc (1 + Real.log z) ^ 3 * Real.log z ≤ z ^ 3 * z :=
          mul_le_mul h3 hlz hL.le (by positivity)
      _ = z ^ 4 := by ring
  have herr : 5 * z * (1 + Real.log z) ^ 3 ≤ 5 * (A : ℝ) / Real.log z := by
    rw [le_div_iff₀ hL, ← hz5]
    calc 5 * z * (1 + Real.log z) ^ 3 * Real.log z
        = 5 * z * ((1 + Real.log z) ^ 3 * Real.log z) := by ring
      _ ≤ 5 * z * z ^ 4 := by gcongr
      _ = 5 * z ^ 5 := by ring
  have hsum : 2 * (A : ℝ) / Real.log z + 5 * (A : ℝ) / Real.log z
      = 35 * (A : ℝ) / Real.log A := by
    rw [hlogz]
    field_simp
    ring
  linarith

/-- **Band weight.** The rough reciprocal weight on `[A, 2A)` is at most `35 / log A`. -/
theorem band_sum_le (n A : ℕ) (hA : 2 ≤ A) (t : Finset ℕ)
    (ht : ∀ a ∈ t, A ≤ a ∧ a < 2 * A ∧ a < n ∧ Rough n a) :
    ∑ a ∈ t, (1 : ℝ) / a ≤ 35 / Real.log A := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hLA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  calc ∑ a ∈ t, (1 : ℝ) / a ≤ ∑ _a ∈ t, (1 : ℝ) / A := by
        apply Finset.sum_le_sum
        intro a ha
        apply one_div_le_one_div_of_le hA0
        exact_mod_cast (ht a ha).1
    _ = (t.card : ℝ) / A := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (35 * (A : ℝ) / Real.log A) / A := by
        gcongr
        exact band_card_le n A hA t ht
    _ = 35 / Real.log A := by
        field_simp

/-- **Dyadic band weight.** On the band `Nat.log 2 a = k` the rough weight is at most
`(35 / log 2) / k`. -/
theorem dyadic_band_le (n k : ℕ) (hk : 1 ≤ k) (t : Finset ℕ)
    (ht : ∀ a ∈ t, Nat.log 2 a = k ∧ a < n ∧ Rough n a) :
    ∑ a ∈ t, (1 : ℝ) / a ≤ (35 / Real.log 2) / k := by
  have hA : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h := band_sum_le n (2 ^ k) hA t (fun a ha ↦ by
    obtain ⟨h1, h2, h3⟩ := ht a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [Nat.log_zero_right] at h1
      omega
    have hlo : 2 ^ k ≤ a := by
      have h' := Nat.pow_log_le_self 2 ha0
      rwa [h1] at h'
    have hhi : a < 2 * 2 ^ k := by
      have h' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a
      rw [h1, pow_succ] at h'
      omega
    exact ⟨hlo, hhi, h2, h3⟩)
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog] at h
  calc _ ≤ 35 / (k * Real.log 2) := h
    _ = (35 / Real.log 2) / k := by rw [div_div, mul_comm (Real.log 2)]

/-- Integral comparison for a block of the harmonic series. -/
theorem sum_Icc_inv_le (k0 K : ℕ) (hk0 : 1 ≤ k0) (hK : k0 ≤ K) :
    ∑ k ∈ Finset.Icc k0 K, (1 : ℝ) / k ≤ 1 / k0 + Real.log K - Real.log k0 := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
    have step : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) - Real.log K := by
      push_cast
      have h := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < K + 1) hKpos)
      rw [Real.log_div hK1 hKpos.ne'] at h
      have e : 1 - (((K : ℝ) + 1) / K)⁻¹ = 1 / ((K : ℝ) + 1) := by
        rw [inv_div]
        field_simp
        ring
      linarith
    linarith

/-- **Tail lemma.** For `2 ≤ A₀ ≤ n`, the reciprocal weight of any set of rough `a` in
`[A₀, n)` is at most `(70 / log 2) · (1 + log (log n / log A₀))`. No greedy hypothesis. -/
theorem roughTail_le (n A₀ : ℕ) (hA₀ : 2 ≤ A₀) (hn : A₀ ≤ n) (s : Finset ℕ)
    (hs : ∀ a ∈ s, A₀ ≤ a ∧ a < n ∧ Rough n a) :
    ∑ a ∈ s, (1 : ℝ) / a ≤
      (70 / Real.log 2) * (1 + Real.log (Real.log n / Real.log A₀)) := by
  have hk0 : 0 < Nat.log 2 A₀ := Nat.log_pos (by norm_num) hA₀
  have hkK : Nat.log 2 A₀ ≤ Nat.log 2 n := Nat.log_mono_right hn
  have hmaps : ∀ a ∈ s, Nat.log 2 a ∈ Finset.Icc (Nat.log 2 A₀) (Nat.log 2 n) := by
    intro a ha
    obtain ⟨h1, h2, _⟩ := hs a ha
    exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right h1, Nat.log_mono_right h2.le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < 35 / Real.log 2 := div_pos (by norm_num) hlog2
  have hband : ∀ k ∈ Finset.Icc (Nat.log 2 A₀) (Nat.log 2 n),
      ∑ a ∈ s.filter (fun a ↦ Nat.log 2 a = k), (1 : ℝ) / a ≤
        (35 / Real.log 2) * (1 / k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hk0 (Finset.mem_Icc.mp hk).1
    have h := dyadic_band_le n k hk1 (s.filter (fun a ↦ Nat.log 2 a = k)) (by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨_, h2, h3⟩ := hs a ha.1
      exact ⟨ha.2, h2, h3⟩)
    rwa [div_eq_mul_one_div (35 / Real.log 2)] at h
  refine (Finset.sum_le_sum hband).trans ?_
  rw [← Finset.mul_sum]
  have hharm := sum_Icc_inv_le (Nat.log 2 A₀) (Nat.log 2 n) hk0 hkK
  -- Real-variable facts.
  have hA₀1 : (1 : ℝ) < A₀ := by exact_mod_cast (show 1 < A₀ by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hLA : 0 < Real.log (A₀ : ℝ) := Real.log_pos hA₀1
  have hLn : Real.log (A₀ : ℝ) ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have hk0R : (1 : ℝ) ≤ (Nat.log 2 A₀ : ℝ) := by exact_mod_cast hk0
  have hKR : (Nat.log 2 A₀ : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hkK
  have hKlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have h' : ((2 : ℝ)) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hAlog : Real.log (A₀ : ℝ) ≤ ((Nat.log 2 A₀ : ℝ) + 1) * Real.log 2 := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) A₀
    have h' : (A₀ : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 A₀ + 1) := by exact_mod_cast h.le
    have := Real.log_le_log (by linarith) h'
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hcross : (Nat.log 2 n : ℝ) * Real.log A₀ ≤ 2 * (Nat.log 2 A₀ : ℝ) * Real.log n := by
    calc (Nat.log 2 n : ℝ) * Real.log A₀
        ≤ (Nat.log 2 n : ℝ) * (((Nat.log 2 A₀ : ℝ) + 1) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hAlog (Nat.cast_nonneg _)
      _ ≤ (Nat.log 2 n : ℝ) * ((2 * (Nat.log 2 A₀ : ℝ)) * Real.log 2) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) hlog2.le
      _ = 2 * (Nat.log 2 A₀ : ℝ) * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
      _ ≤ 2 * (Nat.log 2 A₀ : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_left hKlog (by positivity)
  have hRpos : 0 < Real.log n / Real.log A₀ := div_pos (by linarith) hLA
  have hR1 : 0 ≤ Real.log (Real.log n / Real.log A₀) :=
    Real.log_nonneg ((one_le_div hLA).mpr hLn)
  have hratio : (Nat.log 2 n : ℝ) / (Nat.log 2 A₀ : ℝ) ≤ 2 * Real.log n / Real.log A₀ := by
    rw [div_le_div_iff₀ (by linarith) hLA]
    linarith
  have hdiff : Real.log (Nat.log 2 n : ℝ) - Real.log (Nat.log 2 A₀ : ℝ) ≤
      Real.log 2 + Real.log (Real.log n / Real.log A₀) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_mul (by norm_num) hRpos.ne']
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    calc (Nat.log 2 n : ℝ) / (Nat.log 2 A₀ : ℝ) ≤ 2 * Real.log n / Real.log A₀ := hratio
      _ = 2 * (Real.log n / Real.log A₀) := by ring
  have hinv : 1 / (Nat.log 2 A₀ : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk0R
  have hlog2lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  calc (35 / Real.log 2) * ∑ k ∈ Finset.Icc (Nat.log 2 A₀) (Nat.log 2 n), (1 : ℝ) / k
      ≤ (35 / Real.log 2) * (1 / (Nat.log 2 A₀ : ℝ) + Real.log (Nat.log 2 n : ℝ) -
          Real.log (Nat.log 2 A₀ : ℝ)) := mul_le_mul_of_nonneg_left hharm hC.le
    _ ≤ (35 / Real.log 2) * (2 * (1 + Real.log (Real.log n / Real.log A₀))) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        linarith
    _ = (70 / Real.log 2) * (1 + Real.log (Real.log n / Real.log A₀)) := by ring

open Classical in
/-- The selected rough sum restricted to `a < n^ε`. -/
noncomputable def lowRoughSum (includeZero : Bool) (ε : ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ (selected includeZero n).filter (fun a ↦ Rough n a ∧ (a : ℝ) < (n : ℝ) ^ ε),
    (1 : ℝ) / a

/-- The uniform bound for the part of `roughSum` above `n^ε`. -/
noncomputable def tailConst (ε : ℝ) : ℝ :=
  (70 / Real.log 2) * (1 + Real.log (1 / min ε 1))

theorem lowRoughSum_le_roughSum (b : Bool) (ε : ℝ) (n : ℕ) :
    lowRoughSum b ε n ≤ roughSum b n := by
  unfold lowRoughSum roughSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  · intro a _ _
    positivity

open Classical in
/-- **Uniform tail.** Eventually `roughSum ≤ lowRoughSum + tailConst ε`. -/
theorem roughSum_le_lowRoughSum_add (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, roughSum b n ≤ lowRoughSum b ε n + tailConst ε := by
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 2, h2] with n hn hnε
  obtain ⟨A₀, hA₀def⟩ : ∃ A₀ : ℕ, A₀ = min ⌈(n : ℝ) ^ ε⌉₊ n := ⟨_, rfl⟩
  have hceil : (2 : ℕ) ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
    have := hnε.trans (Nat.le_ceil ((n : ℝ) ^ ε))
    exact_mod_cast this
  have hA₀2 : 2 ≤ A₀ := by rw [hA₀def]; exact le_min hceil hn
  have hA₀n : A₀ ≤ n := by rw [hA₀def]; exact min_le_right _ _
  unfold roughSum
  rw [← Finset.sum_filter_add_sum_filter_not ((selected b n).filter (Rough n))
    (fun a ↦ (a : ℝ) < (n : ℝ) ^ ε)]
  apply add_le_add
  · unfold lowRoughSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1.1, ha.1.2, ha.2⟩
    · intro a _ _
      positivity
  · have htail := roughTail_le n A₀ hA₀2 hA₀n
      (((selected b n).filter (Rough n)).filter (fun a ↦ ¬ (a : ℝ) < (n : ℝ) ^ ε)) (by
        intro a ha
        simp only [Finset.mem_filter, not_lt] at ha
        have hsel := ha.1.1
        simp only [selected, Finset.mem_filter] at hsel
        refine ⟨?_, hsel.2.2, ha.1.2⟩
        rw [hA₀def]
        exact (min_le_left _ _).trans (Nat.ceil_le.mpr ha.2))
    refine htail.trans ?_
    unfold tailConst
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    apply mul_le_mul_of_nonneg_left _ (div_pos (by norm_num) hlog2).le
    have hm : 0 < min ε 1 := lt_min hε one_pos
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hA₀1 : (1 : ℝ) < A₀ := by exact_mod_cast (show 1 < A₀ by omega)
    have hLA : 0 < Real.log (A₀ : ℝ) := Real.log_pos hA₀1
    have hLn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hA₀ge : (n : ℝ) ^ (min ε 1) ≤ (A₀ : ℝ) := by
      rw [hA₀def, Nat.cast_min]
      apply le_min
      · exact (Real.rpow_le_rpow_of_exponent_le hn1.le (min_le_left _ _)).trans
          (Nat.le_ceil _)
      · calc (n : ℝ) ^ (min ε 1) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1.le (min_le_right _ _)
          _ = n := Real.rpow_one _
    have hlogA : min ε 1 * Real.log n ≤ Real.log A₀ := by
      rw [← Real.log_rpow hnpos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hnpos _) hA₀ge
    have hR : Real.log n / Real.log A₀ ≤ 1 / min ε 1 := by
      rw [div_le_div_iff₀ hLA hm]
      linarith
    have := Real.log_le_log (div_pos hLn hLA) hR
    linarith

/-- **Reduction for part (iii).** For every `ε > 0` and either zero convention, the rough
sum tends to infinity iff its part over `a < n^ε` does. -/
theorem roughSum_tendsto_iff (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (roughSum b) atTop atTop ↔ Tendsto (lowRoughSum b ε) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-tailConst ε) h)
    filter_upwards [roughSum_le_lowRoughSum_add b hε] with n hn
    change roughSum b n + -tailConst ε ≤ lowRoughSum b ε n
    linarith
  · intro h
    exact tendsto_atTop_mono (lowRoughSum_le_roughSum b ε) h

/-- The FC part (iii) statement, reduced to the range below `n^ε`. -/
theorem erdos_460_parts_iii_iff_low {ε : ℝ} (hε : 0 < ε) :
    Tendsto (roughSum true) atTop atTop ↔ Tendsto (lowRoughSum true ε) atTop atTop :=
  roughSum_tendsto_iff true hε

end FCReference.Erdos460.RoughTail
