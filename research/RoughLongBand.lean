module

public import RoughDyadicMass
public import PrimeNumberTheoremAnd.BrunTitchmarsh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped BigOperators
open Filter Real

namespace Erdos460.RoughLongBand

open Erdos460.RoughDyadicMass

/-! ## L1: rough translates in a band avoid all small primes -/

/-- L1a. A rough translate whose offset is at least z has no prime factor at most z. -/
theorem rough_not_dvd {n m : ℕ} (hm : m ∈ roughSet n) {z : ℝ}
    (hz : z ≤ ((n - m : ℕ) : ℝ)) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) ≤ z) :
    ¬ p ∣ m := by
  classical
  intro hdvd
  have hr : Rough m (n - m) := (Finset.mem_filter.mp hm).2
  rcases hr with h1 | h
  · subst h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
  · have h' : ((n - m : ℕ) : ℝ) < p := by exact_mod_cast h p hp hdvd
    linarith

/-- Integers in [L, L+Y] with no prime factor at most z. -/
noncomputable def siftedInterval (L Y : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc L (L + Y)).filter fun m => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ m

/-- Left end of a window of length 2^(k+1) containing the translates of shell k. -/
def bandStart (n k : ℕ) : ℕ := max 1 (n + 1 - 2 ^ (k + 1))

theorem one_le_bandStart (n k : ℕ) : 1 ≤ bandStart n k := le_max_left _ _

/-- Only the square-root sieve level is needed in the long bands. -/
def AboveSqrt (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ ∀ m ∈ A, ∀ p : ℕ, p.Prime → p ∣ m → n - m < p ^ 2

theorem rough_square (n : ℕ) : AboveSqrt n (roughSet n) := by
  classical
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro m hm p hp hd
  have h : n - m < p := by
    by_contra! he
    exact rough_not_dvd hm (le_refl _) p hp (by exact_mod_cast he) hd
  nlinarith [hp.two_le]

def countBand (A : Finset ℕ) (n k : ℕ) :=
  (A.filter fun m => Nat.log 2 (n-m) = k).card

theorem countBand_le_sifted (n k : ℕ) (A : Finset ℕ) (hA : AboveSqrt n A) {z : ℝ} (hz : z * z ≤ (2 : ℝ) ^ k) :
    countBand A n k ≤ (siftedInterval (bandStart n k) (2 ^ (k + 1)) z).card := by
  classical
  unfold countBand siftedInterval
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmr, hk⟩ := Finset.mem_filter.mp hm
  have hi := Finset.mem_Ico.mp (hA.1 hmr)
  have hd : n - m ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 hd
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - m)
  rw [hk] at h1 h2
  have h2' : n - m < 2 ^ (k + 1) := h2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact max_le (by omega) (by omega)
  · have := le_max_right 1 (n + 1 - 2 ^ (k + 1))
    unfold bandStart
    omega
  · intro p hp hpz
    have h1' : (2 : ℝ) ^ k ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
    intro hdvd
    have hlt : ((n - m : ℕ) : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hA.2 m hmr p hp hdvd
    exact (not_le_of_gt hlt) (by rw [sq]; exact (mul_self_le_mul_self (by positivity) hpz).trans (hz.trans h1'))

theorem countBand_le_pow (n k : ℕ) (A : Finset ℕ) (hA : AboveSqrt n A) : countBand A n k ≤ 2 ^ k := by
  classical
  unfold countBand
  have hsub : A.filter (fun m => Nat.log 2 (n - m) = k) ⊆
      Finset.Icc (n + 1 - 2 ^ (k + 1)) (n - 2 ^ k) := by
    intro m hm
    obtain ⟨hmr, hk⟩ := Finset.mem_filter.mp hm
    have hi := Finset.mem_Ico.mp (hA.1 hmr)
    have hd : n - m ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 2 hd
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - m)
    rw [hk] at h1 h2
    have h2' : n - m < 2 ^ (k + 1) := h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- L1b. The survivor count of shell k is at most a sifted interval count, for
any sieving level z ≤ 2^k. -/
theorem shellCount_le_sifted (n k : ℕ) {z : ℝ} (hz : z ≤ (2 : ℝ) ^ k) :
    shellCount n k ≤ (siftedInterval (bandStart n k) (2 ^ (k + 1)) z).card := by
  classical
  unfold shellCount siftedInterval
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmr, hk⟩ := Finset.mem_filter.mp hm
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmr).1
  have hd : n - m ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 hd
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - m)
  rw [hk] at h1 h2
  have h2' : n - m < 2 ^ (k + 1) := h2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact max_le (by omega) (by omega)
  · have := le_max_right 1 (n + 1 - 2 ^ (k + 1))
    unfold bandStart
    omega
  · intro p hp hpz
    have h1' : (2 : ℝ) ^ k ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
    exact rough_not_dvd hmr (hz.trans h1') p hp hpz

/-- Trivial bound: a shell has at most 2^k elements. -/
theorem shellCount_le_pow (n k : ℕ) : shellCount n k ≤ 2 ^ k := by
  classical
  unfold shellCount
  have hsub : (roughSet n).filter (fun m => Nat.log 2 (n - m) = k) ⊆
      Finset.Icc (n + 1 - 2 ^ (k + 1)) (n - 2 ^ k) := by
    intro m hm
    obtain ⟨hmr, hk⟩ := Finset.mem_filter.mp hm
    have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmr).1
    have hd : n - m ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 2 hd
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - m)
    rw [hk] at h1 h2
    have h2' : n - m < 2 ^ (k + 1) := h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-! ## L2: interval upper-bound sieve (reused from PrimeNumberTheoremAnd) -/

/-- L2. Selberg upper bound for an interval, a restatement of
BrunTitchmarsh.siftedSum_le from PrimeNumberTheoremAnd. -/
theorem siftedInterval_card_le (L Y : ℕ) (hL : 1 ≤ L) (hY : 1 ≤ Y) {z : ℝ} (hz : 1 < z) :
    ((siftedInterval L Y z).card : ℝ) ≤
      2 * Y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
  classical
  have hx : (0 : ℝ) < L := by exact_mod_cast hL
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  have h1 := BrunTitchmarsh.siftedSum_le (L : ℝ) Y z hx hy hz
  rw [BrunTitchmarsh.siftedSum_eq_card] at h1
  have hS : siftedInterval L Y z =
      (Finset.Icc (Nat.ceil (L : ℝ)) (Nat.floor ((L : ℝ) + Y))).filter
        (fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ d) := by
    unfold siftedInterval
    rw [Nat.ceil_natCast, ← Nat.cast_add, Nat.floor_natCast]
  rw [hS]
  convert h1 using 3

/-! ## L3: Selberg main term -/

/-- L3. The main-term normaliser of the interval sieve is at least log z / 2
(BrunTitchmarsh.boudingSum_ge from PrimeNumberTheoremAnd). -/
theorem mainTerm_ge (x y z : ℝ) (hz : 1 ≤ z) :
    Real.log z / 2 ≤ (BrunTitchmarsh.primeInterSieve x y z hz).selbergBoundingSum :=
  BrunTitchmarsh.boudingSum_ge x y z hz

/-! ## L4: band bound -/

theorem poly_exp_tendsto :
    Tendsto (fun t : ℝ => t * (1 + t) ^ 3 * exp (-t)) atTop (nhds 0) := by
  have h := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 3)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 3)).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4)
  simp only [mul_zero, add_zero] at h
  exact h.congr (fun t => by ring)

/-- L4. Each long shell has normalized survivor count O(1/k): with
C = 8 / log 2 + 1 and some k₀, uniformly in n. -/
theorem square_shell_le :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ n k : ℕ, ∀ A : Finset ℕ, AboveSqrt n A → k₀ ≤ k →
      (countBand A n k : ℝ) / (2 : ℝ) ^ k ≤ C / k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < Real.log 2 / 2 := by positivity
  have htk : Tendsto (fun k : ℕ => (k : ℝ) * (Real.log 2 / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  have hev := (poly_exp_tendsto.comp htk).eventually
    (gt_mem_nhds (show (0 : ℝ) < Real.log 2 / 10 by positivity))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev
  refine ⟨8 / Real.log 2 + 1, by positivity, max k₁ 1, le_max_right _ _, ?_⟩
  intro n k A hA hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  set t : ℝ := (k : ℝ) * (Real.log 2 / 2) with ht
  have htpos : 0 < t := by positivity
  have hg : t * (1 + t) ^ 3 * exp (-t) < Real.log 2 / 10 :=
    hk₁ k ((le_max_left _ _).trans hk)
  have het : exp t * exp t = (2 : ℝ) ^ k := by
    rw [← Real.exp_add, show t + t = (k : ℝ) * Real.log 2 by rw [ht]; ring,
      Real.exp_nat_mul, Real.exp_log two_pos]
  have hz1 : 1 < exp t := by have := Real.add_one_le_exp t; linarith
  have hsh := countBand_le_sifted n k A hA het.le
  have hsv := siftedInterval_card_le (bandStart n k) (2 ^ (k + 1)) (one_le_bandStart n k)
    (Nat.one_le_two_pow) hz1
  rw [Real.log_exp] at hsv
  have hcount : (countBand A n k : ℝ) ≤
      2 * ((2 ^ (k + 1) : ℕ) : ℝ) / t + 5 * exp t * (1 + t) ^ 3 :=
    (by exact_mod_cast hsh : (countBand A n k : ℝ) ≤ _).trans hsv
  -- polynomial-exponential comparison
  have hpoly : t * (1 + t) ^ 3 ≤ Real.log 2 / 10 * exp t := by
    have := mul_le_mul_of_nonneg_right hg.le (exp_pos t).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have herr : 5 * exp t * (1 + t) ^ 3 ≤ 1 / k * (2 : ℝ) ^ k := by
    rw [← het]
    have hkt : (k : ℝ) = 2 * t / Real.log 2 := by rw [ht]; field_simp
    rw [hkt]
    have hE := exp_pos t
    rw [show 1 / (2 * t / Real.log 2) * (exp t * exp t) =
      exp t * exp t * Real.log 2 / (2 * t) by rw [one_div_div]; ring]
    rw [le_div_iff₀ (by positivity)]
    have : 5 * exp t * (1 + t) ^ 3 * (2 * t) = 10 * exp t * (t * (1 + t) ^ 3) := by ring
    rw [this]
    have h10 : 10 * exp t * (t * (1 + t) ^ 3) ≤ 10 * exp t * (Real.log 2 / 10 * exp t) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    linarith [h10, show 10 * exp t * (Real.log 2 / 10 * exp t) = exp t * exp t * Real.log 2 by ring]
  have hmain : 2 * ((2 ^ (k + 1) : ℕ) : ℝ) / t = 8 / Real.log 2 / k * (2 : ℝ) ^ k := by
    rw [ht]; push_cast; field_simp; ring
  rw [div_le_iff₀ (by positivity)]
  calc (countBand A n k : ℝ) ≤ _ := hcount
    _ ≤ 8 / Real.log 2 / k * (2 : ℝ) ^ k + 1 / k * (2 : ℝ) ^ k := by rw [hmain]; linarith
    _ = (8 / Real.log 2 + 1) / k * (2 : ℝ) ^ k := by ring

/-! ## L5: band summation -/

theorem shell_weight_le :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ n k : ℕ, k₀ ≤ k →
      (shellCount n k : ℝ) / (2 : ℝ) ^ k ≤ C / k := by
  obtain ⟨C, hc, K, hk, h⟩ := square_shell_le
  exact ⟨C, hc, K, hk, fun n k => h n k _ (rough_square n)⟩

/-- Harmonic window bound. -/
theorem sum_inv_Icc_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / k ≤ 1 + Real.log ((b : ℝ) / a) := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, div_self hapos.ne', Real.log_one, add_zero]
    rw [div_le_one hapos]
    exact_mod_cast ha
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hb : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (by omega) hab : 0 < b)
    have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
    have hstep : 1 / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log b := by
      have := Real.log_le_sub_one_of_pos (show 0 < (b : ℝ) / (b + 1) by positivity)
      rw [Real.log_div hb.ne' hb1.ne'] at this
      have e : (b : ℝ) / (b + 1) - 1 = -(1 / ((b : ℝ) + 1)) := by field_simp; ring
      linarith
    have hsplit : Real.log (((b + 1 : ℕ) : ℝ) / a) =
        Real.log ((b : ℝ) / a) + (Real.log ((b : ℝ) + 1) - Real.log b) := by
      push_cast
      rw [Real.log_div hb1.ne' hapos.ne', Real.log_div hb.ne' hapos.ne']
      ring
    rw [hsplit]
    push_cast
    linarith

/-- Shells k ≤ log₂ n whose top 2^(k+1) exceeds 2^(ε log₂ n). -/
noncomputable def longShells (ε : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.log 2 n + 1)).filter fun k => ε * (Nat.log 2 n : ℝ) < k + 1

/-- L5. Over the long shells beyond a0, the sum of 1/k is at most
1 + log 2 + log(1/ε), uniformly in n. -/
theorem band_sum_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∑ k ∈ (longShells ε n).filter (fun k => a0 ≤ k), (1 : ℝ) / k ≤
      1 + Real.log 2 + Real.log (1 / ε) := by
  classical
  set K := Nat.log 2 n with hK
  set a := max a0 (Nat.floor (ε * K)) with ha
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : (longShells ε n).filter (fun k => a0 ≤ k) ⊆ Finset.Icc a K := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    unfold longShells at hk1
    obtain ⟨hr, hlt⟩ := Finset.mem_filter.mp hk1
    have hkK := Finset.mem_range.mp hr
    have hfl : Nat.floor (ε * K) < k + 1 := by
      rw [Nat.floor_lt (by positivity)]; exact_mod_cast hlt
    exact Finset.mem_Icc.mpr ⟨max_le hk2 (by omega), by rw [← hK] at hkK; omega⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  by_cases haK : a ≤ K
  · have ha1 : 1 ≤ a := ha0.trans (le_max_left _ _)
    refine (sum_inv_Icc_le a K ha1 haK).trans ?_
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le ha1 haK)
    have hfloor : ε * K < Nat.floor (ε * K) + 1 := Nat.lt_floor_add_one _
    have haf : (Nat.floor (ε * K) : ℝ) ≤ a := by exact_mod_cast le_max_right _ _
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hKa : (K : ℝ) / a ≤ 2 / ε := by
      rw [div_le_div_iff₀ hapos hε]; nlinarith
    have : Real.log ((K : ℝ) / a) ≤ Real.log (2 / ε) :=
      Real.log_le_log (by positivity) hKa
    rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring, Real.log_mul two_ne_zero (by positivity)] at this
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    linarith

/-! ## L6: assembly -/

/-- The rough sum restricted to offsets below n^ε. -/
noncomputable def shortWeight (ε : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ (roughSet n).filter (fun m => ((n - m : ℕ) : ℝ) < (n : ℝ) ^ ε),
    1 / ((n - m : ℕ) : ℝ)

/-- The rough sum over offsets at least n^ε. -/
noncomputable def longWeight (ε : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ (roughSet n).filter (fun m => ¬ ((n - m : ℕ) : ℝ) < (n : ℝ) ^ ε),
    1 / ((n - m : ℕ) : ℝ)

theorem forcedWeight_split (ε : ℝ) (n : ℕ) :
    ProblemSpec.forcedWeight n = shortWeight ε n + longWeight ε n := by
  classical
  unfold ProblemSpec.forcedWeight weight shortWeight longWeight
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem longWeight_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ longWeight ε n := by
  classical
  unfold longWeight
  exact Finset.sum_nonneg (fun _ _ => by positivity)

noncomputable def farWeight (ε : ℝ) (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A.filter fun m => ¬ ((n - m : ℕ) : ℝ) < (n : ℝ) ^ ε)

/-- The long part is dominated by normalized counts of long shells. -/
theorem farWeight_le_shells {ε : ℝ} (hε : 0 < ε) (n : ℕ) (A : Finset ℕ) (hA : AboveSqrt n A) :
    farWeight ε n A ≤ ∑ k ∈ longShells ε n, (countBand A n k : ℝ) / (2 : ℝ) ^ k := by
  classical
  unfold farWeight weight
  set S := A.filter (fun m => ¬ ((n - m : ℕ) : ℝ) < (n : ℝ) ^ ε) with hS
  have hmaps : ∀ m ∈ S, Nat.log 2 (n - m) ∈ longShells ε n := by
    intro m hm
    obtain ⟨hmr, hge⟩ := Finset.mem_filter.mp hm
    have hi := Finset.mem_Ico.mp (hA.1 hmr)
    have hd : n - m ≠ 0 := by omega
    unfold longShells
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le _ _))), ?_⟩
    have hn0 : n ≠ 0 := by omega
    have h2K : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n - m)
    have hlt' : ((n - m : ℕ) : ℝ) < (2 : ℝ) ^ ((Nat.log 2 (n - m) : ℝ) + 1) := by
      have hlt2 : n - m < 2 ^ (Nat.log 2 (n - m) + 1) := hlt
      have : ((n - m : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n - m) + 1) := by exact_mod_cast hlt2
      rw [← Real.rpow_natCast] at this
      push_cast at this
      exact this
    have hpow : (2 : ℝ) ^ (ε * (Nat.log 2 n : ℝ)) ≤ (n : ℝ) ^ ε := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      push_cast at h2K
      exact Real.rpow_le_rpow (by positivity) h2K hε.le
    have hfin : (2 : ℝ) ^ (ε * (Nat.log 2 n : ℝ)) < (2 : ℝ) ^ ((Nat.log 2 (n - m) : ℝ) + 1) :=
      lt_of_le_of_lt (hpow.trans (not_lt.mp hge)) hlt'
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mp hfin
  calc ∑ m ∈ S, 1 / ((n - m : ℕ) : ℝ)
      ≤ ∑ m ∈ S, (fun k : ℕ => 1 / (2 : ℝ) ^ k) (Nat.log 2 (n - m)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hi := Finset.mem_Ico.mp (hA.1 (Finset.mem_filter.mp hm).1)
        have hd : n - m ≠ 0 := by omega
        have h1 : ((2 ^ Nat.log 2 (n - m) : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hd
        push_cast at h1
        exact one_div_le_one_div_of_le (by positivity) h1
    _ = ∑ k ∈ longShells ε n, ∑ m ∈ S with Nat.log 2 (n - m) = k, 1 / (2 : ℝ) ^ k :=
        (Finset.sum_fiberwise_of_maps_to' hmaps (fun k : ℕ => 1 / (2 : ℝ) ^ k)).symm
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold countBand
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

theorem longWeight_le_shells {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    longWeight ε n ≤ ∑ k ∈ longShells ε n, (shellCount n k : ℝ) / (2 : ℝ) ^ k := by
  exact farWeight_le_shells hε n _ (rough_square n)

/-- L6a. The long part of the rough sum is bounded uniformly in n:
longWeight ε n ≤ C (1 + log(1/ε)) for an absolute constant C. -/
theorem farWeight_le :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, ∀ A : Finset ℕ, AboveSqrt n A → farWeight ε n A ≤ C * (1 + Real.log (1 / ε)) := by
  classical
  obtain ⟨C₄, hC₄, k₀, hk₀, hshell⟩ := square_shell_le
  refine ⟨k₀ + 2 * C₄, ?_⟩
  intro ε hε hε1 n A hA
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine (farWeight_le_shells hε n A hA).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (longShells ε n) (fun k => k < k₀)]
  have hsmall : ∑ k ∈ (longShells ε n).filter (fun k => k < k₀),
      (countBand A n k : ℝ) / (2 : ℝ) ^ k ≤ k₀ := by
    calc _ ≤ ∑ k ∈ (longShells ε n).filter (fun k => k < k₀), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [div_le_one (by positivity)]
          exact_mod_cast countBand_le_pow n k A hA
      _ = (((longShells ε n).filter (fun k => k < k₀)).card : ℝ) := by simp
      _ ≤ k₀ := by
          have : (longShells ε n).filter (fun k => k < k₀) ⊆ Finset.range k₀ := by
            intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range k₀).le
  have hlarge : ∑ k ∈ (longShells ε n).filter (fun k => ¬ k < k₀),
      (countBand A n k : ℝ) / (2 : ℝ) ^ k ≤ C₄ * (1 + Real.log 2 + Real.log (1 / ε)) := by
    calc _ ≤ ∑ k ∈ (longShells ε n).filter (fun k => ¬ k < k₀), C₄ * ((1 : ℝ) / k) := by
          apply Finset.sum_le_sum
          intro k hk
          have := hshell n k A hA (not_lt.mp (Finset.mem_filter.mp hk).2)
          rwa [mul_one_div]
      _ = C₄ * ∑ k ∈ (longShells ε n).filter (fun k => k₀ ≤ k), (1 : ℝ) / k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr (by ext k; simp [Finset.mem_filter]) (fun _ _ => rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_left (band_sum_le hε hε1 n k₀ hk₀) hC₄.le
  have hk0 : (0 : ℝ) ≤ k₀ := by positivity
  nlinarith [hsmall, hlarge, mul_nonneg hk0 hlogε, mul_nonneg hC₄.le hlogε]

theorem longWeight_le :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, longWeight ε n ≤ C * (1 + Real.log (1 / ε)) := by
  obtain ⟨C,h⟩ := farWeight_le
  exact ⟨C, fun ε he he1 n => h ε he he1 n _ (rough_square n)⟩

/-- L6b. For every fixed 0 < ε ≤ 1, pointwise divergence of the rough sum
(either greedy convention) is equivalent to divergence of its part over
offsets below n^ε. -/
theorem roughDiverges_iff_short (b : Bool) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ProblemSpec.RoughDiverges b ↔ Tendsto (shortWeight ε) atTop atTop := by
  rw [roughDiverges_iff, tendsto_normalizedCount_iff]
  obtain ⟨C, hC⟩ := longWeight_le
  set B := C * (1 + Real.log (1 / ε))
  constructor
  · intro h
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-B) h)
    have := forcedWeight_split ε n
    have := hC ε hε hε1 n
    linarith
  · intro h
    refine tendsto_atTop_mono (fun n => ?_) h
    have := forcedWeight_split ε n
    have := longWeight_nonneg ε n
    linarith

/-! ## The two cuts for the full sum -/

def kept (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun m => (m = 1 ∨ n - m < m.minFac ^ 2)

noncomputable def window (ε : ℝ) (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n ((kept n A).filter fun m => ((n - m : ℕ) : ℝ) ≤ (n : ℝ) ^ ε)

theorem kept_sieved {n : ℕ} {A : Finset ℕ} (ha : Admissible n A) :
    AboveSqrt n (kept n A) := by
  refine ⟨(Finset.filter_subset _ _).trans ha.1, ?_⟩
  intro m hm p hp hd
  rcases (Finset.mem_filter.mp hm).2 with h | h
  · exact (hp.not_dvd_one (h ▸ hd)).elim
  exact h.trans_le
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 2)

/-- Spend each prime once and telescope. The unit is retained. -/
theorem charge {n : ℕ} {A : Finset ℕ} (ha : Admissible n A) :
    weight n A ≤ weight n (kept n A) + 1 := by
  let B := A.filter fun m => ¬ (m = 1 ∨ n - m < m.minFac ^ 2)
  have split : weight n (kept n A) + weight n B = weight n A :=
    Finset.sum_filter_add_sum_filter_not A (fun m => (m = 1 ∨ n - m < m.minFac ^ 2))
      (fun m => 1 / ((n - m : ℕ) : ℝ))
  rw [← split]
  refine add_le_add le_rfl ?_
  have bad (m : ℕ) (hm : m ∈ B) : m ≠ 1 ∧ m.minFac ^ 2 ≤ n - m := by
    simpa only [not_or, not_lt] using (Finset.mem_filter.mp hm).2
  have inj : Set.InjOn Nat.minFac (B : Set ℕ) := by
    intro m hm t ht he
    by_contra hne
    have hc := ha.2 (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp ht).1 hne
    have hd : m.minFac ∣ Nat.gcd m t :=
      Nat.dvd_gcd (Nat.minFac_dvd m) (he.symm ▸ Nat.minFac_dvd t)
    rw [hc.gcd_eq_one] at hd
    exact (Nat.minFac_prime (bad m hm).1).not_dvd_one hd
  have sub : B.image Nat.minFac ⊆ Finset.Ico 2 (n + 2) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
    have hi := Finset.mem_Ico.mp (ha.1 (Finset.mem_filter.mp hm).1)
    exact Finset.mem_Ico.mpr ⟨(Nat.minFac_prime (bad m hm).1).two_le,
      (Nat.minFac_le hi.1).trans_lt (by omega)⟩
  let f := fun j : ℕ => -(1 / ((j : ℝ) - 1))
  calc
    weight n B ≤ ∑ m ∈ B, 1 / (m.minFac : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      have hp := Nat.minFac_pos m
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (bad m hm).2
    _ = ∑ j ∈ B.image Nat.minFac, 1 / (j : ℝ) ^ 2 := by rw [Finset.sum_image inj]
    _ ≤ ∑ j ∈ Finset.Ico 2 (n + 2), 1 / (j : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.Ico 2 (n + 2), (f (j+1) - f j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have h0 : (0 : ℝ) < j := by linarith
      have h1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      nlinarith
    _ ≤ 1 := by
      rw [Finset.sum_Ico_sub f (by omega : 2 ≤ n + 2)]
      have hn : 0 ≤ 1 / (((n + 2 : ℕ) : ℝ) - 1) := by
        push_cast
        exact div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
      have hf : f 2 = -1 := by norm_num [f]
      rw [hf]
      unfold f
      linarith

/-- A single uniform error for every admissible family at every endpoint. -/
theorem two_cuts {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ D : ℝ, ∀ n A, Admissible n A →
      window ε n A ≤ weight n A ∧ weight n A ≤ window ε n A + D := by
  obtain ⟨C,hC⟩ := farWeight_le
  refine ⟨C * (1 + Real.log (1 / ε)) + 1, ?_⟩
  intro n A ha
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun _ _ _ => by positivity)
  · let T := (kept n A).filter fun m => ¬ ((n - m : ℕ) : ℝ) ≤ (n : ℝ) ^ ε
    have split : window ε n A + weight n T = weight n (kept n A) :=
      Finset.sum_filter_add_sum_filter_not (kept n A)
        (fun m => ((n - m : ℕ) : ℝ) ≤ (n : ℝ) ^ ε) (fun m => 1 / ((n - m : ℕ) : ℝ))
    rw [← add_assoc]
    apply (charge ha).trans
    rw [← split]
    refine add_le_add (add_le_add le_rfl (le_trans ?_ (hC ε he he1 n _ (kept_sieved ha)))) le_rfl
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨hm,h⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm, fun lt => h lt.le⟩

theorem full_iff_window (b : Bool) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ProblemSpec.FullDiverges b ↔ ProblemSpec.Diverges b (window ε) := by
  obtain ⟨D,h⟩ := two_cuts he he1
  constructor
  · intro H M
    obtain ⟨K,hK⟩ := H (M + D)
    refine ⟨K, fun n hn A hg => ?_⟩
    linarith [hK n hn A hg, (h n A hg.1).2]
  · intro H M
    obtain ⟨K,hK⟩ := H M
    exact ⟨K, fun n hn A hg => (hK n hn A hg).trans_le (h n A hg.1).1⟩

theorem anchored_book :
    ProblemSpec.FullDiverges true ↔ ProblemSpec.Diverges true (window (1/2)) :=
  full_iff_window true (by norm_num) (by norm_num)

example : 2 ∈ kept 5 {2} ∧ 2 ∉ kept 6 {2} ∧ 2 ∉ kept 7 {2} := by
  simp [kept, Nat.minFac_two]

end Erdos460.RoughLongBand


#print axioms Erdos460.RoughLongBand.rough_not_dvd
#print axioms Erdos460.RoughLongBand.shellCount_le_sifted
#print axioms Erdos460.RoughLongBand.shellCount_le_pow
#print axioms Erdos460.RoughLongBand.siftedInterval_card_le
#print axioms Erdos460.RoughLongBand.mainTerm_ge
#print axioms Erdos460.RoughLongBand.shell_weight_le
#print axioms Erdos460.RoughLongBand.sum_inv_Icc_le
#print axioms Erdos460.RoughLongBand.band_sum_le
#print axioms Erdos460.RoughLongBand.longWeight_le_shells
#print axioms Erdos460.RoughLongBand.longWeight_le
#print axioms Erdos460.RoughLongBand.roughDiverges_iff_short
#print axioms Erdos460.RoughLongBand.rough_square
#print axioms Erdos460.RoughLongBand.countBand_le_sifted
#print axioms Erdos460.RoughLongBand.countBand_le_pow
#print axioms Erdos460.RoughLongBand.square_shell_le
#print axioms Erdos460.RoughLongBand.farWeight_le_shells
#print axioms Erdos460.RoughLongBand.farWeight_le
#print axioms Erdos460.RoughLongBand.kept_sieved
#print axioms Erdos460.RoughLongBand.charge
#print axioms Erdos460.RoughLongBand.two_cuts
#print axioms Erdos460.RoughLongBand.full_iff_window
#print axioms Erdos460.RoughLongBand.anchored_book
