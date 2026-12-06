module
public import Finite
public import MeanLemmas

@[expose] public section

/-! # Erdős 460 review: the elementary uniform proper mean bound (42N)

ProofBot formalization attempt of `research/ElementaryProper.md` §1:
for every family of admissible (pairwise coprime) translate sets,
∑_{n ≤ N} properWeight n (A n) ≤ 42 N. Mathlib-only. -/

open scoped BigOperators
open Finset

namespace Erdos460.Mean42

open Erdos460 Erdos460.MeanLemmas

/-- The double-exponential level: `lev p = k` iff `2^(2^k) ≤ p < 2^(2^(k+1))` (p ≥ 2). -/
def lev (p : ℕ) : ℕ := Nat.log 2 (Nat.log 2 p)

theorem pow_lev_le {p : ℕ} (hp : 2 ≤ p) : 2 ^ (2 ^ lev p) ≤ p := by
  have h1 : Nat.log 2 p ≠ 0 := (Nat.log_pos (by norm_num) hp).ne'
  calc 2 ^ (2 ^ lev p) ≤ 2 ^ Nat.log 2 p :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_log_le_self 2 h1)
    _ ≤ p := Nat.pow_log_le_self 2 (by omega)

theorem le_lev {p L : ℕ} (h : 2 ^ (2 ^ L) ≤ p) : L ≤ lev p :=
  Nat.le_log_of_pow_le (by norm_num) (Nat.le_log_of_pow_le (by norm_num) h)

theorem lev_le {p L : ℕ} (hp : 2 ≤ p) (h : p < 2 ^ (2 ^ (L + 1))) : lev p ≤ L := by
  have h1 : Nat.log 2 p < 2 ^ (L + 1) := Nat.log_lt_of_lt_pow (by omega) h
  have h2 : Nat.log 2 p ≠ 0 := (Nat.log_pos (by norm_num) hp).ne'
  have := Nat.log_lt_of_lt_pow h2 h1
  unfold lev; omega

theorem lev_mono {a b : ℕ} (h : a ≤ b) : lev a ≤ lev b :=
  Nat.log_mono_right (Nat.log_mono_right h)

/-- Harmonic sum over [2^a, 2^b) is at most b - a. -/
theorem harmonic_pow_range (a b : ℕ) (hab : a ≤ b) :
    ∑ d ∈ Ico (2 ^ a : ℕ) (2 ^ b), (1 : ℝ) / ((d : ℕ) : ℝ) ≤ (b - a : ℕ) := by
  have := near_range_le (2 ^ a) (b - a)
  rwa [← pow_add, Nat.sub_add_cancel hab] at this

/-- Far weights: ∑_{2 ≤ p < 2^(2^L)} 1/(4^lev p · p) ≤ 2 - 2/2^L. -/
theorem far_levels (L : ℕ) :
    ∑ p ∈ Ico 2 (2 ^ (2 ^ L)), (1 : ℝ) / (4 ^ lev p * p) ≤ 2 - 2 * (1 / 2 : ℝ) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h2 : 2 ≤ 2 ^ (2 ^ L) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have hle : 2 ^ (2 ^ L) ≤ 2 ^ (2 ^ (L+1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← sum_Ico_consecutive _ h2 hle]
    have hblock : ∑ p ∈ Ico (2 ^ (2 ^ L)) (2 ^ (2 ^ (L+1))), (1 : ℝ) / (4 ^ lev p * p)
        ≤ (1 / 2 : ℝ) ^ L := by
      calc ∑ p ∈ Ico (2 ^ (2 ^ L)) (2 ^ (2 ^ (L+1))), (1 : ℝ) / (4 ^ lev p * p)
          = ∑ p ∈ Ico (2 ^ (2 ^ L)) (2 ^ (2 ^ (L+1))), (1 / 4 : ℝ) ^ L * (1 / ((p : ℕ) : ℝ)) := by
            apply sum_congr rfl
            intro p hp
            have hp' := mem_Ico.mp hp
            have hl : lev p = L := le_antisymm (lev_le (by omega) hp'.2) (le_lev hp'.1)
            rw [hl, div_pow, one_pow, one_div_mul_one_div]
        _ = (1 / 4 : ℝ) ^ L * ∑ p ∈ Ico (2 ^ (2 ^ L) : ℕ) (2 ^ (2 ^ (L+1))), (1 : ℝ) / ((p : ℕ) : ℝ) := by
            rw [mul_sum]
        _ ≤ (1 / 4 : ℝ) ^ L * (2 ^ L : ℕ) := by
            gcongr
            have := harmonic_pow_range (2 ^ L) (2 ^ (L+1))
              (Nat.pow_le_pow_right (by norm_num) (by omega))
            have he : 2 ^ (L+1) - 2 ^ L = 2 ^ L := by rw [pow_succ]; omega
            rwa [he] at this
        _ = (1 / 2 : ℝ) ^ L := by
            push_cast
            rw [← mul_pow]; norm_num
    have : (2 : ℝ) - 2 * (1 / 2) ^ L + (1 / 2) ^ L = 2 - 2 * (1 / 2) ^ (L + 1) := by ring
    linarith

theorem far_total (n : ℕ) :
    ∑ p ∈ Ico 2 n, (1 : ℝ) / (4 ^ lev p * p) ≤ 2 := by
  have hn : n ≤ 2 ^ (2 ^ n) := by
    calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  calc ∑ p ∈ Ico 2 n, (1 : ℝ) / (4 ^ lev p * p)
      ≤ ∑ p ∈ Ico 2 (2 ^ (2 ^ n)), (1 : ℝ) / (4 ^ lev p * p) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp only [mem_Ico] at hx ⊢; omega
        · intros; positivity
    _ ≤ 2 - 2 * (1 / 2 : ℝ) ^ n := far_levels n
    _ ≤ 2 := by have : (0:ℝ) ≤ (1/2)^n := by positivity
                linarith

/-- Proper members: m ≥ 2 and minFac m ≤ n - m. -/
theorem proper_facts {n m : ℕ} {A : Finset ℕ} (hA : Admissible n A)
    (hm : m ∈ A \ roughSet n) : 2 ≤ m ∧ m < n ∧ m.minFac ≤ n - m := by
  rw [mem_sdiff] at hm
  have hmI := mem_Ico.mp (hA.1 hm.1)
  have hnr : ¬ Rough m (n - m) := by
    intro h; apply hm.2; unfold roughSet; simp only [mem_filter]; exact ⟨hA.1 hm.1, h⟩
  unfold Rough at hnr
  push Not at hnr
  obtain ⟨hm1, p, hp, hpm, hpd⟩ := hnr
  refine ⟨by omega, hmI.2, ?_⟩
  exact (Nat.minFac_le_of_dvd hp.two_le hpm).trans hpd

/-- Per-n far bound. -/
theorem far_per_n {n : ℕ} {A : Finset ℕ} (hA : Admissible n A) :
    ∑ m ∈ (A \ roughSet n).filter
        (fun m => 4 ^ lev m.minFac * m.minFac ≤ n - m), (1 : ℝ) / ((n - m : ℕ) : ℝ) ≤ 2 := by
  classical
  set F := (A \ roughSet n).filter (fun m => 4 ^ lev m.minFac * m.minFac ≤ n - m)
  have hF : ∀ m ∈ F, 2 ≤ m ∧ m < n ∧ m.minFac ≤ n - m ∧ 4 ^ lev m.minFac * m.minFac ≤ n - m := by
    intro m hm
    have h := mem_filter.mp hm
    have := proper_facts hA h.1
    exact ⟨this.1, this.2.1, this.2.2, h.2⟩
  calc ∑ m ∈ F, (1 : ℝ) / ((n - m : ℕ) : ℝ)
      ≤ ∑ m ∈ F, (1 : ℝ) / (4 ^ lev m.minFac * m.minFac) := by
        apply sum_le_sum
        intro m hm
        obtain ⟨h2, -, -, hfar⟩ := hF m hm
        have hpos : (0 : ℝ) < 4 ^ lev m.minFac * m.minFac := by
          have := Nat.minFac_pos m; positivity
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast hfar
    _ = ∑ p ∈ F.image Nat.minFac, (1 : ℝ) / (4 ^ lev p * p) := by
        rw [sum_image]
        intro a ha b hb hab
        have ha' := hF a ha
        exact minFac_injOn hA.2 (mem_sdiff.mp (mem_filter.mp ha).1).1
          (mem_sdiff.mp (mem_filter.mp hb).1).1 (by omega) hab
    _ ≤ ∑ p ∈ Ico 2 n, (1 : ℝ) / (4 ^ lev p * p) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
          obtain ⟨h2, hlt, -, -⟩ := hF m hm
          have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
          have := Nat.minFac_le (by omega : 0 < m)
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intros; positivity
    _ ≤ 2 := far_total n

/-- Near predicate for a pair (n,m). -/
def NearP (n m : ℕ) : Prop :=
  m < n ∧ m.minFac ≤ n - m ∧ n - m < 4 ^ lev m.minFac * m.minFac

instance (n m : ℕ) : Decidable (NearP n m) := by unfold NearP; infer_instance

/-- For fixed m, the near offsets over all n contribute at most 2·lev(minFac m). -/
theorem near_fixed_m (N m : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => NearP n m), (1 : ℝ) / ((n - m : ℕ) : ℝ)
      ≤ 2 * lev m.minFac := by
  classical
  set p := m.minFac
  set S := (Icc 1 N).filter (fun n => NearP n m)
  have hinj : Set.InjOn (fun n => n - m) S := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2.1
    have hb' := (mem_filter.mp hb).2.1
    simp only at hab; omega
  calc ∑ n ∈ S, (1 : ℝ) / ((n - m : ℕ) : ℝ)
      = ∑ d ∈ S.image (fun n => n - m), (1 : ℝ) / (d : ℝ) := by rw [sum_image hinj]
    _ ≤ ∑ d ∈ Ico p (2 ^ (2 * lev p) * p), (1 : ℝ) / (d : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
          obtain ⟨-, h1, h2⟩ := (mem_filter.mp hn).2
          rw [pow_mul] at *
          exact mem_Ico.mpr ⟨h1, by simpa using h2⟩
        · intros; positivity
    _ ≤ ((2 * lev p : ℕ) : ℝ) := near_range_le p (2 * lev p)
    _ = 2 * lev p := by push_cast; ring

/-- The rough tail count D_j(N)·ℓ ≤ 4N. -/
theorem tail_count (N K j : ℕ) (hK : 2 ≤ K) (hN : 2 ^ (2 ^ K) ≤ N) (hj : 1 ≤ j) :
    (#{m ∈ Ico 2 N | j ≤ lev m.minFac} : ℝ) * (min (2 ^ j - 1) (K / 2) : ℕ) ≤ 4 * N := by
  classical
  set l := min (2 ^ j - 1) (K / 2)
  have hsub : {m ∈ Ico 2 N | j ≤ lev m.minFac} ⊆
      {m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ 2 ^ l → ¬ p ∣ m} := by
    intro m hm
    rw [mem_filter] at hm ⊢
    have hmI := mem_Ico.mp hm.1
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro p hp hpl hpm
    have h1 : 2 ^ (2 ^ j) ≤ m.minFac :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm.2)).trans
        (pow_lev_le (Nat.minFac_prime (by omega)).two_le)
    have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
    have h3 : 2 ^ l < 2 ^ (2 ^ j) := by
      apply Nat.pow_lt_pow_right (by norm_num)
      have : l ≤ 2 ^ j - 1 := min_le_left _ _
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    omega
  have hQ : primorial (2 ^ l) ≤ N :=
    (primorial_two_pow_le l K (by omega) (min_le_right _ _)).trans hN
  have hc := rough_count_le N (2 ^ l) hQ
  have hH := half_le_harmonic_two_pow l
  have hcard : (#{m ∈ Ico 2 N | j ≤ lev m.minFac} : ℝ) ≤
      #{m ∈ Icc 1 N | ∀ p, p.Prime → p ≤ 2 ^ l → ¬ p ∣ m} := by
    exact_mod_cast card_le_card hsub
  have hc0 : (0 : ℝ) ≤ #{m ∈ Ico 2 N | j ≤ lev m.minFac} := by positivity
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := by positivity
  nlinarith

/-- ∑_{2 ≤ m < N} lev(minFac m) ≤ 20 N. -/
theorem level_sum_le (N : ℕ) :
    ∑ m ∈ Ico 2 N, (lev m.minFac : ℝ) ≤ 20 * N := by
  classical
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have : Ico 2 N = ∅ := by ext x; simp; omega
    rw [this]; simp
  set K := lev N
  have hbound : ∀ m ∈ Ico 2 N, lev m.minFac ≤ K := by
    intro m hm
    have := mem_Ico.mp hm
    exact lev_mono ((Nat.minFac_le (by omega)).trans (by omega))
  rcases Nat.lt_or_ge K 2 with hK | hK
  · calc ∑ m ∈ Ico 2 N, (lev m.minFac : ℝ) ≤ ∑ _m ∈ Ico 2 N, (1 : ℝ) := by
          apply sum_le_sum; intro m hm
          have := hbound m hm; exact_mod_cast (by omega : lev m.minFac ≤ 1)
      _ ≤ 20 * N := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          have : ((N - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
          have : (0:ℝ) ≤ N := by positivity
          linarith
  have hNK : 2 ^ (2 ^ K) ≤ N := pow_lev_le hN
  -- tail-sum identity
  have hid : ∀ m ∈ Ico 2 N, (lev m.minFac : ℝ) =
      ∑ j ∈ Icc 1 K, (if j ≤ lev m.minFac then (1 : ℝ) else 0) := by
    intro m hm
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Icc 1 K).filter (fun j => j ≤ lev m.minFac) = Icc 1 (lev m.minFac) := by
      ext j; simp only [mem_filter, mem_Icc]; have := hbound m hm; omega
    rw [this, Nat.card_Icc]; simp
  rw [sum_congr rfl hid, sum_comm]
  have hB : 1 ≤ K / 2 := by omega
  calc ∑ j ∈ Icc 1 K, ∑ m ∈ Ico 2 N, (if j ≤ lev m.minFac then (1 : ℝ) else 0)
      = ∑ j ∈ Icc 1 K, (#{m ∈ Ico 2 N | j ≤ lev m.minFac} : ℝ) := by
        apply sum_congr rfl; intro j _; rw [← sum_filter]; simp
    _ ≤ ∑ j ∈ Icc 1 K, 4 * N * ((1 : ℝ) / (min (2 ^ j - 1) (K / 2) : ℕ)) := by
        apply sum_le_sum
        intro j hj
        have hj1 := (mem_Icc.mp hj).1
        have hlpos : (0 : ℝ) < (min (2 ^ j - 1) (K / 2) : ℕ) := by
          have : 1 ≤ 2 ^ j - 1 := by
            have : 2 ≤ 2 ^ j := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
            omega
          exact_mod_cast (show 0 < min (2 ^ j - 1) (K / 2) by omega)
        have := tail_count N K j hK hNK hj1
        rw [mul_one_div, le_div_iff₀ hlpos]; exact this
    _ = 4 * N * ∑ j ∈ Icc 1 K, ((1 : ℝ) / (min (2 ^ j - 1) (K / 2) : ℕ)) := by rw [mul_sum]
    _ ≤ 4 * N * 5 := by gcongr; exact level_constant_le K hK
    _ = 20 * N := by ring

/-- **Uniform proper mean bound.** For every family of admissible
(pairwise coprime) translate sets, ∑_{n=1}^{N} properWeight n (A n) ≤ 42 N.
No greedy hypothesis is used. -/
theorem proper_mean_le_42 (N : ℕ) (A : ℕ → Finset ℕ) (hA : ∀ n, Admissible n (A n)) :
    ∑ n ∈ Icc 1 N, properWeight n (A n) ≤ 42 * N := by
  classical
  have hsplit : ∀ n ∈ Icc 1 N, properWeight n (A n) =
      ∑ m ∈ (A n \ roughSet n).filter
          (fun m => 4 ^ lev m.minFac * m.minFac ≤ n - m), (1 : ℝ) / ((n - m : ℕ) : ℝ) +
      ∑ m ∈ (A n \ roughSet n).filter
          (fun m => ¬ 4 ^ lev m.minFac * m.minFac ≤ n - m), (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
    intro n _
    unfold properWeight weight
    rw [sum_filter_add_sum_filter_not]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  -- far part
  have hfar : ∑ n ∈ Icc 1 N, ∑ m ∈ (A n \ roughSet n).filter
      (fun m => 4 ^ lev m.minFac * m.minFac ≤ n - m), (1 : ℝ) / ((n - m : ℕ) : ℝ) ≤ 2 * N := by
    calc _ ≤ ∑ _n ∈ Icc 1 N, (2 : ℝ) := sum_le_sum (fun n _ => far_per_n (hA n))
      _ = 2 * N := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  -- near part
  have hnear : ∑ n ∈ Icc 1 N, ∑ m ∈ (A n \ roughSet n).filter
      (fun m => ¬ 4 ^ lev m.minFac * m.minFac ≤ n - m), (1 : ℝ) / ((n - m : ℕ) : ℝ)
      ≤ 40 * N := by
    calc _ ≤ ∑ n ∈ Icc 1 N, ∑ m ∈ (Ico 2 N).filter (fun m => NearP n m),
            (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
          apply sum_le_sum
          intro n hn
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            have h := mem_filter.mp hm
            obtain ⟨h2, hlt, hmin⟩ := proper_facts (hA n) h.1
            have hnN := (mem_Icc.mp hn).2
            exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h2, by omega⟩, hlt, hmin, by omega⟩
          · intros; positivity
      _ = ∑ m ∈ Ico 2 N, ∑ n ∈ (Icc 1 N).filter (fun n => NearP n m),
            (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
          simp_rw [sum_filter]; rw [sum_comm]
      _ ≤ ∑ m ∈ Ico 2 N, 2 * (lev m.minFac : ℝ) := sum_le_sum (fun m _ => near_fixed_m N m)
      _ = 2 * ∑ m ∈ Ico 2 N, (lev m.minFac : ℝ) := by rw [mul_sum]
      _ ≤ 2 * (20 * N) := by gcongr; exact level_sum_le N
      _ = 40 * N := by ring
  linarith

theorem properWeight_nonneg (n : ℕ) (A : Finset ℕ) : 0 ≤ properWeight n A := by
  unfold properWeight weight; apply sum_nonneg; intros; positivity

/-- Window corollary: for every m ≥ 1 and every admissible family there is
n ∈ (m, 2m] with properWeight n (A n) ≤ 84. -/
theorem exists_small_in_window (m : ℕ) (hm : 1 ≤ m) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) :
    ∃ n ∈ Ioc m (2 * m), properWeight n (A n) ≤ 84 := by
  classical
  by_contra h
  push Not at h
  have hsub : Ioc m (2 * m) ⊆ Icc 1 (2 * m) := by
    intro x hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega
  have h1 : ∑ n ∈ Ioc m (2 * m), properWeight n (A n) ≤ ∑ n ∈ Icc 1 (2 * m), properWeight n (A n) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => properWeight_nonneg n (A n))
  have h2 : ∑ n ∈ Ioc m (2 * m), (84 : ℝ) < ∑ n ∈ Ioc m (2 * m), properWeight n (A n) :=
    sum_lt_sum_of_nonempty ⟨2 * m, by simp; omega⟩ h
  have h3 := proper_mean_le_42 (2 * m) A hA
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul] at h2
  have : (2 * m - m : ℕ) = m := by omega
  rw [this] at h2
  push_cast at h3
  linarith

/-- The bound applies in particular to every greedy realization, in both conventions. -/
theorem greedy_proper_mean_le_42 (b : Bool) (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Greedy b n (A n)) :
    ∑ n ∈ Icc 1 N, properWeight n (A n) ≤ 42 * N :=
  proper_mean_le_42 N A (fun n => (hA n).1)

end Erdos460.Mean42
