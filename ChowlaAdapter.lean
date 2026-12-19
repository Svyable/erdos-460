import Mathlib
import Finite
import ProblemSpec

namespace ChowlaAdapter

open Finset

/-- Prefix of a correlation sequence, indexed from offset one. -/
def corrPrefix (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, c (i + 1)

/-- Finite summation by parts, with arbitrary real weights. -/
theorem abel (c w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, c (i + 1) * w (i + 1)) =
      corrPrefix c N * w (N + 1) +
        ∑ i ∈ range N, corrPrefix c (i + 1) * (w (i + 1) - w (i + 2)) := by
  induction N with
  | zero => simp [corrPrefix]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp : corrPrefix c (N + 1) = corrPrefix c N + c (N + 1) := by
      simp only [corrPrefix, Finset.sum_range_succ]
    rw [hp]
    ring

/-- Exact endpoint-local reciprocal transfer. No correlation conjecture is assumed. -/
theorem reciprocal_abel (c : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, c (i + 1) * ((i + 1 : ℕ) : ℝ)⁻¹) =
      corrPrefix c N * ((N + 1 : ℕ) : ℝ)⁻¹ +
        ∑ i ∈ range N, corrPrefix c (i + 1) *
          (((i + 1 : ℕ) : ℝ)⁻¹ - ((i + 2 : ℕ) : ℝ)⁻¹) := by
  exact abel c (fun j => (j : ℝ)⁻¹) N

/-- Uniform corrPrefix control transfers to any nonnegative decreasing weight. -/
theorem weighted_bound (c w : ℕ → ℝ) (N : ℕ) (B : ℕ → ℝ)
    (h : ∀ j, j ≤ N → |corrPrefix c j| ≤ B j)
    (hw : 0 ≤ w (N + 1))
    (hd : ∀ i ∈ range N, w (i + 2) ≤ w (i + 1)) :
    |∑ i ∈ range N, c (i + 1) * w (i + 1)| ≤
      B N * w (N + 1) +
        ∑ i ∈ range N, B (i + 1) * (w (i + 1) - w (i + 2)) := by
  rw [abel]
  calc
    _ ≤ |corrPrefix c N * w (N + 1)| +
        |∑ i ∈ range N, corrPrefix c (i + 1) * (w (i + 1) - w (i + 2))| :=
      abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right (h N le_rfl) hw
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        have hh : i + 1 ≤ N := by
          have := Finset.mem_range.mp hi
          omega
        have hn := sub_nonneg.mpr (hd i hi)
        rw [abs_mul, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_right (h _ hh) hn

/-- Specialization to arbitrary finite shifted multiplicative correlations.
The caller supplies the arithmetic function and endpoint-local estimates. -/
def correlation (f : ℕ → ℝ) (shifts : Finset ℕ) (n a : ℕ) : ℝ :=
  ∏ h ∈ shifts, f (n - a + h)

theorem correlation_abel (f : ℕ → ℝ) (shifts : Finset ℕ) (n N : ℕ) :
    (∑ i ∈ range N, correlation f shifts n (i + 1) * ((i + 1 : ℕ) : ℝ)⁻¹) =
      corrPrefix (correlation f shifts n) N * ((N + 1 : ℕ) : ℝ)⁻¹ +
        ∑ i ∈ range N, corrPrefix (correlation f shifts n) (i + 1) *
          (((i + 1 : ℕ) : ℝ)⁻¹ - ((i + 2 : ℕ) : ℝ)⁻¹) :=
  reciprocal_abel _ _

/-- Centered pattern mass: the same Abel engine applies to sieve indicators. -/
theorem centered_pattern_bound (I : ℕ → ℝ) (density : ℝ)
    (w : ℕ → ℝ) (N : ℕ) (B : ℕ → ℝ)
    (h : ∀ j, j ≤ N → |corrPrefix (fun a => I a - density) j| ≤ B j)
    (hw : 0 ≤ w (N + 1))
    (hd : ∀ i ∈ range N, w (i + 2) ≤ w (i + 1)) :
    |∑ i ∈ range N, (I (i + 1) - density) * w (i + 1)| ≤
      B N * w (N + 1) +
        ∑ i ∈ range N, B (i + 1) * (w (i + 1) - w (i + 2)) :=
  weighted_bound _ w N B h hw hd

/-- Exact two-sign Walsh identity, the elementary pattern bridge. -/
theorem two_sign_walsh (x y s t : ℝ) :
    (1 + s * x) * (1 + t * y) / 4 =
      (1 + s * x + t * y + s * t * (x * y)) / 4 := by
  ring

/-- Finite prime avoidance indicator, without any probabilistic assumption. -/
def avoidance (P : Finset ℕ) (n a : ℕ) : ℝ :=
  ∏ p ∈ P, (if p ∣ n - a then (0 : ℝ) else 1)

/-- The precise local discrepancy input needed by the sieve adapter. -/
theorem avoidance_weighted_bound (P : Finset ℕ) (n N : ℕ)
    (density : ℝ) (w B : ℕ → ℝ)
    (h : ∀ j, j ≤ N →
      |corrPrefix (fun a => avoidance P n a - density) j| ≤ B j)
    (hw : 0 ≤ w (N + 1))
    (hd : ∀ i ∈ range N, w (i + 2) ≤ w (i + 1)) :
    |∑ i ∈ range N, (avoidance P n (i + 1) - density) * w (i + 1)| ≤
      B N * w (N + 1) +
        ∑ i ∈ range N, B (i + 1) * (w (i + 1) - w (i + 2)) :=
  centered_pattern_bound _ density w N B h hw hd

/-- A one-sided mass transfer: expected weighted mass minus the Abel error. -/
theorem avoidance_mass_lower (P : Finset ℕ) (n N : ℕ)
    (density : ℝ) (w B : ℕ → ℝ)
    (h : ∀ j, j ≤ N →
      |corrPrefix (fun a => avoidance P n a - density) j| ≤ B j)
    (hw : 0 ≤ w (N + 1))
    (hd : ∀ i ∈ range N, w (i + 2) ≤ w (i + 1)) :
    density * (∑ i ∈ range N, w (i + 1)) -
      (B N * w (N + 1) +
        ∑ i ∈ range N, B (i + 1) * (w (i + 1) - w (i + 2))) ≤
      ∑ i ∈ range N, avoidance P n (i + 1) * w (i + 1) := by
  have hb := avoidance_weighted_bound P n N density w B h hw hd
  have hl := (abs_le.mp hb).1
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hl
  linarith

/-- Adversarial primorial endpoints: any offset having a divisor in the
sieving set is excluded if that divisor also divides the endpoint. -/
theorem avoidance_zero_of_common_divisor (P : Finset ℕ) (n a p : ℕ)
    (hp : p ∈ P) (hn : p ∣ n) (ha : p ∣ a) :
    avoidance P n a = 0 := by
  classical
  unfold avoidance
  apply Finset.prod_eq_zero hp
  simp [Nat.dvd_sub hn ha]

/-- A whole interval of covered offsets contributes zero weighted mass. -/
theorem covered_interval_mass_zero (P : Finset ℕ) (n : ℕ)
    (S : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ a ∈ S, ∃ p ∈ P, p ∣ n ∧ p ∣ a) :
    (∑ a ∈ S, avoidance P n a * w a) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, hn, hpa⟩ := h a ha
  rw [avoidance_zero_of_common_divisor P n a p hp hn hpa, zero_mul]

/-- Abstract compactness upgrade: increasing open threshold sets that
cover a compact space eventually cover it at a single finite stage.
The finite-subcover input is explicit to keep the arithmetic interface separate. -/
theorem finite_stage_uniform {X : Type*} (U : ℕ → Set X)
    (hm : Monotone U)
    (hcover : ∃ F : Finset ℕ, ∀ x : X, ∃ j ∈ F, x ∈ U j) :
    ∃ N : ℕ, ∀ x : X, x ∈ U N := by
  obtain ⟨F, hF⟩ := hcover
  refine ⟨F.sup id, ?_⟩
  intro x
  obtain ⟨j, hj, hx⟩ := hF x
  have hjN : j ≤ F.sup id := Finset.le_sup (f := id) hj
  exact hm hjN hx

/-- Monotone mass threshold sets, ready for a compactness argument. -/
theorem mass_threshold_monotone {X : Type*} (M : ℕ → X → ℝ)
    (hM : ∀ x, Monotone (fun j => M j x)) (K : ℝ) :
    Monotone (fun j => {x : X | K < M j x}) := by
  intro i j hij x hx
  exact lt_of_lt_of_le hx (hM x hij)

/-- Finite-stage compactness reduction for monotone mass. -/
theorem uniform_mass_of_finite_cover {X : Type*} (M : ℕ → X → ℝ)
    (hM : ∀ x, Monotone (fun j => M j x))
    (hcover : ∀ K : ℝ, ∃ F : Finset ℕ,
      ∀ x : X, ∃ j ∈ F, K < M j x) :
    ∀ K : ℝ, ∃ N : ℕ, ∀ x : X, K < M N x := by
  intro K
  exact finite_stage_uniform (fun j => {x : X | K < M j x})
    (mass_threshold_monotone M hM K) (hcover K)

/-- A bounded limiting fiber obstructs a global uniform threshold theorem. -/
theorem bounded_fiber_obstruction {X : Type*} (M : ℕ → X → ℝ)
    (x : X) (C : ℝ) (h : ∀ j, M j x ≤ C) :
    ¬ (∃ N : ℕ, ∀ y : X, C < M N y) := by
  rintro ⟨N, hN⟩
  exact (not_lt_of_ge (h N)) (hN x)

/-- Escape mass suffices even when the bounded-scale contribution vanishes. -/
theorem escape_mass_transfer {X : Type*} (M E : ℕ → X → ℝ)
    (hME : ∀ n x, E n x ≤ M n x)
    (hE : ∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, K < E n x) :
    ∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, K < M n x := by
  intro K
  obtain ⟨N, hN⟩ := hE K
  exact ⟨N, fun n hn x => lt_of_lt_of_le (hN n hn x) (hME n x)⟩

/-- Chain the local Abel lower bound to a uniform threshold on the actual
endpoint sequence. The prime set, cutoff, density and error may all vary. -/
theorem endpoint_mass_diverges
    (P : ℕ → Finset ℕ) (A : ℕ → ℕ) (d : ℕ → ℝ)
    (w B : ℕ → ℕ → ℝ)
    (h : ∀ n j, j ≤ A n →
      |corrPrefix (fun a => avoidance (P n) n a - d n) j| ≤ B n j)
    (hw : ∀ n, 0 ≤ w n (A n + 1))
    (hd : ∀ n i, i ∈ range (A n) → w n (i + 2) ≤ w n (i + 1))
    (hg : ∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      K < d n * (∑ i ∈ range (A n), w n (i + 1)) -
        (B n (A n) * w n (A n + 1) +
          ∑ i ∈ range (A n), B n (i + 1) * (w n (i + 1) - w n (i + 2)))) :
    ∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      K < ∑ i ∈ range (A n), avoidance (P n) n (i + 1) * w n (i + 1) := by
  intro K
  obtain ⟨N, hN⟩ := hg K
  refine ⟨N, ?_⟩
  intro n hn
  exact lt_of_lt_of_le (hN n hn)
    (avoidance_mass_lower (P n) n (A n) (d n) (w n) (B n)
      (h n) (hw n) (hd n))

/-- A bad endpoint sequence defeats any proposed diverging lower certificate. -/
theorem bounded_subsequence_obstruction (M : ℕ → ℝ) (C : ℝ)
    (h : ∀ N : ℕ, ∃ n ≥ N, M n ≤ C) :
    ¬ (∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, K < M n) := by
  intro hg
  obtain ⟨N, hN⟩ := hg C
  obtain ⟨n, hn, hc⟩ := h N
  exact (not_lt_of_ge hc) (hN n hn)

/-- Exact offset-dependent roughness shadow. The cutoff is the offset,
not a fixed prime set. -/
theorem rough_offset_iff (n a : ℕ) (ha : 0 < a) (han : a < n) :
    n - a ∈ Erdos460.roughSet n ↔
      ∀ p : ℕ, p.Prime → p ∣ n - a → a < p := by
  classical
  unfold Erdos460.roughSet
  rw [Finset.mem_filter]
  have hi : n - a ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  have he : n - (n - a) = a := by omega
  rw [he]
  simp only [hi, true_and, Erdos460.Rough]
  constructor
  · rintro (hone | h)
    · intro p hp hd
      rw [hone] at hd
      have h1 := Nat.dvd_one.mp hd
      exact (hp.ne_one h1).elim
    · exact h
  · exact Or.inr

/-- A fixed cutoff is a valid sufficient certificate only when it
dominates the actual offset. -/
theorem fixed_cutoff_lifts (n a z : ℕ) (ha : 0 < a) (han : a < n)
    (haz : a ≤ z)
    (h : ∀ p : ℕ, p.Prime → p ∣ n - a → z < p) :
    n - a ∈ Erdos460.roughSet n := by
  apply (rough_offset_iff n a ha han).2
  intro p hp hd
  exact lt_of_le_of_lt haz (h p hp hd)

/-- Smallest positive cutoff already admits a false positive:
offset 2, endpoint 4, translated integer 2. -/
theorem fixed_cutoff_false_positive :
    (∀ p : ℕ, p.Prime → p ∣ 4 - 2 → 1 < p) ∧
      ¬ (4 - 2 ∈ Erdos460.roughSet 4) := by
  constructor
  · intro p hp _
    exact hp.one_lt
  · intro h
    have hh := (rough_offset_iff 4 2 (by decide) (by decide)).1 h
    have hbad := hh 2 Nat.prime_two (by decide)
    omega

/-- Any certified translated subset contributes at most the exact rough mass.
This is the no-leakage interface for disjoint shell certificates. -/
theorem certified_subset_mass (n : ℕ) (S : Finset ℕ)
    (h : ∀ m ∈ S, m ∈ Erdos460.roughSet n) :
    Erdos460.weight n S ≤ Erdos460.weight n (Erdos460.roughSet n) := by
  unfold Erdos460.weight
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- A certificate indexed by translated integers lifts without any
fixed-cutoff approximation in the final statement. -/
theorem certified_cutoff_mass (n : ℕ) (S : Finset ℕ) (z : ℕ → ℕ)
    (hi : ∀ m ∈ S, 0 < m ∧ m < n)
    (hz : ∀ m ∈ S, n - m ≤ z m)
    (hp : ∀ m ∈ S, ∀ p : ℕ, p.Prime → p ∣ m → z m < p) :
    Erdos460.weight n S ≤ Erdos460.weight n (Erdos460.roughSet n) := by
  apply certified_subset_mass
  intro m hm
  obtain ⟨hm0, hmn⟩ := hi m hm
  have he : n - (n - m) = m := by omega
  have hh := fixed_cutoff_lifts n (n - m) (z m)
    (by omega) (by omega) (hz m hm)
    (by rw [he]; exact hp m hm)
  simpa only [he] using hh

/-- A composite witness with a small prime factor kills the rough
certificate, without searching any other prime. -/
theorem small_factor_excludes (n a p : ℕ) (ha : 0 < a) (han : a < n)
    (hp : p.Prime) (hd : p ∣ n - a) (hle : p ≤ a) :
    n - a ∉ Erdos460.roughSet n := by
  intro h
  exact (not_lt_of_ge hle) ((rough_offset_iff n a ha han).1 h p hp hd)

/-- Factor-pair pruning: two nontrivial factors both exceeding the
offset force the translated integer beyond the square of the offset. -/
theorem rough_factor_pair_cut (n a u v : ℕ)
    (ha : 0 < a) (han : a < n)
    (hu : u.Prime) (hv : v.Prime)
    (he : n - a = u * v)
    (h : n - a ∈ Erdos460.roughSet n) :
    a * a < n - a := by
  have hr := (rough_offset_iff n a ha han).1 h
  have hdu : u ∣ n - a := ⟨v, he⟩
  have hdv : v ∣ n - a := ⟨u, by rw [he, Nat.mul_comm]⟩
  have h1 := hr u hu hdu
  have h2 := hr v hv hdv
  rw [he]
  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

/-- General rank pruning, including repeated prime factors. -/
theorem prime_list_rank_cut (a : ℕ) (L : List ℕ)
    (h : ∀ p ∈ L, a < p) :
    a ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : a ≤ p := (h p (by simp)).le
    have ht : ∀ q ∈ L, a < q := by
      intro q hq
      exact h q (by simp [hq])
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [Nat.mul_comm (a ^ L.length) a]
    exact Nat.mul_le_mul hp (ih ht)

/-- Rank pruning lifts to the exact rough set for any supplied prime
factorization. The factor list may contain repetitions. -/
theorem rough_rank_cut (n a : ℕ) (L : List ℕ)
    (ha : 0 < a) (han : a < n)
    (hprod : L.prod = n - a)
    (hp : ∀ p ∈ L, p.Prime)
    (hd : ∀ p ∈ L, p ∣ n - a)
    (hr : n - a ∈ Erdos460.roughSet n) :
    a ^ L.length ≤ n - a := by
  rw [← hprod]
  apply prime_list_rank_cut
  intro p hm
  exact (rough_offset_iff n a ha han).1 hr p (hp p hm) (hd p hm)

/-- The inverse rank test rejects an entire factorization class. -/
theorem rank_excludes (n a : ℕ) (L : List ℕ)
    (ha : 0 < a) (han : a < n)
    (hprod : L.prod = n - a)
    (hp : ∀ p ∈ L, p.Prime)
    (hd : ∀ p ∈ L, p ∣ n - a)
    (hbad : n - a < a ^ L.length) :
    n - a ∉ Erdos460.roughSet n := by
  intro hr
  exact (not_lt_of_ge (rough_rank_cut n a L ha han hprod hp hd hr)) hbad

/-- Sharp integer rank cut: equality at the offset is forbidden. -/
theorem rough_rank_cut_sharp (n a : ℕ) (L : List ℕ)
    (ha : 0 < a) (han : a < n)
    (hprod : L.prod = n - a)
    (hp : ∀ p ∈ L, p.Prime)
    (hd : ∀ p ∈ L, p ∣ n - a)
    (hr : n - a ∈ Erdos460.roughSet n) :
    (a + 1) ^ L.length ≤ n - a := by
  have aux : ∀ T : List ℕ, (∀ p ∈ T, a + 1 ≤ p) →
      (a + 1) ^ T.length ≤ T.prod := by
    intro T
    induction T with
    | nil => simp
    | cons p T ih =>
      intro h
      simp only [List.length_cons, List.prod_cons, pow_succ]
      rw [Nat.mul_comm ((a + 1) ^ T.length) (a + 1)]
      exact Nat.mul_le_mul (h p (by simp)) (ih
        (by intro q hq; exact h q (by simp [hq])))
  rw [← hprod]
  apply aux
  intro p hm
  exact (rough_offset_iff n a ha han).1 hr p (hp p hm) (hd p hm)

/-- The upper half is empty except for the terminal translate 1,
provided a prime divisor exists. -/
theorem upper_half_excludes (n a p : ℕ)
    (ha : 0 < a) (han : a < n) (hhalf : n - a ≤ a)
    (hp : p.Prime) (hd : p ∣ n - a) :
    n - a ∉ Erdos460.roughSet n := by
  apply small_factor_excludes n a p ha han hp hd
  exact le_trans (Nat.le_of_dvd (by omega) hd) hhalf

/-- Exact upper-half classification, including the terminal boundary. -/
theorem upper_half_iff_terminal (n a : ℕ)
    (ha : 0 < a) (han : a < n) (hhalf : n - a ≤ a) :
    n - a ∈ Erdos460.roughSet n ↔ n - a = 1 := by
  constructor
  · intro hr
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    exact upper_half_excludes n a p ha han hhalf hp hd hr
  · intro he
    apply (rough_offset_iff n a ha han).2
    intro p hp hd
    rw [he] at hd
    exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

/-- Exact inverse certificate: a nonrough admissible offset has a
prime blocker no larger than the offset. -/
theorem nonrough_iff_blocker (n a : ℕ) (ha : 0 < a) (han : a < n) :
    n - a ∉ Erdos460.roughSet n ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n - a ∧ p ≤ a := by
  classical
  rw [rough_offset_iff n a ha han]
  push_neg
  tauto

/-- Two offsets blocked by the same prime have a divisible gap.
The common endpoint is retained, rather than relaxed independently. -/
theorem common_blocker_gap (n a b p : ℕ)
    (hab : a ≤ b) (hbn : b ≤ n)
    (ha : p ∣ n - a) (hb : p ∣ n - b) :
    p ∣ b - a := by
  have he : (n - a) - (n - b) = b - a := by omega
  rw [← he]
  exact Nat.dvd_sub ha hb

/-- A prime cannot block two distinct offsets closer than itself. -/
theorem common_blocker_spacing (n a b p : ℕ)
    (hab : a < b) (hbn : b ≤ n)
    (ha : p ∣ n - a) (hb : p ∣ n - b) :
    p ≤ b - a := by
  exact Nat.le_of_dvd (by omega) (common_blocker_gap n a b p hab.le hbn ha hb)

/-- First and second Bonferroni bounds in blocker-count coordinates.
The quadratic expression is twice the second truncation. -/
theorem blocker_count_sandwich (r : ℕ) :
    1 - (r : ℝ) ≤ (if r = 0 then (1 : ℝ) else 0) ∧
    (if r = 0 then (1 : ℝ) else 0) ≤
      ((r : ℝ) - 1) * ((r : ℝ) - 2) / 2 := by
  by_cases h0 : r = 0
  · subst r
    norm_num
  · simp only [h0, if_false]
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    constructor
    · linarith
    · by_cases he : r = 1
      · subst r
        norm_num
      · have h2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (by norm_num)

/-- Both directions survive summation against arbitrary nonnegative weights. -/
theorem weighted_blocker_sandwich (S : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) :
    (∑ a ∈ S, w a * (1 - (r a : ℝ))) ≤
      (∑ a ∈ S, w a * (if r a = 0 then (1 : ℝ) else 0)) ∧
    (∑ a ∈ S, w a * (if r a = 0 then (1 : ℝ) else 0)) ≤
      ∑ a ∈ S, w a * (((r a : ℝ) - 1) * ((r a : ℝ) - 2) / 2) := by
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (blocker_count_sandwich (r a)).1 (hw a ha)
  · apply Finset.sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_left (blocker_count_sandwich (r a)).2 (hw a ha)

/-- Two probability laws with equal moments through degree two but
different zero-blocker mass. This falsifies unrestricted moment recovery. -/
theorem second_moment_shadow_collision :
    ∃ A B : Fin 4 → ℚ,
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧
      (∑ i, A i) = 1 ∧ (∑ i, B i) = 1 ∧
      (∑ i, A i * (i.val : ℚ)) = (∑ i, B i * (i.val : ℚ)) ∧
      (∑ i, A i * (i.val : ℚ)^2) = (∑ i, B i * (i.val : ℚ)^2) ∧
      A 0 = 1/4 ∧ B 0 = 0 := by
  refine ⟨![1/4, 0, 3/4, 0], ![0, 3/4, 0, 1/4], ?_⟩
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

/-- A stronger certificate than raw moments: if all positive blocker
counts are at least two, the first moment bounds the covered mass. -/
theorem gap_sensitive_lower (r : ℕ) (h : r ≠ 1) :
    1 - (r : ℝ) / 2 ≤ (if r = 0 then (1 : ℝ) else 0) := by
  by_cases hz : r = 0
  · subst r
    norm_num
  · simp only [hz, if_false]
    have hr : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    linarith

/-- Least-prime-factor interval geometry, with the minimum certificate
explicit. The same integer contributes on one contiguous endpoint interval. -/
theorem least_factor_interval (m p n : ℕ)
    (hm : 0 < m) (hmn : m < n)
    (hp : p.Prime) (hd : p ∣ m)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    m ∈ Erdos460.roughSet n ↔ n < m + p := by
  have he : n - (n - m) = m := by omega
  have hh := rough_offset_iff n (n - m) (by omega) (by omega)
  rw [he] at hh
  constructor
  · intro hr
    have h := hh.mp hr p hp hd
    omega
  · intro hn
    apply hh.mpr
    intro q hq hqd
    have h := hmin q hq hqd
    omega

/-- Interval persistence: if a translated integer survives at a later
endpoint, it survives at every intermediate admissible endpoint. -/
theorem rough_endpoint_persistence (m n N : ℕ)
    (hm : 0 < m) (hmn : m < n) (hnN : n ≤ N)
    (h : m ∈ Erdos460.roughSet N) :
    m ∈ Erdos460.roughSet n := by
  have heN : N - (N - m) = m := by omega
  have hen : n - (n - m) = m := by omega
  have hN := rough_offset_iff N (N - m) (by omega) (by omega)
  rw [heN] at hN
  have hh := rough_offset_iff n (n - m) (by omega) (by omega)
  rw [hen] at hh
  apply hh.mpr
  intro p hp hd
  have hlt := hN.mp h p hp hd
  omega

/-- At expiration the least prime factor divides the endpoint itself.
This couples all simultaneous deaths to the same integer. -/
theorem expiration_prime_divides_endpoint (m p n : ℕ)
    (hd : p ∣ m) (he : n = m + p) : p ∣ n := by
  rw [he]
  exact dvd_add hd (dvd_refl p)

/-- A death at age p has the unique translated integer n-p. -/
theorem expiration_unique (m m' p n : ℕ)
    (h : n = m + p) (h' : n = m' + p) : m = m' := by
  omega

/-- No expiration at a prime age unless that prime divides the new endpoint. -/
theorem expiration_excluded (m p n : ℕ)
    (hd : p ∣ m) (hn : ¬ p ∣ n) : n ≠ m + p := by
  intro he
  exact hn (expiration_prime_divides_endpoint m p n hd he)

/-- Exact scalar decay for a surviving interval of positive age. -/
theorem reciprocal_decay (a : ℝ) (ha : 0 < a) :
    1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
  have h1 : a ≠ 0 := ne_of_gt ha
  have h2 : a + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Finite birth/death bookkeeping, with the partition encoded by a
survivor subset. No independence assumption on deaths and survivors. -/
theorem interval_step_balance (S T : Finset ℕ) (hTS : T ⊆ S)
    (w v : ℕ → ℝ) (birth : ℝ) :
    birth + (∑ m ∈ T, v m) - (∑ m ∈ S, w m) =
      birth - (∑ m ∈ S \ T, w m) -
        ∑ m ∈ T, (w m - v m) := by
  classical
  have hs : (∑ m ∈ S \ T, w m) + (∑ m ∈ T, w m) =
      ∑ m ∈ S, w m := Finset.sum_sdiff hTS
  rw [Finset.sum_sub_distrib]
  linarith

/-- A uniform lower bound on the actual rough mass closes the exact
repository target, for either initial-zero convention. -/
theorem rough_target_of_mass (b : Bool)
    (h : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
      C < Erdos460.weight n (Erdos460.roughSet n)) :
    Erdos460.ProblemSpec.RoughDiverges b := by
  intro C
  obtain ⟨K, hK⟩ := h C
  exact ⟨K, fun n hn _ _ => hK n hn⟩

/-- Actual survivor set at the next endpoint, excluding the newborn. -/
noncomputable def survivors (n : ℕ) : Finset ℕ :=
  (Erdos460.roughSet (n + 1)).erase n

theorem survivors_subset (n : ℕ) :
    survivors n ⊆ Erdos460.roughSet n := by
  classical
  intro m hm
  obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hm
  have hi := (Finset.mem_filter.mp hr).1
  have hb := Finset.mem_Ico.mp hi
  exact rough_endpoint_persistence m n (n + 1) (by omega)
    (by omega) (by omega) hr

/-- The newborn has age one and is always rough at a positive endpoint. -/
theorem newborn_rough (n : ℕ) (hn : 0 < n) :
    n ∈ Erdos460.roughSet (n + 1) := by
  have h := (rough_offset_iff (n + 1) 1 (by omega) (by omega)).2
    (fun p hp _ => hp.one_lt)
  have he : n + 1 - 1 = n := by omega
  simpa only [he] using h

/-- Exact recurrence on the original rough sets, without a probabilistic
or independent-expiration hypothesis. -/
theorem actual_interval_balance (n : ℕ) (hn : 0 < n) :
    Erdos460.weight (n + 1) (Erdos460.roughSet (n + 1)) -
      Erdos460.weight n (Erdos460.roughSet n) =
    1 - (∑ m ∈ Erdos460.roughSet n \ survivors n, 1 / ((n-m : ℕ) : ℝ)) -
      ∑ m ∈ survivors n,
        (1 / ((n-m : ℕ) : ℝ) - 1 / ((n+1-m : ℕ) : ℝ)) := by
  classical
  have he : insert n (survivors n) = Erdos460.roughSet (n+1) :=
    Finset.insert_erase (newborn_rough n hn)
  have hnot : n ∉ survivors n := by simp [survivors]
  have hb := interval_step_balance (Erdos460.roughSet n) (survivors n)
    (survivors_subset n) (fun m => 1 / ((n-m : ℕ) : ℝ))
    (fun m => 1 / ((n+1-m : ℕ) : ℝ)) 1
  unfold Erdos460.weight
  rw [← he, Finset.sum_insert hnot]
  have hage : n+1-n = 1 := by omega
  simpa [hage] using hb

/-- A one-sided growth cap converts uniform local peaks into pointwise
divergence. The window length must be paid for in the peak threshold. -/
theorem local_peak_closure (M : ℕ → ℝ)
    (hg : ∀ n, M (n+1) ≤ M n + 1)
    (hpeak : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
      ∃ h : ℕ, C + (h : ℝ) < M (n+h)) :
    ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, C < M n := by
  have cap : ∀ n h : ℕ, M (n+h) ≤ M n + (h : ℝ) := by
    intro n h
    induction h with
    | zero => simp
    | succ h ih =>
      have hs := hg (n+h)
      rw [Nat.add_succ]
      push_cast
      linarith
  intro C
  obtain ⟨K, hK⟩ := hpeak C
  refine ⟨K, ?_⟩
  intro n hn
  obtain ⟨h, hh⟩ := hK n hn
  have hc := cap n h
  linarith

/-- The exact arithmetic recurrence yields the unit growth cap once
the two loss terms are shown nonnegative. -/
theorem balance_growth_cap (M D E : ℕ → ℝ)
    (hb : ∀ n, M (n+1) - M n = 1 - D n - E n)
    (hd : ∀ n, 0 ≤ D n) (he : ∀ n, 0 ≤ E n) :
    ∀ n, M (n+1) ≤ M n + 1 := by
  intro n
  have h := hb n
  have h1 := hd n
  have h2 := he n
  linarith

/-- Old intervals at a later endpoint form a subset of the earlier
rough set; this is the arithmetic no-leakage condition for propagation. -/
theorem old_intervals_subset (n h : ℕ) :
    (Erdos460.roughSet (n+h)).filter (fun m => m < n) ⊆
      Erdos460.roughSet n := by
  classical
  intro m hm
  obtain ⟨hr, hmn⟩ := Finset.mem_filter.mp hm
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
  exact rough_endpoint_persistence m n (n+h) (by omega) hmn (by omega) hr

/-- Old mass cannot increase when the endpoint advances. -/
theorem old_interval_mass_le (n h : ℕ) :
    Erdos460.weight (n+h)
      ((Erdos460.roughSet (n+h)).filter (fun m => m < n)) ≤
        Erdos460.weight n (Erdos460.roughSet n) := by
  classical
  let S := (Erdos460.roughSet (n+h)).filter (fun m => m < n)
  calc
    Erdos460.weight (n+h) S ≤ Erdos460.weight n S := by
      unfold Erdos460.weight
      apply Finset.sum_le_sum
      intro m hm
      have hmn := (Finset.mem_filter.mp hm).2
      have hp : (0 : ℝ) < ((n-m : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n-m by omega)
      have hle : ((n-m : ℕ) : ℝ) ≤ ((n+h-m : ℕ) : ℝ) := by
        exact_mod_cast (show n-m ≤ n+h-m by omega)
      exact one_div_le_one_div_of_le hp hle
    _ ≤ _ := certified_subset_mass n S (old_intervals_subset n h)

/-- Zero newborn penalty: a later old-interval certificate lifts directly
to the earlier exact rough mass. -/
theorem old_certificate_lifts (n h : ℕ) (S : Finset ℕ)
    (hs : S ⊆ (Erdos460.roughSet (n+h)).filter (fun m => m < n)) :
    Erdos460.weight (n+h) S ≤ Erdos460.weight n (Erdos460.roughSet n) := by
  calc
    Erdos460.weight (n+h) S ≤ Erdos460.weight (n+h)
        ((Erdos460.roughSet (n+h)).filter (fun m => m < n)) := by
      unfold Erdos460.weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := old_interval_mass_le n h

/-- Aggregate certificate: disjointness is not assumed implicitly.
The supplied finite set is the union of all certified contributions,
so each translated integer is counted exactly once. -/
theorem aggregate_escape_closure (b : Bool)
    (S : ℕ → Finset ℕ) (h : ℕ → ℕ)
    (hs : ∀ n, S n ⊆
      (Erdos460.roughSet (n + h n)).filter (fun m => m < n))
    (hg : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
      C < Erdos460.weight (n + h n) (S n)) :
    Erdos460.ProblemSpec.RoughDiverges b := by
  apply rough_target_of_mass
  intro C
  obtain ⟨K, hK⟩ := hg C
  refine ⟨K, ?_⟩
  intro n hn
  exact lt_of_lt_of_le (hK n hn) (old_certificate_lifts n (h n) (S n) (hs n))

/-- Aggregate different attack lanes at different future endpoints.
Each lane must lift to the same original endpoint. Pairwise disjointness
is enforced by the union certificate, not assumed from the lane labels. -/
theorem aggregate_union_sound (n : ℕ) (I : Finset ℕ)
    (S : ℕ → Finset ℕ) (h : ℕ → ℕ)
    (hs : ∀ i ∈ I, S i ⊆
      (Erdos460.roughSet (n + h i)).filter (fun m => m < n)) :
    Erdos460.weight n (I.biUnion S) ≤
      Erdos460.weight n (Erdos460.roughSet n) := by
  classical
  apply certified_subset_mass
  intro m hm
  obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp hm
  exact old_intervals_subset n (h i) (hs i hi hmi)

/-- The aggregate union certificate closes the original target if its
mass diverges. The remaining arithmetic input is deliberately explicit. -/
theorem aggregate_union_closure (b : Bool) (I : ℕ → Finset ℕ)
    (S : ℕ → ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ)
    (hs : ∀ n i, i ∈ I n → S n i ⊆
      (Erdos460.roughSet (n + h n i)).filter (fun m => m < n))
    (hg : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
      C < Erdos460.weight n ((I n).biUnion (S n))) :
    Erdos460.ProblemSpec.RoughDiverges b := by
  apply rough_target_of_mass
  intro C
  obtain ⟨K, hK⟩ := hg C
  refine ⟨K, ?_⟩
  intro n hn
  exact lt_of_lt_of_le (hK n hn)
    (aggregate_union_sound n (I n) (S n) (h n) (hs n))

end ChowlaAdapter

#print axioms ChowlaAdapter.abel
#print axioms ChowlaAdapter.weighted_bound
#print axioms ChowlaAdapter.correlation_abel

#print axioms ChowlaAdapter.avoidance_weighted_bound

#print axioms ChowlaAdapter.avoidance_mass_lower

#print axioms ChowlaAdapter.covered_interval_mass_zero

#print axioms ChowlaAdapter.finite_stage_uniform

#print axioms ChowlaAdapter.uniform_mass_of_finite_cover
#print axioms ChowlaAdapter.bounded_fiber_obstruction
#print axioms ChowlaAdapter.escape_mass_transfer

#print axioms ChowlaAdapter.endpoint_mass_diverges
#print axioms ChowlaAdapter.bounded_subsequence_obstruction

#print axioms ChowlaAdapter.rough_offset_iff
#print axioms ChowlaAdapter.fixed_cutoff_lifts
#print axioms ChowlaAdapter.fixed_cutoff_false_positive

#print axioms ChowlaAdapter.certified_cutoff_mass

#print axioms ChowlaAdapter.rough_factor_pair_cut

#print axioms ChowlaAdapter.rough_rank_cut
#print axioms ChowlaAdapter.rank_excludes

#print axioms ChowlaAdapter.rough_rank_cut_sharp
#print axioms ChowlaAdapter.upper_half_excludes

#print axioms ChowlaAdapter.upper_half_iff_terminal

#print axioms ChowlaAdapter.nonrough_iff_blocker
#print axioms ChowlaAdapter.common_blocker_spacing

#print axioms ChowlaAdapter.weighted_blocker_sandwich

#print axioms ChowlaAdapter.second_moment_shadow_collision
#print axioms ChowlaAdapter.gap_sensitive_lower

#print axioms ChowlaAdapter.least_factor_interval
#print axioms ChowlaAdapter.rough_endpoint_persistence

#print axioms ChowlaAdapter.expiration_prime_divides_endpoint

#print axioms ChowlaAdapter.interval_step_balance
#print axioms ChowlaAdapter.rough_target_of_mass

#print axioms ChowlaAdapter.actual_interval_balance

#print axioms ChowlaAdapter.local_peak_closure

#print axioms ChowlaAdapter.old_interval_mass_le

#print axioms ChowlaAdapter.old_certificate_lifts

#print axioms ChowlaAdapter.aggregate_escape_closure

#print axioms ChowlaAdapter.aggregate_union_sound
#print axioms ChowlaAdapter.aggregate_union_closure
