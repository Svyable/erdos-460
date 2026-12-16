/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import FC460Bridge
public import ErdosAverageCertificates.Main.ConditionalFullVariance
public import ErdosAverageCertificates.Certificates.SelfRough
@[expose] public section

/-!
# Erdős 460 (i)/(iii): exact Chojecki concentration and the bounded-deficit wall

Exact labels.  This file is a **reduction / wall**, not a solution of
Erdős 460(i) or 460(iii), and not a Palomar submission.

* Pointwise, in either greedy convention, the rough subsum of the FC
  formulation is *exactly* Chojecki's forced sum
  `chojeckiF n = ∑ 0 < a < n, P⁻(n-a) > a, 1/a`
  (`roughSum_eq_chojeckiF`): every rough offset is forced into the greedy
  scan, and no other offset enters the rough subsum.  Hence 460(iii) is
  exactly `Tendsto chojeckiF atTop atTop`, with no convention dependence.
* `totalSum = properSum + chojeckiF` pointwise, so 460(iii) ⇒ 460(i).
* The converse is *not* formal: 460(i) fails iff the rough and proper
  parts are **jointly** bounded at arbitrarily large `n`
  (`not_tendsto_totalSum_iff_joint_bounded`), whereas 460(iii) fails iff
  `chojeckiF` alone is bounded at arbitrarily large `n`
  (`not_tendsto_chojeckiF_iff_bounded_deficit`).  The exact gap between
  (i) and (iii) is therefore the **proper-rescue wall**: if (iii) fails
  with deficit bound `C₀` while (i) holds, the proper sum must exceed
  every bound at arbitrarily large deficit points `chojeckiF n ≤ C₀`
  (`proper_rescue_of_bounded_deficit`).  Ruling out that rescue — or
  exhibiting it — is the whole remaining content separating (i) from
  (iii); neither is done here.
* What (i) does give, via the already-certified frequently-small proper
  sum (`properSum_frequently_le`), is `limsup chojeckiF = ∞`
  (`frequently_chojeckiF_ge_of_tendsto_totalSum`).  So (i) concentrates
  to a limsup statement about `chojeckiF`, (iii) to its liminf; the
  bounded-deficit sequence is the falsifier that separates them.
-/

open Filter

namespace FCReference.Erdos460

/-- Chojecki's forced rough sum `f(n) = ∑_{0<a<n, P⁻(n-a)>a} 1/a`, in
offset coordinates.  Identified with the repository's canonical
`selfRoughSum` (hence with `ErdosAverageCertificates.chojeckiF`, which is
defined as `selfRoughSum` in `ChojeckiAlmostAll.lean`) below; importing
that module would drag in the full analytic average-order stack, so the
identification is proved against `selfRoughSum` directly. -/
noncomputable def chojeckiF (n : ℕ) : ℝ :=
  ∑ a ∈ ErdosAverageCertificates.fullRoughDistances n, 1 / (a : ℝ)

theorem chojeckiF_eq_selfRoughSum (n : ℕ) :
    chojeckiF n = ErdosAverageCertificates.selfRoughSum n := by
  unfold chojeckiF ErdosAverageCertificates.selfRoughSum
  rw [← ErdosAverageCertificates.fullRoughSumR_eq_selfRoughSumQ,
    ErdosAverageCertificates.fullRoughSumR,
    ErdosAverageCertificates.roughTailQ_zero_eq_sum_fullRoughDistances]
  simp [Rat.cast_sum]

theorem chojeckiF_nonneg (n : ℕ) : 0 ≤ chojeckiF n :=
  Finset.sum_nonneg fun a _ ↦ by positivity

theorem chojeckiF_one : chojeckiF 1 = 0 := by
  unfold chojeckiF
  have : ErdosAverageCertificates.fullRoughDistances 1 = ∅ := by
    ext a
    simp only [ErdosAverageCertificates.mem_fullRoughDistances,
      Finset.notMem_empty, iff_false]
    omega
  rw [this]; simp

theorem chojeckiF_two : chojeckiF 2 = 1 := by
  unfold chojeckiF
  have : ErdosAverageCertificates.fullRoughDistances 2 = {1} := by
    ext a
    simp only [ErdosAverageCertificates.mem_fullRoughDistances,
      Finset.mem_singleton]
    constructor
    · rintro ⟨ha0, ha2, -⟩; omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, ErdosAverageCertificates.one_isRough 1⟩
  rw [this]; simp

/-- Primorial+1 control: `f(3) = 1 + 1/2 = 3/2` exactly. -/
theorem chojeckiF_three : chojeckiF 3 = 3 / 2 := by
  unfold chojeckiF
  have : ErdosAverageCertificates.fullRoughDistances 3 = {1, 2} := by
    ext a
    simp only [ErdosAverageCertificates.mem_fullRoughDistances,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha0, ha3, -⟩; omega
    · rintro (rfl | rfl)
      · refine ⟨by norm_num, by norm_num, Or.inr fun p hp hpd ↦ ?_⟩
        have hple := Nat.le_of_dvd (by norm_num) hpd
        have hp2 := hp.two_le
        omega
      · exact ⟨by norm_num, by norm_num, ErdosAverageCertificates.one_isRough 2⟩
  rw [this]; norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Plateau split: above the square-root cutoff (`n ≤ a^2`) a rough
translate `n - a > 1` must be prime; composite rough mass there is
exactly zero.  All composite rough mass lives below `√n`. -/
theorem prime_of_rough_of_sq_le {n a : ℕ} (ha : ¬ Proper n a)
    (h1 : 1 < n - a) (hsq : n ≤ a ^ 2) : (n - a).Prime := by
  by_contra hprime
  set m := n - a with hm
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨k, hk⟩ := hpd
  have hpd : p ∣ m := ⟨k, hk⟩
  have hk1 : 1 < k := by
    by_contra hk1
    have hk1 : k ≤ 1 := Nat.le_of_not_lt hk1
    interval_cases k
    · simp at hk; omega
    · rw [hk] at hprime; simp at hprime; exact hprime hp
  have hpk : p ≤ k := by
    have hq : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : k.minFac ∣ m := dvd_trans (Nat.minFac_dvd k) ⟨p, by rw [hk]; ring⟩
    exact le_trans (Nat.minFac_le_of_dvd hq.two_le hqd)
      (Nat.minFac_le (by omega))
  apply ha
  refine ⟨p, hp, ?_, hpd⟩
  by_contra hpa
  have hpa : a < p := Nat.lt_of_not_le hpa
  have h2 : a * a < p * k := mul_lt_mul'' hpa (lt_of_lt_of_le hpa hpk) (Nat.zero_le a) (Nat.zero_le a)
  rw [← pow_two] at h2
  omega


open ErdosAverageCertificates in
/-- A rough offset is coprime to every earlier translate, including the
anchor `c = 0`: a common prime divisor would divide `a - c < a` (or `a`
itself when `c = 0`), contradicting roughness. -/
theorem coprime_of_rough_of_lt {n a c : ℕ} (han : a ≤ n)
    (ha : ¬ Proper n a) (hc : c < a) :
    Nat.Coprime (n - a) (n - c) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpc
  apply ha
  refine ⟨p, hp, ?_, hpa⟩
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.sub_zero] at hpc
    have : p ∣ a := by
      have h := Nat.dvd_sub hpc hpa
      rwa [Nat.sub_sub_self han] at h
    exact Nat.le_of_dvd (by omega) this
  · have hdiff : p ∣ a - c := by
      have h := Nat.dvd_sub hpc hpa
      have he : n - c - (n - a) = a - c := by omega
      rwa [he] at h
    have := Nat.le_of_dvd (by omega : 0 < a - c) hdiff
    omega

/-- Every rough offset below `n` is forced into the greedy scan, in
either convention, once the scan reaches it. -/
theorem mem_greedyPrefix_of_rough {b : Bool} {n a : ℕ}
    (ha0 : 0 < a) (han : a < n) (ha : ¬ Proper n a) :
    ∀ t, a ≤ t → a ∈ greedyPrefix b n t := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro ht
    rw [greedyPrefix]
    by_cases hta : t + 1 = a
    · subst hta
      have hcond : t + 1 = 1 ∨
          ∀ c ∈ greedyPrefix b n t, Nat.Coprime (n - (t + 1)) (n - c) := by
        right
        intro c hc
        have hcle : c ≤ t :=
          (prefix_invariants b n (by omega) t (by omega)).1 c hc
        exact coprime_of_rough_of_lt han.le ha (by omega)
      simp only [hcond, ↓reduceIte]
      exact Finset.mem_insert_self _ _
    · have hat : a ≤ t := by omega
      split_ifs
      · exact Finset.mem_insert_of_mem (ih hat)
      · exact ih hat

open Classical in
/-- The rough part of the greedy scan is exactly the set of all rough
offsets: roughness forces selection, so the scan adds nothing and
removes nothing. -/
theorem selected_filter_rough_eq_fullRoughDistances (b : Bool) (n : ℕ) :
    (selected b n).filter (Rough n) =
      ErdosAverageCertificates.fullRoughDistances n := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hsel, haR⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, ha0, han⟩ := Finset.mem_filter.mp hsel
    refine ErdosAverageCertificates.mem_fullRoughDistances.mpr ⟨ha0, han, ?_⟩
    by_cases h1 : n - a = 1
    · exact Or.inl h1
    · right
      intro p hp hpd
      by_contra hle
      exact haR ⟨p, hp, by omega, hpd⟩
  · intro ha
    obtain ⟨ha0, han, hrough⟩ :=
      ErdosAverageCertificates.mem_fullRoughDistances.mp ha
    have haR : ¬ Proper n a := by
      rintro ⟨p, hp, hpa, hpd⟩
      rcases hrough with h1 | hrough
      · rw [h1] at hpd
        exact hp.ne_one (Nat.dvd_one.mp hpd)
      · exact absurd (hrough p hp hpd) (by omega)
    apply Finset.mem_filter.mpr
    refine ⟨?_, haR⟩
    apply Finset.mem_filter.mpr
    exact ⟨mem_greedyPrefix_of_rough ha0 han haR (n - 1) (by omega), ha0, han⟩

/-- **Exact Chojecki reduction, pointwise.**  In either convention the
FC rough subsum equals Chojecki's forced sum `chojeckiF n`. -/
theorem roughSum_eq_chojeckiF (b : Bool) (n : ℕ) :
    roughSum b n = chojeckiF n := by
  classical
  unfold roughSum chojeckiF
  congr 1
  exact selected_filter_rough_eq_fullRoughDistances b n

/-- The rough subsum does not depend on the anchor convention. -/
theorem roughSum_true_eq_false (n : ℕ) : roughSum true n = roughSum false n := by
  rw [roughSum_eq_chojeckiF, roughSum_eq_chojeckiF]

theorem properSum_nonneg (b : Bool) (n : ℕ) : 0 ≤ properSum b n := by
  classical
  unfold properSum
  exact Finset.sum_nonneg fun a _ ↦ by positivity

/-- Pointwise split of the FC total into proper part plus Chojecki's
forced rough sum. -/
theorem totalSum_eq_proper_add_chojeckiF (b : Bool) (n : ℕ) :
    totalSum b n =
      properSum b n + chojeckiF n := by
  classical
  rw [← roughSum_eq_chojeckiF b n]
  unfold totalSum properSum roughSum
  have hfilter : (selected b n).filter (Rough n) =
      (selected b n).filter (fun a => ¬ Proper n a) := by
    ext a
    simp [Rough]
  rw [hfilter]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- **460(iii) concentrated.**  The rough-only divergence question, in
either convention, is exactly pointwise divergence of Chojecki's sum. -/
theorem tendsto_roughSum_iff_chojeckiF (b : Bool) :
    Tendsto (roughSum b) atTop atTop ↔
      Tendsto chojeckiF atTop atTop := by
  have hfun : roughSum b = chojeckiF := funext (roughSum_eq_chojeckiF b)
  rw [hfun]

/-- 460(iii) ⇒ 460(i), in either convention: the total dominates the
rough part pointwise. -/
theorem tendsto_totalSum_of_chojeckiF (b : Bool)
    (h : Tendsto chojeckiF atTop atTop) :
    Tendsto (totalSum b) atTop atTop := by
  apply tendsto_atTop_mono _ h
  intro n
  rw [totalSum_eq_proper_add_chojeckiF]
  have := properSum_nonneg b n
  linarith

/-- General falsifier form: failure of divergence to `+∞` is exactly a
bounded-deficit sequence, i.e. one bound beaten arbitrarily far out. -/
theorem not_tendsto_atTop_iff_bounded_deficit (f : ℕ → ℝ) :
    ¬ Tendsto f atTop atTop ↔ ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, f n ≤ C := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    rw [tendsto_atTop]
    intro C
    obtain ⟨K, hK⟩ := hcon C
    exact eventually_atTop.mpr ⟨K, fun n hn ↦ (hK n hn).le⟩
  · rintro ⟨C, hC⟩ h
    obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp h (C + 1))
    obtain ⟨n, hnK, hnC⟩ := hC K
    have := hK n hnK
    linarith

/-- **Falsifier for 460(iii), exact:** it fails iff `chojeckiF` has a
bounded-deficit sequence.  A finite table never falsifies (iii); the
certificate is the pair `(C, ∀ K, ∃ n ≥ K, chojeckiF n ≤ C)`. -/
theorem not_tendsto_chojeckiF_iff_bounded_deficit :
    ¬ Tendsto chojeckiF atTop atTop ↔
      ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K,
        chojeckiF n ≤ C :=
  not_tendsto_atTop_iff_bounded_deficit _

/-- **Falsifier for 460(i), exact:** it fails iff rough and proper parts
are *jointly* bounded at arbitrarily large `n` — the same `n` must
carry both bounds.  This jointness is the whole gap to (iii). -/
theorem not_tendsto_totalSum_iff_joint_bounded (b : Bool) :
    ¬ Tendsto (totalSum b) atTop atTop ↔
      ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K,
        chojeckiF n ≤ C ∧ properSum b n ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (not_tendsto_atTop_iff_bounded_deficit _).mp h
    refine ⟨C, fun K ↦ ?_⟩
    obtain ⟨n, hnK, hnC⟩ := hC K
    rw [totalSum_eq_proper_add_chojeckiF] at hnC
    have hprop := properSum_nonneg b n
    have hrough := chojeckiF_nonneg n
    exact ⟨n, hnK, by linarith, by linarith⟩
  · rintro ⟨C, hC⟩
    apply (not_tendsto_atTop_iff_bounded_deficit _).mpr
    refine ⟨2 * C, fun K ↦ ?_⟩
    obtain ⟨n, hnK, hrough, hprop⟩ := hC K
    exact ⟨n, hnK, by rw [totalSum_eq_proper_add_chojeckiF]; linarith⟩

/-- **The bounded-deficit wall.**  If 460(iii) fails with deficit bound
`C₀` but 460(i) holds, then the proper sum must rescue every deficit
point eventually: it exceeds any prescribed bound at arbitrarily large
`n` with `chojeckiF n ≤ C₀`.  Exhibiting such a rescue, or proving it
impossible, is exactly what separates (i) from (iii). -/
theorem proper_rescue_of_bounded_deficit (b : Bool) {C₀ : ℝ}
    (hdef : ∀ K : ℕ, ∃ n ≥ K, chojeckiF n ≤ C₀)
    (htotal : Tendsto (totalSum b) atTop atTop) :
    ∀ C : ℝ, ∀ K : ℕ, ∃ n ≥ K,
      chojeckiF n ≤ C₀ ∧ C < properSum b n := by
  intro C K
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp htotal (C₀ + C + 1))
  obtain ⟨n, hn, hrough⟩ := hdef (max K N)
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have htot := hN n hnN
  rw [totalSum_eq_proper_add_chojeckiF] at htot
  exact ⟨n, hnK, hrough, by linarith⟩

/-- What 460(i) does concentrate to: `limsup chojeckiF = ∞`.  At
arbitrarily large `n` where the proper part is at most `43`
(`properSum_frequently_le`, the certified negation of 460(ii)), a
diverging total forces the Chojecki part itself to be large.  The
remaining wall for (iii) is purely the liminf / bounded-deficit side. -/
theorem frequently_chojeckiF_ge_of_tendsto_totalSum (b : Bool)
    (htotal : Tendsto (totalSum b) atTop atTop) :
    ∀ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, C ≤ chojeckiF n := by
  intro C K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htotal (C + 43))
  obtain ⟨n, hn, hprop⟩ := properSum_frequently_le b 43 (by norm_num) (max K N)
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn.le
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn.le
  have htot := hN n hnN
  rw [totalSum_eq_proper_add_chojeckiF] at htot
  exact ⟨n, hnK, by linarith⟩

/-- Boundary controls: at `n = 1` both sides are empty; at `n = 2` the
single rough offset `a = 1` contributes `1`. -/
theorem roughSum_one (b : Bool) : roughSum b 1 = 0 := by
  rw [roughSum_eq_chojeckiF, chojeckiF_one]

theorem roughSum_two (b : Bool) : roughSum b 2 = 1 := by
  rw [roughSum_eq_chojeckiF, chojeckiF_two]

theorem roughSum_three (b : Bool) : roughSum b 3 = 3 / 2 := by
  rw [roughSum_eq_chojeckiF, chojeckiF_three]

/-- Rough mass in one doubling band `(A, 2A]`. -/
noncomputable def bandMass (n A : ℕ) : ℝ :=
  ∑ a ∈ (ErdosAverageCertificates.fullRoughDistances n).filter
      (fun a => A < a ∧ a ≤ 2 * A), 1 / (a : ℝ)

/-- Weak upper sieve, elementary form: every doubling band carries mass
at most `1` (at most `A` offsets, each `< 1/A`).  The sharp form needed
for the `n^ε` lock is `O(1 / log A)` per band; that is the named missing
input in `tendsto_chojeckiF_iff_below_of_tail_bound`, not proved here. -/
theorem bandMass_le_one (n A : ℕ) (hA : 0 < A) : bandMass n A ≤ 1 := by
  classical
  unfold bandMass
  calc ∑ a ∈ (ErdosAverageCertificates.fullRoughDistances n).filter
          (fun a => A < a ∧ a ≤ 2 * A), 1 / (a : ℝ)
      ≤ ∑ _a ∈ (ErdosAverageCertificates.fullRoughDistances n).filter
          (fun a => A < a ∧ a ≤ 2 * A), 1 / (A : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        have haA : A < a := (Finset.mem_filter.mp ha).2.1
        apply one_div_le_one_div_of_le (by exact_mod_cast hA)
        exact_mod_cast haA.le
    _ = ((ErdosAverageCertificates.fullRoughDistances n).filter
          (fun a => A < a ∧ a ≤ 2 * A)).card * (1 / (A : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * (1 / (A : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : (ErdosAverageCertificates.fullRoughDistances n).filter
            (fun a => A < a ∧ a ≤ 2 * A) ⊆ Finset.Ioc A (2 * A) := by
          intro a ha
          have h := (Finset.mem_filter.mp ha).2
          exact Finset.mem_Ioc.mpr h
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Ioc] at hcard
        have : ((ErdosAverageCertificates.fullRoughDistances n).filter
            (fun a => A < a ∧ a ≤ 2 * A)).card ≤ A := by omega
        exact_mod_cast this
    _ = 1 := by field_simp

/-- Truncated Chojecki sum below a cutoff `B n` (e.g. `B n = n^ε`). -/
noncomputable def chojeckiBelow (B : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ a ∈ (ErdosAverageCertificates.fullRoughDistances n).filter
      (fun a => a ≤ B n), 1 / (a : ℝ)

theorem chojeckiBelow_le (B : ℕ → ℕ) (n : ℕ) :
    chojeckiBelow B n ≤ chojeckiF n := by
  classical
  unfold chojeckiBelow chojeckiF
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro a _ _
  positivity

/-- **The `n^ε` lock, conditional form.**  If the tail above the cutoff
is uniformly bounded — which is exactly what a per-band `O(1/log A)`
weak upper sieve would give, summing `1/log A` over doubling bands
`A = n^ε, 2n^ε, …, n` to `O_ε(1)` — then 460(iii) is equivalent to
divergence of the truncated sum below the cutoff.  Adversarial residues
must therefore suppress *every* band below `n^ε` simultaneously; the
tail cannot rescue or kill divergence.  The tail bound is a named
hypothesis here, never an axiom. -/
theorem tendsto_chojeckiF_iff_below_of_tail_bound (B : ℕ → ℕ) {C : ℝ}
    (htail : ∀ n, chojeckiF n ≤ chojeckiBelow B n + C) :
    Tendsto chojeckiF atTop atTop ↔ Tendsto (chojeckiBelow B) atTop atTop := by
  constructor
  · intro h
    rw [tendsto_atTop] at h ⊢
    intro D
    filter_upwards [h (D + C)] with n hn
    have := htail n
    linarith
  · intro h
    exact tendsto_atTop_mono (fun n => chojeckiBelow_le B n) h

end FCReference.Erdos460

#print axioms FCReference.Erdos460.roughSum_eq_chojeckiF
#print axioms FCReference.Erdos460.totalSum_eq_proper_add_chojeckiF
#print axioms FCReference.Erdos460.tendsto_roughSum_iff_chojeckiF
#print axioms FCReference.Erdos460.tendsto_totalSum_of_chojeckiF
#print axioms FCReference.Erdos460.not_tendsto_chojeckiF_iff_bounded_deficit
#print axioms FCReference.Erdos460.not_tendsto_totalSum_iff_joint_bounded
#print axioms FCReference.Erdos460.proper_rescue_of_bounded_deficit
#print axioms FCReference.Erdos460.frequently_chojeckiF_ge_of_tendsto_totalSum
#print axioms FCReference.Erdos460.chojeckiF_eq_selfRoughSum
#print axioms FCReference.Erdos460.prime_of_rough_of_sq_le
#print axioms FCReference.Erdos460.chojeckiF_three
#print axioms FCReference.Erdos460.bandMass_le_one
#print axioms FCReference.Erdos460.tendsto_chojeckiF_iff_below_of_tail_bound
