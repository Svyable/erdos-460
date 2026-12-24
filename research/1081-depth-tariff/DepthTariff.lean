/-
Elementary hereditary count adapted from haoruilee/jsp-000898-lean,
commit 23eba0f60ecc2b3e7d2f5c380f048026dfab23f8,
JSP000898/HeckeDivergence.lean (Apache-2.0).
Original formalization by haoruilee; finite tilted depth extension by
Sven Hardy Benson and OpenAI Codex. No Hecke or OAI library imported.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Harmonic depth tariff for hereditary squarefree families

The #1081 donor's global hereditary count is reused unchanged. A positive
tilt on exceptional primes replaces the fixed-depth polynomial with an
explicit variable-depth exponential tariff. This is a global bound, not
a claim about translates in a fixed endpoint's short interval.
-/

@[expose] public noncomputable section

namespace SvyableDepthTariff

open Filter Set Finset
open scoped Classical Topology BigOperators

/-- Donor's Chebyshev count for a divisor-closed squarefree family. -/
theorem card_hereditary_sqf_le
    {X : ℝ} (hX : 4 ≤ X) (ℱ : Finset ℕ)
    (hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n)
    (hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ) :
    (ℱ.card : ℝ) ≤
      Real.sqrt X + 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let ℱ_le := ℱ.filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt X)
  let ℱ_gt := ℱ.filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt X)
  have hcard_split : (ℱ.card : ℝ) = (ℱ_le.card : ℝ) + (ℱ_gt.card : ℝ) := by
    have hcard_nat : ℱ_le.card + ℱ_gt.card = ℱ.card := by
      have hunion : ℱ_le ∪ ℱ_gt = ℱ := by
        ext n
        by_cases h : (n : ℝ) ≤ Real.sqrt X
        · simp [ℱ_le, ℱ_gt, h]
        · simp [ℱ_le, ℱ_gt, h, not_le.mp h]
      have hdisj : Disjoint ℱ_le ℱ_gt := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard_nat.symm
  have hle_bound : (ℱ_le.card : ℝ) ≤ Real.sqrt X := by
    have hsub : ℱ_le ⊆ Finset.Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro n hn
      have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
      have hnsq : (n : ℝ) ≤ Real.sqrt X := (Finset.mem_filter.mp hn).2
      refine Finset.mem_Icc.mpr ⟨(hℱ_sub n hnℱ).1, ?_⟩
      exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr hnsq
    calc
      (ℱ_le.card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.sqrt X⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊Real.sqrt X⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hgt_weighted :
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X) ≤
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
    calc
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X)
          = ∑ _n ∈ ℱ_gt, ((1 / 2 : ℝ) * Real.log X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ ℱ_gt, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
        have hngt : Real.sqrt X < (n : ℝ) := not_le.mp (Finset.mem_filter.mp hn).2
        have hsqf : Squarefree n := (hℱ_sub n hnℱ).2.2
        have hprod_real : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
        have hlog_eq : Real.log (n : ℝ) = ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
          rw [hprod_real, Real.log_prod]
          intro q hq
          exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
        have hhalf_log : (1 / 2 : ℝ) * Real.log X = Real.log (Real.sqrt X) := by
          rw [Real.log_sqrt hX_pos.le]; ring
        rw [← hlog_eq, hhalf_log]
        exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hngt.le
      _ ≤ ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        refine Finset.sum_nonneg fun q hq => ?_
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le
        exact Real.log_nonneg hq1
  have hreindex :
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) ≤
        Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    let S₁ : Finset (Σ _ : ℕ, ℕ) := ℱ.sigma (fun n => n.primeFactors)
    let S₂ : Finset (Σ _ : ℕ, ℕ) :=
      ℱ.sigma (fun m => (Finset.Ioc 0 ⌊X / (m : ℝ)⌋₊).filter Nat.Prime)
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hf_maps : ∀ p ∈ S₁, f p ∈ S₂ := by
      intro p hp
      rcases p with ⟨n, q⟩
      rw [Finset.mem_sigma] at hp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hp.2
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hp.2
      have hmℱ : n / q ∈ ℱ := hℱ_hered n hp.1 q hp.2
      have hm_pos : (0 : ℝ) < ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n / q by have := (hℱ_sub (n / q) hmℱ).1; omega)
      have hmul_eq : (n / q) * q = n := Nat.div_mul_cancel hq_dvd
      have hn_le_X : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr (hℱ_sub n hp.1).2.1).trans (Nat.floor_le hX_pos.le)
      have hq_le : (q : ℝ) ≤ X / ((n / q : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hcast : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨hmℱ, ⟨hq_prime.pos, (Nat.le_floor_iff (by positivity)).mpr hq_le⟩, hq_prime⟩
    have hf_inj : Set.InjOn f (S₁ : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨n₁, q₁⟩
      rcases p₂ with ⟨n₂, q₂⟩
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have hq_eq : q₁ = q₂ := by
        have := congrArg Sigma.snd heq
        simpa [f] using this
      have hdiv_eq : n₁ / q₁ = n₂ / q₂ := by
        have := congrArg Sigma.fst heq
        simpa [f] using this
      subst hq_eq
      have h1 : n₁ / q₁ * q₁ = n₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₁.2)
      have h2 : n₂ / q₁ * q₁ = n₂ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₂.2)
      have hn_eq : n₁ = n₂ := by rw [← h1, ← h2, hdiv_eq]
      subst hn_eq
      rfl
    have hsum1 :
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) =
          ∑ p ∈ S₁, Real.log (p.2 : ℝ) :=
      (Finset.sum_sigma ℱ (fun n => n.primeFactors) (fun p => Real.log (p.2 : ℝ))).symm
    have hsum2 :
        ∑ p ∈ S₂, Real.log (p.2 : ℝ) =
          ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
      rw [Finset.sum_sigma]
      rfl
    have hstep_img : ∑ p ∈ S₁, Real.log (p.2 : ℝ) ≤ ∑ p ∈ S₂, Real.log (p.2 : ℝ) := by
      have himg_sub : S₁.image f ⊆ S₂ := Finset.image_subset_iff.mpr hf_maps
      calc
        ∑ p ∈ S₁, Real.log (p.2 : ℝ)
            = ∑ p ∈ S₁, Real.log ((f p).2 : ℝ) := rfl
        _ = ∑ y ∈ S₁.image f, Real.log (y.2 : ℝ) :=
          (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => Real.log (y.2 : ℝ)) hf_inj).symm
        _ ≤ ∑ y ∈ S₂, Real.log (y.2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun y hy _ => ?_
          rw [Finset.mem_sigma, Finset.mem_filter] at hy
          exact Real.log_nonneg (by exact_mod_cast hy.2.2.one_lt.le)
    calc
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ)
          ≤ ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
        rw [hsum1, ← hsum2]; exact hstep_img
      _ ≤ ∑ m ∈ ℱ, Real.log 4 * (X / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m _ =>
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
  have hgt_bound :
      (ℱ_gt.card : ℝ) ≤ 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    have hcomb := hgt_weighted.trans hreindex
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log X := by positivity
    rw [← le_div_iff₀ hhalf_pos] at hcomb
    calc
      (ℱ_gt.card : ℝ) ≤ Real.log 4 * X * (∑ m ∈ ℱ, (m : ℝ)⁻¹) / ((1 / 2 : ℝ) * Real.log X) :=
        hcomb
      _ = 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by ring
  linarith


/-- Primes from P up to X. -/
def primePool (P : Set ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P)

/-- The exceptional harmonic mass is restricted to the allowed prime pool. -/
def harmonic (Q : Finset ℕ) : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹

/-- Squarefree allowed-prime integers with at most M exceptional factors. -/
def shallow (P E : Set ℕ) (X : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ P) ∧
      (n.primeFactors.filter (· ∈ E)).card ≤ M

/-- Finite reciprocal tilt: no fixed-depth or fixed-density assumption. -/
theorem shallow_reciprocal_tilt (P E : Set ℕ) (hP : ∀ q ∈ P, q.Prime)
    (X : ℝ) (M : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ m ∈ shallow P E X M, (m : ℝ)⁻¹ ≤
      Real.exp (harmonic (primePool P X) -
        (1-t)*harmonic ((primePool P X).filter (· ∈ E))) / t^M := by
  let F := shallow P E X M
  let Q := primePool P X
  let w : ℕ → ℝ := fun q => (if q ∈ E then t else 1) * (q : ℝ)⁻¹
  have hF : ∀ n ∈ F, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    obtain ⟨hI, hsq, _, _⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hsq⟩
  have hw : ∀ q : ℕ, 0 ≤ w q := by
    intro q
    unfold w
    split_ifs <;> positivity
  have hmaps : ∀ m ∈ F, m.primeFactors ∈ Q.powerset := by
    intro m hm
    have hmF := hm
    simp only [F, shallow, Finset.mem_filter] at hm
    apply Finset.mem_powerset.mpr
    intro q hq
    have hqP := hm.2.2.1 q hq
    have hqle := Nat.le_of_dvd (show 0 < m from (hF m hmF).1)
      (Nat.dvd_of_mem_primeFactors hq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(hP q hqP).pos, hqle.trans (Finset.mem_Icc.mp hm.1).2⟩, hqP⟩
  have hinj : Set.InjOn Nat.primeFactors (F : Set ℕ) := by
    intro m hm n hn he
    rw [← Nat.prod_primeFactors_of_squarefree (hF m hm).2.2,
      ← Nat.prod_primeFactors_of_squarefree (hF n hn).2.2, he]
  have hterm : ∀ m ∈ F, ∏ q ∈ m.primeFactors, w q =
      t ^ (m.primeFactors.filter (· ∈ E)).card * (m : ℝ)⁻¹ := by
    intro m hm
    have h1 : (∏ q ∈ m.primeFactors, if q ∈ E then t else 1) =
        t ^ (m.primeFactors.filter (· ∈ E)).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    have h2 : (∏ q ∈ m.primeFactors, (q : ℝ)⁻¹) = (m : ℝ)⁻¹ := by
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (hF m hm).2.2]
    rw [show (∏ q ∈ m.primeFactors, w q) =
      ∏ q ∈ m.primeFactors, (if q ∈ E then t else 1) * (q : ℝ)⁻¹ from rfl,
      Finset.prod_mul_distrib, h1, h2]
  have htilt : t^M * ∑ m ∈ F, (m : ℝ)⁻¹ ≤
      ∑ m ∈ F, ∏ q ∈ m.primeFactors, w q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [hterm m hm]
    have hdepth := (Finset.mem_filter.mp hm).2.2.2
    have hpow : t^M ≤ t^(m.primeFactors.filter (· ∈ E)).card := by
      have hrest : t^(M-(m.primeFactors.filter (· ∈ E)).card) ≤ 1 :=
        pow_le_one₀ ht0.le ht1
      calc
        _ = t^(m.primeFactors.filter (· ∈ E)).card *
            t^(M-(m.primeFactors.filter (· ∈ E)).card) := by
          rw [← pow_add, Nat.add_sub_of_le hdepth]
        _ ≤ t^(m.primeFactors.filter (· ∈ E)).card * 1 :=
          mul_le_mul_of_nonneg_left hrest (by positivity)
        _ = _ := mul_one _
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum : ∑ q ∈ Q, w q = harmonic Q -
      (1-t)*harmonic (Q.filter (· ∈ E)) := by
    unfold harmonic
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : q ∈ E
    · simp [w, h]; ring
    · simp [w, h]
  have htotal : t^M * ∑ m ∈ F, (m : ℝ)⁻¹ ≤
      Real.exp (harmonic Q - (1-t)*harmonic (Q.filter (· ∈ E))) := by
    calc
      _ ≤ ∑ m ∈ F, ∏ q ∈ m.primeFactors, w q := htilt
      _ = ∑ A ∈ F.image Nat.primeFactors, ∏ q ∈ A, w q :=
        (Finset.sum_image (f := fun A : Finset ℕ => ∏ q ∈ A, w q) hinj).symm
      _ ≤ ∑ A ∈ Q.powerset, ∏ q ∈ A, w q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun A _ _ => Finset.prod_nonneg (fun q _ => hw q)
      _ = ∏ q ∈ Q, (1+w q) := (Finset.prod_one_add Q).symm
      _ ≤ Real.exp (∑ q ∈ Q, w q) :=
        Real.prod_one_add_le_exp_sum Q hw
      _ = _ := by rw [hsum]
  apply (le_div_iff₀ (pow_pos ht0 _)).mpr
  simpa [F, Q, mul_comm] using htotal

/-- Uniform finite cardinality tariff. The depth cutoff M and tilt t may
depend on the scale. Only the global family is divisor-closed. -/
theorem shallow_card_tilt (P E : Set ℕ) (hP : ∀ q ∈ P, q.Prime)
    (X : ℝ) (hX : 4 ≤ X) (M : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ( (shallow P E X M).card : ℝ) ≤ Real.sqrt X +
      2 * Real.log 4 * (X / Real.log X) *
        (Real.exp (harmonic (primePool P X) -
          (1-t)*harmonic ((primePool P X).filter (· ∈ E))) / t^M) := by
  let F := shallow P E X M
  have hF : ∀ n ∈ F, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    obtain ⟨hI, hsq, _, _⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hsq⟩
  have hhered : ∀ n ∈ F, ∀ q ∈ n.primeFactors, n/q ∈ F := by
    intro n hn q hq
    simp only [F, shallow, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hdd := Nat.div_dvd_of_dvd hqd
    have hnpos : 0 < n := by omega
    have hdivpos : 0 < n/q :=
      Nat.div_pos (Nat.le_of_dvd hnpos hqd) (Nat.prime_of_mem_primeFactors hq).pos
    have hsub : (n/q).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hdd hnpos.ne'
    exact ⟨⟨hdivpos, (Nat.div_le_self n q).trans hn.1.2⟩,
      hn.2.1.squarefree_of_dvd hdd,
      fun r hr => hn.2.2.1 r (hsub hr),
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hn.2.2.2⟩
  have h := card_hereditary_sqf_le hX F hF hhered
  have hrec := shallow_reciprocal_tilt P E hP X M t ht0 ht1
  apply h.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left hrec (by
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have hX0 : 0 ≤ X := by linarith
    positivity)

/-- The tilt is an actual penalty when the allowed depth is zero and the
exceptional mass is positive. -/
example (H : ℝ) (hH : 0 < H) :
    Real.exp (-(1-(1/2 : ℝ))*H) < 1 := by
  calc
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Mangoldt divisor mirror: a hereditary family need not be squarefree. -/
theorem card_hereditary_le
    {X : ℝ} (hX : 4 ≤ X) (ℱ : Finset ℕ)
    (hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊)
    (hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.divisors, n / q ∈ ℱ) :
    (ℱ.card : ℝ) ≤
      Real.sqrt X + 2 * (Real.log 4 + 4) * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let ℱ_le := ℱ.filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt X)
  let ℱ_gt := ℱ.filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt X)
  have hcard_split : (ℱ.card : ℝ) = (ℱ_le.card : ℝ) + (ℱ_gt.card : ℝ) := by
    have hcard_nat : ℱ_le.card + ℱ_gt.card = ℱ.card := by
      have hunion : ℱ_le ∪ ℱ_gt = ℱ := by
        ext n
        by_cases h : (n : ℝ) ≤ Real.sqrt X
        · simp [ℱ_le, ℱ_gt, h]
        · simp [ℱ_le, ℱ_gt, h, not_le.mp h]
      have hdisj : Disjoint ℱ_le ℱ_gt := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard_nat.symm
  have hle_bound : (ℱ_le.card : ℝ) ≤ Real.sqrt X := by
    have hsub : ℱ_le ⊆ Finset.Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro n hn
      have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
      have hnsq : (n : ℝ) ≤ Real.sqrt X := (Finset.mem_filter.mp hn).2
      refine Finset.mem_Icc.mpr ⟨(hℱ_sub n hnℱ).1, ?_⟩
      exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr hnsq
    calc
      (ℱ_le.card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.sqrt X⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊Real.sqrt X⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hgt_weighted :
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X) ≤
        ∑ n ∈ ℱ, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q := by
    calc
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X)
          = ∑ _n ∈ ℱ_gt, ((1 / 2 : ℝ) * Real.log X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ ℱ_gt, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hngt : Real.sqrt X < (n : ℝ) := not_le.mp (Finset.mem_filter.mp hn).2
        have hlog_eq : Real.log (n : ℝ) = ∑ q ∈ n.divisors,
            ArithmeticFunction.vonMangoldt q := ArithmeticFunction.vonMangoldt_sum.symm
        have hhalf_log : (1 / 2 : ℝ) * Real.log X = Real.log (Real.sqrt X) := by
          rw [Real.log_sqrt hX_pos.le]; ring
        rw [← hlog_eq, hhalf_log]
        exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hngt.le
      _ ≤ ∑ n ∈ ℱ, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hreindex :
      ∑ n ∈ ℱ, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q ≤
        (Real.log 4 + 4) * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    let S₁ : Finset (Σ _ : ℕ, ℕ) := ℱ.sigma (fun n => n.divisors)
    let S₂ : Finset (Σ _ : ℕ, ℕ) :=
      ℱ.sigma (fun m => Finset.Ioc 0 ⌊X / (m : ℝ)⌋₊)
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hf_maps : ∀ p ∈ S₁, f p ∈ S₂ := by
      intro p hp
      rcases p with ⟨n, q⟩
      rw [Finset.mem_sigma] at hp
      have hq_pos : 0 < q := Nat.pos_of_mem_divisors hp.2
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_divisors hp.2
      have hmℱ : n / q ∈ ℱ := hℱ_hered n hp.1 q hp.2
      have hm_pos : (0 : ℝ) < ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n / q by have := (hℱ_sub (n / q) hmℱ).1; omega)
      have hmul_eq : (n / q) * q = n := Nat.div_mul_cancel hq_dvd
      have hn_le_X : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr (hℱ_sub n hp.1).2).trans (Nat.floor_le hX_pos.le)
      have hq_le : (q : ℝ) ≤ X / ((n / q : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hcast : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      rw [Finset.mem_sigma, Finset.mem_Ioc]
      exact ⟨hmℱ, hq_pos, (Nat.le_floor_iff (by positivity)).mpr hq_le⟩
    have hf_inj : Set.InjOn f (S₁ : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨n₁, q₁⟩
      rcases p₂ with ⟨n₂, q₂⟩
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have hq_eq : q₁ = q₂ := by
        have := congrArg Sigma.snd heq
        simpa [f] using this
      have hdiv_eq : n₁ / q₁ = n₂ / q₂ := by
        have := congrArg Sigma.fst heq
        simpa [f] using this
      subst hq_eq
      have h1 : n₁ / q₁ * q₁ = n₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hp₁.2)
      have h2 : n₂ / q₁ * q₁ = n₂ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hp₂.2)
      have hn_eq : n₁ = n₂ := by rw [← h1, ← h2, hdiv_eq]
      subst hn_eq
      rfl
    have hsum1 :
        ∑ n ∈ ℱ, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q =
          ∑ p ∈ S₁, ArithmeticFunction.vonMangoldt p.2 :=
      (Finset.sum_sigma ℱ (fun n => n.divisors) (fun p => ArithmeticFunction.vonMangoldt p.2)).symm
    have hsum2 :
        ∑ p ∈ S₂, ArithmeticFunction.vonMangoldt p.2 =
          ∑ m ∈ ℱ, Chebyshev.psi (X / (m : ℝ)) := by
      rw [Finset.sum_sigma]
      rfl
    have hstep_img : ∑ p ∈ S₁, ArithmeticFunction.vonMangoldt p.2 ≤ ∑ p ∈ S₂, ArithmeticFunction.vonMangoldt p.2 := by
      have himg_sub : S₁.image f ⊆ S₂ := Finset.image_subset_iff.mpr hf_maps
      calc
        ∑ p ∈ S₁, ArithmeticFunction.vonMangoldt p.2
            = ∑ p ∈ S₁, ArithmeticFunction.vonMangoldt (f p).2 := rfl
        _ = ∑ y ∈ S₁.image f, ArithmeticFunction.vonMangoldt y.2 :=
          (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => ArithmeticFunction.vonMangoldt y.2) hf_inj).symm
        _ ≤ ∑ y ∈ S₂, ArithmeticFunction.vonMangoldt y.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => ?_
          exact ArithmeticFunction.vonMangoldt_nonneg
    calc
      ∑ n ∈ ℱ, ∑ q ∈ n.divisors, ArithmeticFunction.vonMangoldt q
          ≤ ∑ m ∈ ℱ, Chebyshev.psi (X / (m : ℝ)) := by
        rw [hsum1, ← hsum2]; exact hstep_img
      _ ≤ ∑ m ∈ ℱ, (Real.log 4 + 4) * (X / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m _ =>
          Chebyshev.psi_le_const_mul_self (by positivity)
      _ = (Real.log 4 + 4) * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
  have hgt_bound :
      (ℱ_gt.card : ℝ) ≤ 2 * (Real.log 4 + 4) * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    have hcomb := hgt_weighted.trans hreindex
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log X := by positivity
    rw [← le_div_iff₀ hhalf_pos] at hcomb
    calc
      (ℱ_gt.card : ℝ) ≤ (Real.log 4 + 4) * X * (∑ m ∈ ℱ, (m : ℝ)⁻¹) / ((1 / 2 : ℝ) * Real.log X) :=
        hcomb
      _ = 2 * (Real.log 4 + 4) * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by ring
  linarith



/-- Integers with arbitrary powers, constrained only by their distinct prime factors. -/
def shallowAll (P E : Set ℕ) (X : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    (∀ q ∈ n.primeFactors, q ∈ P) ∧
      (n.primeFactors.filter (· ∈ E)).card ≤ M

private theorem squareReciprocalAux (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), ((i+1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
      2 - (((N+1 : ℕ) : ℝ)⁻¹) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : (((N+2 : ℕ) : ℝ)⁻¹)^2 ≤
        (((N+1 : ℕ) : ℝ)⁻¹) - (((N+2 : ℕ) : ℝ)⁻¹) := by
      push_cast
      have h1 : 0 < (N : ℝ) + 1 := by positivity
      have h2 : 0 < (N : ℝ) + 2 := by positivity
      field_simp [h1.ne', h2.ne']
      nlinarith
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ih ⊢ hstep
    rw [show (N : ℝ)+1+1 = (N : ℝ)+2 by ring]
    linarith

/-- The reciprocal-square tariff costs at most two, uniformly in the cutoff. -/
theorem squareReciprocal_le_two (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i+1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 2 := by
  rcases N with _ | N
  · simp
  · exact (squareReciprocalAux N).trans (sub_le_self _ (by positivity))

/-- Squarefree decomposition suffices to control arbitrary prime powers,
without charging the exceptional primes over and over. -/
theorem shallowAll_reciprocal_le (P E : Set ℕ) (X : ℝ) (M : ℕ) :
    ∑ n ∈ shallowAll P E X M, (n : ℝ)⁻¹ ≤
      2 * ∑ a ∈ shallow P E X M, (a : ℝ)⁻¹ := by
  let F := shallowAll P E X M
  have hdecomp : ∀ n : ℕ, ∃ a b : ℕ, n ∈ F →
      0 < a ∧ 0 < b ∧ b^2*a = n ∧ Squarefree a := by
    intro n
    by_cases hn : n ∈ F
    · have hpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hpos
      exact ⟨a,b,fun _ => ⟨ha,hb,he,hs⟩⟩
    · exact ⟨0,0,fun h => False.elim (hn h)⟩
  choose a b hab using hdecomp
  let G := shallow P E X M ×ˢ Finset.range ⌊X⌋₊
  let f : ℕ → ℕ × ℕ := fun n => (a n,b n - 1)
  have hmaps : ∀ n ∈ F, f n ∈ G := by
    intro n hn
    have h := hab n hn
    have hFn := Finset.mem_filter.mp hn
    have hI := Finset.mem_Icc.mp hFn.1
    have hpos : 0 < n := hI.1
    have had : a n ∣ n := ⟨b n ^ 2, by calc
      n = b n ^ 2 * a n := h.2.2.1.symm
      _ = _ := by ring⟩
    have hbd : b n ∣ n := ⟨b n * a n, by calc
      n = b n ^ 2 * a n := h.2.2.1.symm
      _ = _ := by ring⟩
    have hsub : (a n).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono had hpos.ne'
    have haX := (Nat.le_of_dvd hpos had).trans hI.2
    have hbX := (Nat.le_of_dvd hpos hbd).trans hI.2
    change (a n,b n - 1) ∈ shallow P E X M ×ˢ Finset.range ⌊X⌋₊
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1,haX⟩,
      h.2.2.2, fun q hq => hFn.2.1 q (hsub hq),
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hFn.2.2⟩, ?_⟩
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn f (F : Set ℕ) := by
    intro n hn m hm he
    have h1 := hab n hn
    have h2 := hab m hm
    have hae : a n = a m := congrArg Prod.fst he
    have hbe : b n - 1 = b m - 1 := congrArg Prod.snd he
    have hbe' : b n = b m := by omega
    calc
      n = b n ^ 2 * a n := h1.2.2.1.symm
      _ = b m ^ 2 * a m := by rw [hae,hbe']
      _ = m := h2.2.2.1
  let w : ℕ × ℕ → ℝ := fun z => (z.1 : ℝ)⁻¹ * ((z.2+1 : ℕ) : ℝ)⁻¹ ^ 2
  have hterm : ∀ n ∈ F, (n : ℝ)⁻¹ = w (f n) := by
    intro n hn
    have h := hab n hn
    have hx : (n : ℝ) = (b n : ℝ)^2*(a n : ℝ) := by exact_mod_cast h.2.2.1.symm
    have hb : 1 ≤ b n := h.2.1
    change (n : ℝ)⁻¹ = (a n : ℝ)⁻¹ * ((b n-1+1 : ℕ) : ℝ)⁻¹ ^ 2
    rw [Nat.sub_add_cancel hb, hx]
    simp [mul_inv_rev, inv_pow, mul_comm]
  calc
    ∑ n ∈ F, (n : ℝ)⁻¹ = ∑ n ∈ F, w (f n) := Finset.sum_congr rfl hterm
    _ = ∑ y ∈ F.image f, w y := (Finset.sum_image (f := w) hinj).symm
    _ ≤ ∑ y ∈ G, w y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      intro y _ _
      dsimp [w]
      positivity
    _ = (∑ a ∈ shallow P E X M, (a : ℝ)⁻¹) *
        ∑ i ∈ Finset.range ⌊X⌋₊, ((i+1 : ℕ) : ℝ)⁻¹ ^ 2 := by
      simp only [G,Finset.sum_product,w]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ ≤ (∑ a ∈ shallow P E X M, (a : ℝ)⁻¹) * 2 :=
      mul_le_mul_of_nonneg_left (squareReciprocal_le_two _) (by positivity)
    _ = _ := mul_comm _ _

/-- Variable-depth bound on all integers, without a squarefree premise. -/
theorem shallowAll_card_tilt (P E : Set ℕ) (hP : ∀ q ∈ P, q.Prime)
    {X : ℝ} (hX : 4 ≤ X) (M : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((shallowAll P E X M).card : ℝ) ≤
      Real.sqrt X + 4 * (Real.log 4 + 4) * (X / Real.log X) *
        (Real.exp (harmonic (primePool P X) -
          (1-t)*harmonic ((primePool P X).filter (· ∈ E))) / t^M) := by
  let F := shallowAll P E X M
  have hF : ∀ n ∈ F, 1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hhered : ∀ n ∈ F, ∀ q ∈ n.divisors, n/q ∈ F := by
    intro n hn q hq
    simp only [F, shallowAll, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hqd := Nat.dvd_of_mem_divisors hq
    have hdd := Nat.div_dvd_of_dvd hqd
    have hnpos : 0 < n := hn.1.1
    have hdivpos : 0 < n/q :=
      Nat.div_pos (Nat.le_of_dvd hnpos hqd) (Nat.pos_of_mem_divisors hq)
    have hsub : (n/q).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hdd hnpos.ne'
    exact ⟨⟨hdivpos, (Nat.div_le_self n q).trans hn.1.2⟩,
      fun r hr => hn.2.1 r (hsub hr),
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hn.2.2⟩
  have h := card_hereditary_le hX F hF hhered
  have hrec := shallowAll_reciprocal_le P E X M
  have hsq := shallow_reciprocal_tilt P E hP X M t ht0 ht1
  have hrec' := hrec.trans (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2))
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hc : 0 ≤ 2 * (Real.log 4 + 4) * (X / Real.log X) := by positivity
  refine h.trans ?_
  calc
    _ ≤ Real.sqrt X + (2 * (Real.log 4 + 4) * (X / Real.log X)) *
          (2 * (Real.exp (harmonic (primePool P X) -
            (1-t)*harmonic ((primePool P X).filter (· ∈ E))) / t^M)) := by
      apply add_le_add le_rfl
      convert mul_le_mul_of_nonneg_left hrec' hc using 1
    _ = _ := by ring

end SvyableDepthTariff

#print axioms SvyableDepthTariff.card_hereditary_sqf_le
#print axioms SvyableDepthTariff.shallow_reciprocal_tilt
#print axioms SvyableDepthTariff.shallow_card_tilt

#print axioms SvyableDepthTariff.card_hereditary_le

#print axioms SvyableDepthTariff.squareReciprocal_le_two
#print axioms SvyableDepthTariff.shallowAll_reciprocal_le
#print axioms SvyableDepthTariff.shallowAll_card_tilt
