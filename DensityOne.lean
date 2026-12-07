module
public import Mathlib
public import Finite

@[expose] public section

/-! # Erdős 460, Theorem B (density-one divergence), conditional Lean skeleton

This file formalizes the transfer step `<1>5` of the written note
`review/almost-all/ALMOST-ALL.md` (branch `review/lamport-audit-pr3-v2`):
periodic minorants with diverging period means and bounded period variances
force the low set `{n : S n ≤ T}` to have natural density zero.

The two analytic inputs are **explicit hypotheses**, not proved here:

* `hMean` : the period mean of the truncated rough sum diverges.  In the
  written note this is the CRT mean formula `E R_D = ∑_{d ≤ D} V(d)/d`
  together with the Mertens lower bound `V(d) ≫ 1/log d` (gap B1).  The CRT
  mean formula (`periodMean_roughTrunc`) and the divergence of `∑ 1/(d log d)`
  are now proved; `theoremB_of_mertens_var` replaces `hMean` by the
  Mertens-type lower bound `MertensLower`, which stays a hypothesis.
* `hVar` : the period variances are uniformly bounded (Theorem A of the note,
  gaps A1, A2, A4; only the Abel lemma and local identities are compiled).

Status: conditional.  This is not a proof of Theorem B and not a solution of
Erdős 460.  The result is known (Li, arXiv:2606.17955). -/

open scoped BigOperators Topology
open Filter

namespace Erdos460.DensityOne

/-- Mean of `f` over one period `range P`. -/
noncomputable def periodMean (f : ℕ → ℝ) (P : ℕ) : ℝ :=
  (∑ r ∈ Finset.range P, f r) / P

/-- Variance of `f` over one period `range P`. -/
noncomputable def periodVar (f : ℕ → ℝ) (P : ℕ) : ℝ :=
  (∑ r ∈ Finset.range P, (f r - periodMean f P) ^ 2) / P

/-- Number of `n < N` with `f n ≤ T`. -/
noncomputable def lowCount (f : ℕ → ℝ) (T : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ f n ≤ T).card

theorem periodVar_nonneg (f : ℕ → ℝ) (P : ℕ) : 0 ≤ periodVar f P :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Finite Chebyshev inequality over one period. -/
theorem lowCount_period_mul_le {f : ℕ → ℝ} {P : ℕ} (hP : 0 < P) {T : ℝ}
    (hT : T < periodMean f P) :
    (lowCount f T P : ℝ) * (periodMean f P - T) ^ 2 ≤ P * periodVar f P := by
  classical
  set μ := periodMean f P
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hrhs : (P : ℝ) * periodVar f P = ∑ r ∈ Finset.range P, (f r - μ) ^ 2 := by
    unfold periodVar; field_simp; rfl
  rw [hrhs, lowCount, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _r ∈ (Finset.range P).filter (fun n ↦ f n ≤ T), (μ - T) ^ 2
      ≤ ∑ r ∈ (Finset.range P).filter (fun n ↦ f n ≤ T), (f r - μ) ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have hr' : f r ≤ T := (Finset.mem_filter.mp hr).2
        have h1 : 0 ≤ μ - T := by linarith
        have h2 : μ - T ≤ μ - f r := by linarith
        calc (μ - T) ^ 2 ≤ (μ - f r) ^ 2 := pow_le_pow_left₀ h1 h2 2
          _ = (f r - μ) ^ 2 := by ring
    _ ≤ ∑ r ∈ Finset.range P, (f r - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ sq_nonneg _)

theorem lowCount_mono (f : ℕ → ℝ) (T : ℝ) {M N : ℕ} (h : M ≤ N) :
    lowCount f T M ≤ lowCount f T N := by
  unfold lowCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

theorem lowCount_le (f : ℕ → ℝ) (T : ℝ) (N : ℕ) : lowCount f T N ≤ N := by
  unfold lowCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le

/-- Counting over `k` complete periods. -/
theorem lowCount_mul_period {f : ℕ → ℝ} {P : ℕ} (hper : Function.Periodic f P)
    (T : ℝ) (k : ℕ) : lowCount f T (k * P) = k * lowCount f T P := by
  classical
  induction k with
  | zero => simp [lowCount]
  | succ k ih =>
    have hsplit : (k + 1) * P = k * P + P := by ring
    simp only [lowCount, Finset.card_filter] at ih ⊢
    rw [hsplit, Finset.sum_range_add, ih, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    have : f (k * P + x) = f x := by
      have := (hper.nat_mul k) x
      simpa [add_comm] using this
    rw [this]

/-- Uniform low-count bound for a periodic function. -/
theorem lowCount_le_of_periodic {f : ℕ → ℝ} {P : ℕ} (hP : 0 < P)
    (hper : Function.Periodic f P) {T : ℝ} (hT : T < periodMean f P) (N : ℕ) :
    (lowCount f T N : ℝ) ≤ N * periodVar f P / (periodMean f P - T) ^ 2 + P := by
  set c := lowCount f T P
  set q := N / P
  have hq : N ≤ (q + 1) * P := by
    have h := Nat.lt_div_mul_add (a := N) hP
    show N ≤ (N / P + 1) * P
    rw [add_mul, one_mul]; exact h.le
  have h1 : lowCount f T N ≤ (q + 1) * c := by
    rw [← lowCount_mul_period hper]; exact lowCount_mono f T hq
  have hc : (c : ℝ) * (periodMean f P - T) ^ 2 ≤ P * periodVar f P :=
    lowCount_period_mul_le hP hT
  have hcP : (c : ℝ) ≤ P := by exact_mod_cast lowCount_le f T P
  have hd : 0 < (periodMean f P - T) ^ 2 := by
    have : 0 < periodMean f P - T := by linarith
    positivity
  have hqP : (q : ℝ) * P ≤ N := by exact_mod_cast Nat.div_mul_le_self N P
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hqc : (q : ℝ) * c ≤ N * periodVar f P / (periodMean f P - T) ^ 2 := by
    rw [le_div_iff₀ hd]
    have hv := periodVar_nonneg f P
    calc (q : ℝ) * c * (periodMean f P - T) ^ 2 = q * (c * (periodMean f P - T) ^ 2) := by ring
      _ ≤ q * (P * periodVar f P) := by gcongr
      _ = (q * P) * periodVar f P := by ring
      _ ≤ N * periodVar f P := by gcongr
  have h1' : (lowCount f T N : ℝ) ≤ ((q : ℝ) + 1) * c := by exact_mod_cast h1
  nlinarith

/-- Abstract transfer (`<1>5` of the note): periodic minorants with diverging
period means and uniformly bounded period variances give density zero for
every low set. -/
theorem density_zero_of_periodic_minorants (S : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (P n₀ : ℕ → ℕ)
    (hP : ∀ D, 0 < P D) (hper : ∀ D, Function.Periodic (f D) (P D))
    (hmin : ∀ D n, n₀ D ≤ n → f D n ≤ S n)
    (hMean : Tendsto (fun D ↦ periodMean (f D) (P D)) atTop atTop)
    (hVar : ∃ K, ∀ D, periodVar (f D) (P D) ≤ K) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ (lowCount S T N : ℝ) / N) atTop (𝓝 0) := by
  classical
  obtain ⟨K, hK⟩ := hVar
  set K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 2 * K₀ / ε + 1
  have hKe : 0 ≤ 2 * K₀ / ε := by positivity
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨D, hD⟩ := (hMean.eventually (eventually_ge_atTop (T + M))).exists
  set μ := periodMean (f D) (P D)
  have hμ : T < μ := by linarith
  have hd : M ^ 2 ≤ (μ - T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hKM : K₀ / M ^ 2 ≤ ε / 2 := by
    have hMpos : 0 < M := by linarith
    rw [div_le_iff₀ (by positivity)]
    have : 2 * K₀ ≤ ε * M := by
      have : ε * M = 2 * K₀ + ε := by
        simp only [M]; field_simp
      linarith
    nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * ((n₀ D : ℝ) + P D) / ε)
  refine ⟨N₁ + 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsub : (Finset.range N).filter (fun n ↦ S n ≤ T) ⊆
      Finset.range (n₀ D) ∪ (Finset.range N).filter (fun n ↦ f D n ≤ T) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases h : n < n₀ D
    · exact Or.inl h
    · exact Or.inr ⟨hn.1, (hmin D n (by omega)).trans hn.2⟩
  have hcount : (lowCount S T N : ℝ) ≤ n₀ D + lowCount (f D) T N := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hper' := lowCount_le_of_periodic (hP D) (hper D) hμ N
  have hv : periodVar (f D) (P D) ≤ K₀ := (hK D).trans (le_max_left _ _)
  have hvar : (N : ℝ) * periodVar (f D) (P D) / (μ - T) ^ 2 ≤ N * (ε / 2) := by
    have hμT : 0 < μ - T := by linarith
    have hdpos : 0 < (μ - T) ^ 2 := by positivity
    rw [div_le_iff₀ hdpos]
    have hMpos : 0 < M ^ 2 := by positivity
    have h3 : K₀ ≤ ε / 2 * M ^ 2 := by rwa [div_le_iff₀ hMpos] at hKM
    have h4 : periodVar (f D) (P D) ≤ ε / 2 * (μ - T) ^ 2 :=
      hv.trans (h3.trans (by gcongr))
    have hN0 : (0 : ℝ) ≤ N := hNpos.le
    calc (N : ℝ) * periodVar (f D) (P D) ≤ N * (ε / 2 * (μ - T) ^ 2) := by gcongr
      _ = N * (ε / 2) * (μ - T) ^ 2 := by ring
  have hsmall : ((n₀ D : ℝ) + P D) < N * (ε / 2) := by
    have hN1 : (N₁ : ℝ) < N := by exact_mod_cast (show N₁ < N by omega)
    have := (div_lt_iff₀ hε).mp (hN₁.trans hN1)
    linarith
  have hnonneg : (0 : ℝ) ≤ (lowCount S T N : ℝ) / N := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hNpos]
  linarith

/-! ## The truncated rough sum `R_D` -/

/-- `I_a(n)` in residue form: `n - a` (as an integer) has no prime factor `p ≤ a`. -/
def RoughOffset (a n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ a → ¬ (p : ℤ) ∣ (n : ℤ) - a

open Classical in
/-- The truncated rough sum `R_D(n) = ∑_{1 ≤ a ≤ D} I_a(n) / a`. -/
noncomputable def roughTrunc (D n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 D, if RoughOffset a n then 1 / (a : ℝ) else 0

theorem roughOffset_add_primorial {a D n : ℕ} (ha : a ≤ D) :
    RoughOffset a (n + primorial D) ↔ RoughOffset a n := by
  unfold RoughOffset
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun hpa ↦ ?_
  have hdvd : (p : ℤ) ∣ (primorial D : ℕ) :=
    Int.natCast_dvd_natCast.mpr ((Nat.Prime.dvd_primorial_iff hp).mpr (hpa.trans ha))
  have he : ((n + primorial D : ℕ) : ℤ) - a = ((n : ℤ) - a) + (primorial D : ℕ) := by
    push_cast; ring
  rw [he]
  exact not_congr (dvd_add_left hdvd)

/-- `R_D` is periodic with period `D#` (the primorial). -/
theorem roughTrunc_periodic (D : ℕ) : Function.Periodic (roughTrunc D) (primorial D) := by
  classical
  intro n
  unfold roughTrunc
  apply Finset.sum_congr rfl
  intro a ha
  have haD : a ≤ D := (Finset.mem_Icc.mp ha).2
  exact if_congr (roughOffset_add_primorial haD) rfl rfl

/-- For `n > a`, the residue form agrees with the `Rough` predicate of `Finite.lean`. -/
theorem rough_of_roughOffset {a n : ℕ} (han : a < n) (h : RoughOffset a n) :
    Rough (n - a) (n - (n - a)) := by
  have he : n - (n - a) = a := by omega
  rw [he]
  right
  intro p hp hpd
  by_contra hle
  apply h p hp (not_lt.mp hle)
  have : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by push_cast [han.le]; ring
  rw [← this]
  exact Int.natCast_dvd_natCast.mpr hpd

/-- `R_D(n)` is a lower bound for the full truncated sum of any greedy set, once `n > D`
(forced rough offsets, `rough_forced`). -/
theorem roughTrunc_le_weight {b : Bool} {D n : ℕ} {A : Finset ℕ} (hG : Greedy b n A)
    (hDn : D < n) : roughTrunc D n ≤ weight n A := by
  classical
  unfold roughTrunc weight
  rw [← Finset.sum_filter]
  set F := (Finset.Icc 1 D).filter fun a ↦ RoughOffset a n
  have hinj : Set.InjOn (fun a ↦ n - a) (F : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    simp only at hxy
    omega
  have himg : ∑ a ∈ F, 1 / (a : ℝ) = ∑ m ∈ F.image (fun a ↦ n - a), 1 / ((n - m : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    congr 2
    omega
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    have haF := Finset.mem_filter.mp ha
    have ha1 := Finset.mem_Icc.mp haF.1
    apply rough_forced hG
    simp only [roughSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, rough_of_roughOffset (by omega) haF.2⟩
  · intro _ _ _
    positivity

/-- **Theorem B, conditional form.**  Let `A n` be a greedy set for `n` in either
convention `b`.  Assume

* `hMean` : the period mean of `R_D` over `D#` tends to infinity (the CRT mean
  formula plus Mertens' lower bound `V(d) ≫ 1/log d`; not proved here), and
* `hVar` : the period variances of `R_D` are uniformly bounded (Theorem A of the
  note; not proved here).

Then for every real `T`, the set `{n : weight n (A n) ≤ T}` has natural density zero. -/
theorem theoremB_of_mean_var (b : Bool) (A : ℕ → Finset ℕ) (hA : ∀ n, Greedy b n (A n))
    (hMean : Tendsto (fun D ↦ periodMean (roughTrunc D) (primorial D)) atTop atTop)
    (hVar : ∃ K, ∀ D, periodVar (roughTrunc D) (primorial D) ≤ K) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ (lowCount (fun n ↦ weight n (A n)) T N : ℝ) / N) atTop (𝓝 0) :=
  density_zero_of_periodic_minorants (fun n ↦ weight n (A n)) roughTrunc primorial
    (fun D ↦ D + 1) primorial_pos roughTrunc_periodic
    (fun D n hn ↦ roughTrunc_le_weight (hA n) (by omega)) hMean hVar T

/-! ## The CRT mean formula (gap B1, counting part)

For `a ≤ D`, exactly `(D# / a#) · φ(a#)` residues `r < D#` satisfy `RoughOffset a r`.
Hence the period mean of `R_D` is `∑_{1 ≤ a ≤ D} (φ(a#)/a#)/a`, where
`φ(a#)/a# = ∏_{p ≤ a} (1 - 1/p)`.  This is proved below without hypotheses. -/

section MeanFormula

open Finset

/-- `RoughOffset a r` is coprimality of `a#` with a nonnegative shift of `r - a`. -/
theorem roughOffset_iff_coprime (a r : ℕ) :
    RoughOffset a r ↔ Nat.Coprime (primorial a) (r + (a * primorial a - a)) := by
  have hle : a ≤ a * primorial a := Nat.le_mul_of_pos_right a (primorial_pos a)
  have hcast : ((r + (a * primorial a - a) : ℕ) : ℤ) =
      ((r : ℤ) - a) + ((a * primorial a : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hle]; ring
  have key : ∀ p : ℕ, p.Prime → p ≤ a →
      ((p : ℤ) ∣ (r : ℤ) - a ↔ p ∣ r + (a * primorial a - a)) := by
    intro p hp hpa
    have hdvd : (p : ℤ) ∣ ((a * primorial a : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr
        (Dvd.dvd.mul_left ((Nat.Prime.dvd_primorial_iff hp).mpr hpa) a)
    rw [← Int.natCast_dvd_natCast, hcast]
    exact (dvd_add_left hdvd).symm
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpa hpr
    exact h p hp ((Nat.Prime.dvd_primorial_iff hp).mp hpa)
      ((key p hp ((Nat.Prime.dvd_primorial_iff hp).mp hpa)).mpr hpr)
  · intro h p hp hpa hpr
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, (Nat.Prime.dvd_primorial_iff hp).mpr hpa, (key p hp hpa).mp hpr⟩ h

/-- Counting a periodic predicate over `k` complete periods. -/
theorem card_filter_range_mul_of_periodic (p : ℕ → Prop) [DecidablePred p] {q : ℕ}
    (hp : Function.Periodic p q) (k : ℕ) :
    #{r ∈ range (k * q) | p r} = k * q.count p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, range_eq_Ico,
      ← Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ← range_eq_Ico, ih, Nat.filter_Ico_card_eq_of_periodic _ _ p hp]
    ring

/-- A shifted coprimality count over one period is Euler's totient. -/
theorem count_coprime_shift (q c : ℕ) :
    q.count (fun r ↦ Nat.Coprime q (r + c)) = Nat.totient q := by
  rw [Nat.count_eq_card_filter_range, ← Nat.filter_coprime_Ico_eq_totient q c]
  apply Finset.card_nbij' (· + c) (· - c)
  · intro r hr
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_Ico] at hr ⊢
    exact ⟨⟨by omega, by omega⟩, hr.2⟩
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_Ico] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hx.1.1]; exact hx.2
  · intro r _; simp
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx
    simp only; omega

open Classical in
/-- **Single-residue CRT count.** For `a ≤ D`, the number of `r < D#` with
`RoughOffset a r` is `(D# / a#) · φ(a#)`. -/
theorem card_roughOffset {a D : ℕ} (ha : a ≤ D) :
    #{r ∈ range (primorial D) | RoughOffset a r} =
      (primorial D / primorial a) * Nat.totient (primorial a) := by
  classical
  obtain ⟨k, hk⟩ := primorial_dvd_primorial ha
  have hk' : primorial D / primorial a = k := by
    rw [hk, Nat.mul_div_cancel_left _ (primorial_pos a)]
  have hper : Function.Periodic (RoughOffset a) (primorial a) :=
    fun n ↦ propext (roughOffset_add_primorial le_rfl)
  rw [hk', hk, mul_comm (primorial a) k, card_filter_range_mul_of_periodic _ hper k,
    ← count_coprime_shift (primorial a) (a * primorial a - a)]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext r
  simp only [mem_filter, roughOffset_iff_coprime]

/-- `φ(a#)/a#` is the Euler product `∏_{p ∣ a#} (1 - 1/p)`; the prime factors of `a#`
are the primes `≤ a` (`Nat.primeFactors_primorial`). -/
theorem totient_primorial_div (a : ℕ) :
    (Nat.totient (primorial a) : ℝ) / primorial a =
      ∏ p ∈ (primorial a).primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial a))
  push_cast at h
  rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast primorial_ne_zero a)]

/-- **CRT mean formula.** The period mean of `R_D` is `∑_{1 ≤ a ≤ D} (φ(a#)/a#)/a`. -/
theorem periodMean_roughTrunc (D : ℕ) :
    periodMean (roughTrunc D) (primorial D) =
      ∑ a ∈ Icc 1 D, ((Nat.totient (primorial a) : ℝ) / primorial a) / a := by
  classical
  unfold periodMean roughTrunc
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have haD := (mem_Icc.mp ha).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_roughOffset haD]
  obtain ⟨k, hk⟩ := primorial_dvd_primorial haD
  have hk' : primorial D / primorial a = k := by
    rw [hk, Nat.mul_div_cancel_left _ (primorial_pos a)]
  rw [hk', hk]
  have hPa : (primorial a : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero a
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < primorial a * k := hk ▸ primorial_pos D
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  push_cast
  field_simp

end MeanFormula

/-! ## From a Mertens-type lower bound to `hMean` -/

section Mertens

open Finset

/-- A Mertens-type lower bound `∏_{p ≤ a} (1 - 1/p) ≥ c / log a` for `a ≥ 2`, stated with
`φ(a#)/a#` (equal to the Euler product by `totient_primorial_div`).  It follows from
Mertens' third theorem, which is **not** formalized here; it is used only as a hypothesis. -/
def MertensLower : Prop :=
  ∃ c > 0, ∀ a : ℕ, 2 ≤ a → c / Real.log a ≤ (Nat.totient (primorial a) : ℝ) / primorial a

theorem inv_mul_log_nonneg (n : ℕ) : 0 ≤ 1 / ((n : ℝ) * Real.log n) := by
  have := Real.log_natCast_nonneg n
  positivity

/-- `∑ 1/(a log a)` diverges (Cauchy condensation). -/
theorem tendsto_sum_inv_mul_log :
    Tendsto (fun D : ℕ ↦ ∑ a ∈ range D, 1 / ((a : ℝ) * Real.log a)) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg inv_mul_log_nonneg).mp ?_
  intro hs
  have hmono : ∀ᶠ k : ℕ in atTop,
      1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k : ℝ) * Real.log k) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
    have hlog : 0 < Real.log k := Real.log_pos hk1
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    apply mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
      hlog.le (by linarith)
  rw [← summable_condensed_iff_of_eventually_nonneg
    (Eventually.of_forall inv_mul_log_nonneg) hmono] at hs
  apply Real.not_summable_one_div_natCast
  refine (hs.mul_left (Real.log 2)).congr fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    push_cast
    rw [Real.log_pow]
    field_simp

/-- **`hMean` from Mertens.** A Mertens-type lower bound makes the period mean of `R_D`
diverge.  The CRT count and the divergence of `∑ 1/(a log a)` are proved; only
`MertensLower` is assumed. -/
theorem tendsto_periodMean_of_mertens (h : MertensLower) :
    Tendsto (fun D ↦ periodMean (roughTrunc D) (primorial D)) atTop atTop := by
  obtain ⟨c, hc, hM⟩ := h
  have key : ∀ D : ℕ, c * ∑ a ∈ range (D + 1), 1 / ((a : ℝ) * Real.log a) ≤
      periodMean (roughTrunc D) (primorial D) := by
    intro D
    rw [periodMean_roughTrunc, Finset.mul_sum, range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos D)]
    have hIcc : Icc 1 D = Ico (0 + 1) (D + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc]
    simp only [Nat.cast_zero, zero_mul, div_zero, mul_zero, zero_add]
    apply Finset.sum_le_sum
    intro a ha
    have ha1 : 1 ≤ a := (mem_Ico.mp ha).1
    have hrhs : 0 ≤ ((Nat.totient (primorial a) : ℝ) / primorial a) / a := by positivity
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have : a = 1 := by omega
      subst this
      simp
    · have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      calc c * (1 / ((a : ℝ) * Real.log a)) = (c / Real.log a) / a := by
            field_simp
        _ ≤ ((Nat.totient (primorial a) : ℝ) / primorial a) / a :=
            div_le_div_of_nonneg_right (hM a ha2) ha'.le
  refine tendsto_atTop_mono key ?_
  exact (tendsto_sum_inv_mul_log.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hc

/-- **Theorem B, Mertens form.**  As `theoremB_of_mean_var`, with `hMean` replaced by the
Mertens-type lower bound `MertensLower`.  `hVar` (Theorem A of the note) is still a
hypothesis. -/
theorem theoremB_of_mertens_var (b : Bool) (A : ℕ → Finset ℕ) (hA : ∀ n, Greedy b n (A n))
    (hMertens : MertensLower)
    (hVar : ∃ K, ∀ D, periodVar (roughTrunc D) (primorial D) ≤ K) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ (lowCount (fun n ↦ weight n (A n)) T N : ℝ) / N) atTop (𝓝 0) :=
  theoremB_of_mean_var b A hA (tendsto_periodMean_of_mertens hMertens) hVar T

end Mertens

end Erdos460.DensityOne
