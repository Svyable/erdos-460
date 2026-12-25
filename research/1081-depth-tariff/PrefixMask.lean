/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
Prefix-conditioned charging. Additive on the frozen #347 donor stack.
-/
module
public import SharpPopulation
@[expose] public noncomputable section
open scoped BigOperators
open Finset

namespace FCReference.Erdos460

theorem prefix_subset_succ (b : Bool) (n t : ℕ) :
    greedyPrefix b n t ⊆ greedyPrefix b n (t+1) := by
  classical
  rw [greedyPrefix]
  split
  · exact Finset.subset_insert _ _
  · exact fun _ h => h

theorem prefix_subset_of_le (b : Bool) (n : ℕ) {r t : ℕ} (h : r ≤ t) :
    greedyPrefix b n r ⊆ greedyPrefix b n t := by
  induction t with
  | zero => have : r = 0 := by omega
            subst r
            exact fun _ ha => ha
  | succ t ih =>
    by_cases hr : r ≤ t
    · exact (ih hr).trans (prefix_subset_succ b n t)
    · have : r = t+1 := by omega
      subst r
      exact fun _ ha => ha

/-- If the first possible hit of a prime is already selected, no later
selected translate can contain that prime. The premise is exact prefix
membership, not an independent-thinning approximation. -/
theorem prefix_spends_prime (b : Bool) {n a p : ℕ}
    (ha : a ∈ selected b n) (hp : p.Prime) (hle : p ≤ a)
    (hd : p ∣ n-a) :
    n % p ∉ greedyPrefix b n (n % p) := by
  intro hr
  have hs := (Finset.mem_filter.mp ha).2
  have hlt : n % p < a := (Nat.mod_lt _ hp.pos).trans_le hle
  have hn : 1 < n := by have := hp.two_le; omega
  have hr' : n % p ∈ greedyPrefix b n (n-1) :=
    prefix_subset_of_le b n (by omega) hr
  have hdiv : p ∣ n - n % p := by
    have h := Nat.mod_add_div n p
    have he : n - n % p = p * (n/p) := by omega
    rw [he]
    exact dvd_mul_right p _
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hdiv⟩)
    ((prefix_invariants b n hn (n-1) (by omega)).2
      (Finset.mem_filter.mp ha).1 hr' (by omega))

theorem anchored_no_proper_two {n a : ℕ} (ha : a ∈ selected true n)
    (hle : 2 ≤ a) : ¬ 2 ∣ n-a := by
  intro hd
  have h := prefix_spends_prime true ha (by decide : Nat.Prime 2) hle hd
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with hr|hr
  · rw [hr] at h
    exact h (by simp [greedyPrefix])
  · rw [hr] at h
    exact h (by simp [greedyPrefix])

theorem unanchored_proper_two_even {n a : ℕ} (ha : a ∈ selected false n)
    (hle : 2 ≤ a) (hd : 2 ∣ n-a) : n % 2 = 0 := by
  have h := prefix_spends_prime false ha (by decide : Nat.Prime 2) hle hd
  by_contra hn
  have hr : n % 2 = 1 := by omega
  rw [hr] at h
  exact h (by simp [greedyPrefix])

end FCReference.Erdos460

namespace Erdos460.PrefixMask
open ElementaryCharge CutoffOptimizer

/-- Generic finite tariff with endpoint-specific surviving prime labels. -/
theorem far_weight_le_masked {n N : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hn : n ≤ N) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → 0 < L p) (allowed : ℕ → ℕ → Prop) [DecidableRel allowed]
    (hm : ∀ m ∈ A \ roughSet n, allowed m.minFac n) :
    weight n (farTerms n A L) ≤
      ∑ p ∈ (primesThrough N).filter (fun p => allowed p n), 1/(L p : ℝ) := by
  classical
  let F := farTerms n A L
  have hsub : F.image Nat.minFac ⊆ (primesThrough N).filter (fun p => allowed p n) := by
    intro p hp
    obtain ⟨m,hm',rfl⟩ := Finset.mem_image.mp hp
    have hs := proper_minFac_spec hA (mem_farTerms.mp hm').1
    have hpm := Nat.le_of_dvd (by omega : 0 < m) hs.2.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hs.2.2.1.two_le,by omega⟩,hs.2.2.1⟩,hm _ (mem_farTerms.mp hm').1⟩
  have hi : Set.InjOn Nat.minFac F := by
    intro x hx y hy he
    exact minFac_injOn_proper hA (mem_farTerms.mp hx).1 (mem_farTerms.mp hy).1 he
  calc
    weight n F ≤ ∑ m ∈ F, 1/(L m.minFac : ℝ) := by
      unfold weight
      apply Finset.sum_le_sum
      intro m hm'
      have hs := proper_minFac_spec hA (mem_farTerms.mp hm').1
      apply one_div_le_one_div_of_le
      · exact_mod_cast hL m.minFac hs.2.2.1
      · exact_mod_cast (mem_farTerms.mp hm').2
    _ = ∑ p ∈ F.image Nat.minFac, 1/(L p : ℝ) := by
      rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

/-- Near charges are restricted by the very same certificate, after
transport from endpoint n to offset d = n-m. -/
theorem near_row_le_masked (N m : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ)
    (allowed : ℕ → ℕ → Prop) [DecidableRel allowed]
    (hm : ∀ n m, m ∈ A n \ roughSet n → allowed m.minFac n) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ m ∈ nearTerms n (A n) L),
      1/((n-m:ℕ):ℝ)) ≤
      ∑ d ∈ (Finset.Ico m.minFac (L m.minFac)).filter (fun d => allowed m.minFac (m+d)),
        1/(d:ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n ↦ m ∈ nearTerms n (A n) L)
  have hspec : ∀ n ∈ S, m < n ∧ m.minFac ≤ n-m ∧ n-m < L m.minFac := by
    intro n hn
    have ht := mem_nearTerms.mp (Finset.mem_filter.mp hn).2
    have hs := proper_minFac_spec (hA n) ht.1
    exact ⟨hs.2.1,hs.2.2.2.2,ht.2⟩
  have hi : Set.InjOn (fun n : ℕ ↦ n-m) S := by
    intro x hx y hy he
    have hx' := (hspec x hx).1
    have hy' := (hspec y hy).1
    change x-m=y-m at he
    omega
  have hsub : S.image (fun n ↦ n-m) ⊆
      (Finset.Ico m.minFac (L m.minFac)).filter (fun d => allowed m.minFac (m+d)) := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hd
    have hs := hspec n hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr hs.2,?_⟩
    rw [show m+(n-m)=n by omega]
    exact hm n m (mem_nearTerms.mp (Finset.mem_filter.mp hn).2).1
  calc
    (∑ n ∈ S, 1/((n-m:ℕ):ℝ)) =
        ∑ d ∈ S.image (fun n ↦ n-m), 1/(d:ℝ) := by
      rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

end Erdos460.PrefixMask
#print axioms FCReference.Erdos460.prefix_spends_prime
#print axioms FCReference.Erdos460.anchored_no_proper_two
#print axioms FCReference.Erdos460.unanchored_proper_two_even
#print axioms Erdos460.PrefixMask.far_weight_le_masked
#print axioms Erdos460.PrefixMask.near_row_le_masked

namespace FCReference.Erdos460

theorem prefix_elem_le (b : Bool) (n t : ℕ) :
    ∀ a ∈ greedyPrefix b n t, a ≤ t := by
  classical
  induction t with
  | zero =>
    intro a ha
    cases b with
    | false => simp [greedyPrefix] at ha
    | true => simpa [greedyPrefix] using ha
  | succ t ih =>
    intro a ha
    rw [greedyPrefix] at ha
    split at ha
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · omega
      · exact (ih a ha).trans (by omega)
    · exact (ih a ha).trans (by omega)

/-- On a fixed prefix, pairwise coprimality sees only the small-prime
residues, since any common prime divides the positive offset gap. -/
theorem prefix_coprime_congr {D n n' a c : ℕ}
    (hn : D < n) (hn' : D < n') (ha : a ≤ D) (hc : c < a)
    (hmask : ∀ p : ℕ, p.Prime → p ≤ D → n ≡ n' [MOD p]) :
    Nat.Coprime (n-a) (n-c) ↔ Nat.Coprime (n'-a) (n'-c) := by
  exact _root_.Erdos460.coprime_offsets_of_pattern hn hn' hc ha
    (fun p t hp hpd ht => (Nat.ModEq.sub_right (show t ≤ n by omega)
      (show t ≤ n' by omega) (hmask p hp hpd)).dvd_iff (dvd_refl p))

/-- Exact prefix state transport from common residues. -/
theorem prefix_eq_of_small_prime_residues (b : Bool) {D n n' : ℕ}
    (hn : D < n) (hn' : D < n')
    (hmask : ∀ p : ℕ, p.Prime → p ≤ D → n ≡ n' [MOD p]) :
    ∀ t ≤ D, greedyPrefix b n t = greedyPrefix b n' t := by
  intro t
  induction t with
  | zero => intro _; simp [greedyPrefix]
  | succ t ih =>
    intro ht
    have he := ih (by omega)
    have hlt : ∀ c ∈ greedyPrefix b n' t, c < t+1 := by
      intro c hc
      have h := prefix_elem_le b n' t c hc
      omega
    have hcond :
        (∀ c ∈ greedyPrefix b n' t, Nat.Coprime (n-(t+1)) (n-c)) ↔
        (∀ c ∈ greedyPrefix b n' t, Nat.Coprime (n'-(t+1)) (n'-c)) := by
      constructor <;> intro h c hc
      · exact (prefix_coprime_congr hn hn' ht (hlt c hc) hmask).mp (h c hc)
      · exact (prefix_coprime_congr hn hn' ht (hlt c hc) hmask).mpr (h c hc)
    rw [greedyPrefix,greedyPrefix,he]
    simp only [hcond]

/-- The common modulus need only contain every prime through the cutoff. -/
theorem prefix_eq_of_wheel (b : Bool) {D M n n' : ℕ}
    (hn : D < n) (hn' : D < n')
    (hM : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ M)
    (he : n ≡ n' [MOD M]) :
    greedyPrefix b n D = greedyPrefix b n' D :=
  prefix_eq_of_small_prime_residues b hn hn'
    (fun p hp hpd => he.of_dvd (hM p hp hpd)) D le_rfl

theorem proper_congr_of_small_prime_residues {D n n' a : ℕ}
    (hn : D < n) (hn' : D < n') (ha : a ≤ D)
    (hmask : ∀ p : ℕ, p.Prime → p ≤ D → n ≡ n' [MOD p]) :
    Proper n a ↔ Proper n' a := by
  constructor <;> rintro ⟨p,hp,hpa,hd⟩
  · have he := Nat.ModEq.sub_right (show a ≤ n by omega) (show a ≤ n' by omega)
      (hmask p hp (hpa.trans ha))
    exact ⟨p,hp,hpa,(he.dvd_iff (dvd_refl p)).mp hd⟩
  · have he := Nat.ModEq.sub_right (show a ≤ n by omega) (show a ≤ n' by omega)
      (hmask p hp (hpa.trans ha))
    exact ⟨p,hp,hpa,(he.dvd_iff (dvd_refl p)).mpr hd⟩

/-- Prefix proper sum, already periodic in all endpoint residues. The
identification with truncation of the full sum is a separate lemma. -/
def finiteProperPrefix (b : Bool) (n D : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (greedyPrefix b n D).filter (fun a => 0 < a ∧ Proper n a), 1/(a:ℝ)

theorem finiteProperPrefix_wheel (b : Bool) {D M n n' : ℕ}
    (hn : D < n) (hn' : D < n')
    (hM : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ M)
    (he : n ≡ n' [MOD M]) :
    finiteProperPrefix b n D = finiteProperPrefix b n' D := by
  classical
  unfold finiteProperPrefix
  have hpref := prefix_eq_of_wheel b hn hn' hM he
  rw [hpref]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  by_cases ha : a ∈ greedyPrefix b n' D
  · have haD := prefix_elem_le b n' D a ha
    have hiff := proper_congr_of_small_prime_residues hn hn' haD
      (fun p hp hpd => he.of_dvd (hM p hp hpd))
    simp [ha,hiff]
  · simp [ha]

end FCReference.Erdos460
#print axioms FCReference.Erdos460.prefix_coprime_congr
#print axioms FCReference.Erdos460.prefix_eq_of_small_prime_residues
#print axioms FCReference.Erdos460.prefix_eq_of_wheel
#print axioms FCReference.Erdos460.proper_congr_of_small_prime_residues
#print axioms FCReference.Erdos460.finiteProperPrefix_wheel

namespace Erdos460.PrefixMask
open ElementaryCharge CutoffOptimizer ElementaryDyadic ElementaryTail SvyableDepthTariff

/-- Sum the masked tariffs without replacing them by independent marginals. -/
theorem proper_prefix_le_masked_budgets (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → 0 < L p)
    (allowed : ℕ → ℕ → Prop) [DecidableRel allowed]
    (hm : ∀ n m, m ∈ A n \ roughSet n → allowed m.minFac n) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤
      (∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (primesThrough N).filter (fun p => allowed p n),
        1/(L p:ℝ)) +
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ (Finset.Ico m.minFac (L m.minFac)).filter
        (fun d => allowed m.minFac (m+d)), 1/(d:ℝ) := by
  classical
  have hfar :
      (∑ n ∈ Finset.Icc 1 N, weight n (farTerms n (A n) L)) ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (primesThrough N).filter (fun p => allowed p n),
          1/(L p:ℝ) := by
    exact Finset.sum_le_sum (fun n hn =>
      far_weight_le_masked (hA n) (Finset.mem_Icc.mp hn).2 L hL allowed (hm n))
  have hsub : ∀ n ∈ Finset.Icc 1 N, nearTerms n (A n) L ⊆ Finset.Icc 2 N := by
    intro n hn m h
    have hs := proper_minFac_spec (hA n) (mem_nearTerms.mp h).1
    exact Finset.mem_Icc.mpr ⟨hs.1,hs.2.1.le.trans (Finset.mem_Icc.mp hn).2⟩
  have hnear : (∑ n ∈ Finset.Icc 1 N, weight n (nearTerms n (A n) L)) ≤
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ (Finset.Ico m.minFac (L m.minFac)).filter
        (fun d => allowed m.minFac (m+d)), 1/(d:ℝ) := by
    calc
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 2 N,
          if m ∈ nearTerms n (A n) L then 1/((n-m:ℕ):ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        unfold weight
        rw [← Finset.sum_filter]
        congr 1
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub n hn h,h⟩,fun h => h.2⟩
      _ = ∑ m ∈ Finset.Icc 2 N, ∑ n ∈ Finset.Icc 1 N,
          if m ∈ nearTerms n (A n) L then 1/((n-m:ℕ):ℝ) else 0 := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro m _
        rw [←Finset.sum_filter]
        exact near_row_le_masked N m A hA L allowed hm
  calc
    _ = ∑ n ∈ Finset.Icc 1 N,
        (weight n (nearTerms n (A n) L) + weight n (farTerms n (A n) L)) :=
      Finset.sum_congr rfl (fun n _ => proper_split n (A n) L)
    _ = (∑ n ∈ Finset.Icc 1 N, weight n (nearTerms n (A n) L)) +
        (∑ n ∈ Finset.Icc 1 N, weight n (farTerms n (A n) L)) := Finset.sum_add_distrib
    _ ≤ _ := by linarith only [hfar,hnear]

/-- Only selected translates whose label is beyond the prescribed band. -/
def highTerms (J : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun m => J < bandLevel m.minFac)

theorem highTerms_admissible {n J : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : Admissible n (highTerms J A) := by
  constructor
  · intro m hm
    exact hA.1 (Finset.mem_filter.mp hm).1
  · intro x hx y hy hxy
    exact hA.2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy

/-- The actual mass on large least-prime labels has uniformly vanishing
average; the all-label budget is not silently applied to a tail. -/
theorem high_proper_mean_le (N J : ℕ) (hN : 4 ≤ N)
    (A : ℕ → Finset ℕ) (hA : ∀ n, Admissible n (A n)) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (highTerms J (A n))) ≤
      (N:ℝ)*((2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) := by
  classical
  let P := (primesThrough N).filter (fun p => J < bandLevel p)
  let H := fun p => ∑ d ∈ Finset.Ico p (cutoff p),1/(d:ℝ)
  have h := proper_prefix_le_masked_budgets N (fun n => highTerms J (A n))
    (fun n => highTerms_admissible (hA n)) cutoff (fun p hp => cutoff_pos hp.pos)
    (fun p _ => J < bandLevel p) (fun _ _ hm => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2)
  have hnear :
      (∑ m ∈ Finset.Icc 2 N, ∑ d ∈ (Finset.Ico m.minFac (cutoff m.minFac)).filter
        (fun _ => J < bandLevel m.minFac),1/(d:ℝ)) =
      ∑ p ∈ P,(ownerCount N p:ℝ)*H p := by
    let g : ℕ → ℝ := fun p => if J < bandLevel p then H p else 0
    have hgrp := owner_group_sum N g
    unfold g at hgrp
    simp_rw [mul_ite,mul_zero] at hgrp
    calc
      _ = ∑ m ∈ Finset.Icc 2 N, if J < bandLevel m.minFac then H m.minFac else 0 := by
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : J < bandLevel m.minFac <;> simp [hm,H]
      _ = _ := by simpa only [P,Finset.sum_filter] using hgrp
  have hfar :
      (∑ _n ∈ Finset.Icc 1 N, ∑ p ∈ P,1/(cutoff p:ℝ)) =
      (N:ℝ)*(∑ p ∈ P,1/(cutoff p:ℝ)) := by
    simp [Finset.sum_const,nsmul_eq_mul]
  have hN0 : (0:ℝ)<N := by positivity
  have hledger :
      (N:ℝ)*(∑ p ∈ P,chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (cutoff p)) =
        (N:ℝ)*(∑ p ∈ P,1/(cutoff p:ℝ)) + ∑ p ∈ P,(ownerCount N p:ℝ)*H p := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold chargeCost H
    field_simp [hN0.ne']
  change _ ≤ (∑ _n ∈ Finset.Icc 1 N, ∑ p ∈ P,1/(cutoff p:ℝ)) + _ at h
  rw [hfar,hnear,←hledger] at h
  exact h.trans (mul_le_mul_of_nonneg_left (finiteTail_le N J hN) hN0.le)

end Erdos460.PrefixMask
#print axioms Erdos460.PrefixMask.proper_prefix_le_masked_budgets
#print axioms Erdos460.PrefixMask.high_proper_mean_le

namespace FCReference.Erdos460

theorem mem_prefix_iff_of_le (b : Bool) (n : ℕ) {a D t : ℕ}
    (ha : a ≤ D) (hDt : D ≤ t) :
    a ∈ greedyPrefix b n t ↔ a ∈ greedyPrefix b n D := by
  classical
  constructor
  · induction t with
    | zero =>
      have h : D = 0 := by omega
      subst D
      exact fun h => h
    | succ t ih =>
      intro h
      by_cases he : D = t+1
      · subst D
        exact h
      · have hD : D ≤ t := by omega
        apply ih hD
        rw [greedyPrefix] at h
        split at h
        · rcases Finset.mem_insert.mp h with he'|hm
          · omega
          · exact hm
        · exact h
  · intro h
    exact prefix_subset_of_le b n hDt h

/-- FC's actual proper sum restricted to offsets through D, for every endpoint. -/
def truncatedProperSum (b : Bool) (n D : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ ((selected b n).filter (Proper n)).filter (fun a => a ≤ D), 1/(a:ℝ)

/-- The finite prefix function is exactly the truncation of FC's selected
proper offsets, not a different evaluation of the first D candidates. -/
theorem finiteProperPrefix_eq_truncated (b : Bool) {n D : ℕ} (hn : D < n) :
    finiteProperPrefix b n D = truncatedProperSum b n D := by
  classical
  unfold finiteProperPrefix truncatedProperSum
  have hs : (greedyPrefix b n D).filter (fun a => 0 < a ∧ Proper n a) =
      ((selected b n).filter (Proper n)).filter (fun a => a ≤ D) := by
    ext a
    simp only [Finset.mem_filter,selected]
    constructor
    · rintro ⟨ha,hpos,hprop⟩
      have haD := prefix_elem_le b n D a ha
      exact ⟨⟨⟨prefix_subset_of_le b n (by omega) ha, hpos,by omega⟩,hprop⟩,haD⟩
    · rintro ⟨⟨⟨ha,hpos,_⟩,hp⟩,haD⟩
      exact ⟨(mem_prefix_iff_of_le b n haD (by omega)).mp ha,hpos,hp⟩
  rw [hs]

/-- A factorial wheel is sufficient for every finite cutoff. -/
theorem finiteProperPrefix_factorial_period (b : Bool) {n D : ℕ} (hn : D < n) :
    finiteProperPrefix b (n+D.factorial) D = finiteProperPrefix b n D := by
  apply finiteProperPrefix_wheel b (M := D.factorial) (by omega) hn
  · intro p hp hpd
    exact hp.dvd_factorial.mpr hpd
  · simp [Nat.ModEq]

end FCReference.Erdos460
#print axioms FCReference.Erdos460.finiteProperPrefix_eq_truncated
#print axioms FCReference.Erdos460.finiteProperPrefix_factorial_period

namespace Erdos460.PrefixMask
open ElementaryCharge CutoffOptimizer ElementaryDyadic ElementaryTail SvyableDepthTariff

def lateTerms (n D : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A \ roughSet n).filter (fun m => D < n-m)

theorem late_low_weight_le (n D J : ℕ) (A : Finset ℕ) (hA : Admissible n A) :
    weight n ((lateTerms n D A).filter (fun m => ¬ J < bandLevel m.minFac)) ≤
      (bandBase (J+1):ℝ)/((D:ℝ)+1) := by
  classical
  let S := (lateTerms n D A).filter (fun m => ¬ J < bandLevel m.minFac)
  have hprop : ∀ m ∈ S, m ∈ A \ roughSet n := by
    intro m hm
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  have hsub : S.image Nat.minFac ⊆ Finset.range (bandBase (J+1)) := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
    have hs := proper_minFac_spec hA (hprop m hm)
    have hnot := (Finset.mem_filter.mp hm).2
    exact Finset.mem_range.mpr (lt_of_not_ge (fun hh =>
      hnot ((bandLevel_gt_iff m.minFac J hs.2.2.1.two_le).mpr hh)))
  have hi : Set.InjOn Nat.minFac S := by
    intro x hx y hy he
    exact minFac_injOn_proper hA (hprop x hx) (hprop y hy) he
  have hcard : S.card ≤ bandBase (J+1) := by
    have hh := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hh
  calc
    weight n S ≤ ∑ _m ∈ S, 1/((D:ℝ)+1) := by
      unfold weight
      apply Finset.sum_le_sum
      intro m hm
      have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show D+1 ≤ n-m by omega)
    _ = (S.card:ℝ)/((D:ℝ)+1) := by simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem late_weight_le_high_add_low (n D J : ℕ) (A : Finset ℕ) (hA : Admissible n A) :
    weight n (lateTerms n D A) ≤ properWeight n (highTerms J A) +
      (bandBase (J+1):ℝ)/((D:ℝ)+1) := by
  classical
  let T := lateTerms n D A
  have hhigh : (T.filter (fun m => J < bandLevel m.minFac)) ⊆ highTerms J A \ roughSet n := by
    intro m hm
    have hh := Finset.mem_filter.mp hm
    have hprop := Finset.mem_sdiff.mp (Finset.mem_filter.mp hh.1).1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hprop.1,hh.2⟩,hprop.2⟩
  have h1 : weight n (T.filter (fun m => J < bandLevel m.minFac)) ≤
      properWeight n (highTerms J A) := by
    unfold weight properWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hhigh (fun _ _ _ => by positivity)
  have h2 := late_low_weight_le n D J A hA
  have hsplit : weight n T =
      weight n (T.filter (fun m => J < bandLevel m.minFac)) +
      weight n (T.filter (fun m => ¬ J < bandLevel m.minFac)) := by
    unfold weight
    exact (Finset.sum_filter_add_sum_filter_not T (fun m => J < bandLevel m.minFac)
      (fun m => 1/((n-m:ℕ):ℝ))).symm
  change _ ≤ _ at h2
  linarith only [hsplit,h1,h2]

/-- Two independently controllable errors: a high prime-label budget and
the price of the late offset when its label lies below that band. -/
theorem late_proper_mean_le (N D J : ℕ) (hN : 4 ≤ N)
    (A : ℕ → Finset ℕ) (hA : ∀ n, Admissible n (A n)) :
    (∑ n ∈ Finset.Icc 1 N, weight n (lateTerms n D (A n))) ≤
      (N:ℝ)*(((2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) +
        (bandBase (J+1):ℝ)/((D:ℝ)+1)) := by
  have hh := high_proper_mean_le N J hN A hA
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (properWeight n (highTerms J (A n)) +
        (bandBase (J+1):ℝ)/((D:ℝ)+1)) :=
      Finset.sum_le_sum (fun n _ => late_weight_le_high_add_low n D J (A n) (hA n))
    _ = (∑ n ∈ Finset.Icc 1 N, properWeight n (highTerms J (A n))) +
        (N:ℝ)*((bandBase (J+1):ℝ)/((D:ℝ)+1)) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith only [hh]

end Erdos460.PrefixMask
#print axioms Erdos460.PrefixMask.late_low_weight_le
#print axioms Erdos460.PrefixMask.late_weight_le_high_add_low
#print axioms Erdos460.PrefixMask.late_proper_mean_le


open Filter
open scoped Topology
namespace FCReference.Erdos460

/-- The omitted actual proper offsets are precisely the translated late terms. -/
theorem properSum_sub_truncated (b : Bool) (n D : ℕ) :
    properSum b n - truncatedProperSum b n D =
      _root_.Erdos460.weight n (_root_.Erdos460.PrefixMask.lateTerms n D (translates b n)) := by
  classical
  let S := (selected b n).filter (Proper n)
  have hset : _root_.Erdos460.PrefixMask.lateTerms n D (translates b n) =
      (S.filter (fun a => D < a)).image (fun a => n-a) := by
    ext m
    unfold _root_.Erdos460.PrefixMask.lateTerms
    constructor
    · intro hm
      obtain ⟨hh,hD⟩ := Finset.mem_filter.mp hm
      obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hh
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hin
      have h := (Finset.mem_filter.mp ha).2
      have hprop : Proper n a := (proper_iff_not_rough n a h.2).mpr (by
        intro hr
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hr⟩))
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,hprop⟩,by omega⟩,rfl⟩
    · intro hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨haS,hD⟩ := Finset.mem_filter.mp ha
      obtain ⟨hsel,hprop⟩ := Finset.mem_filter.mp haS
      have h := (Finset.mem_filter.mp hsel).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a,hsel,rfl⟩,?_⟩,by omega⟩
      intro hr
      exact (proper_iff_not_rough n a h.2).mp hprop (Finset.mem_filter.mp hr).2
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun a => a ≤ D)
    (fun a => 1/(a:ℝ))
  simp only [not_le] at hsplit
  calc
    properSum b n - truncatedProperSum b n D =
        ∑ a ∈ S.filter (fun a => D < a), 1/(a:ℝ) := by
      unfold properSum truncatedProperSum
      change (∑ a ∈ S, 1/(a:ℝ)) - (∑ a ∈ S.filter (fun a => a ≤ D), 1/(a:ℝ)) = _
      linarith only [hsplit]
    _ = _ := by
      rw [hset,_root_.Erdos460.weight,Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro a ha
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
        rw [show n-(n-a)=a by omega]
      · intro a ha c hc he
        have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
        have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
        change n-a = n-c at he
        omega

def actualProperMean (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, properSum b n)/(N:ℝ)

def truncatedProperMean (b : Bool) (D N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, truncatedProperSum b n D)/(N:ℝ)

theorem actualProperMean_sub_truncated (b : Bool) (D N : ℕ) :
    actualProperMean b N - truncatedProperMean b D N =
      (∑ n ∈ Finset.Icc 1 N,
        _root_.Erdos460.weight n (_root_.Erdos460.PrefixMask.lateTerms n D (translates b n)))/(N:ℝ) := by
  unfold actualProperMean truncatedProperMean
  rw [←sub_div, ←Finset.sum_sub_distrib]
  simp_rw [properSum_sub_truncated]

open _root_.Erdos460.ElementaryDyadic _root_.Erdos460.ElementaryTail
open _root_.SvyableDepthTariff

theorem actualProperMean_dist_truncated (b : Bool) (D J N : ℕ) (hN : 4 ≤ N) :
    dist (actualProperMean b N) (truncatedProperMean b D N) ≤
      ((2+2*_root_.Erdos460.CutoffOptimizer.roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) +
        (bandBase (J+1):ℝ)/((D:ℝ)+1) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq,actualProperMean_sub_truncated]
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun n _ => by
    unfold _root_.Erdos460.weight
    positivity)) hpos.le)]
  apply (div_le_iff₀ hpos).2
  rw [mul_comm]
  exact _root_.Erdos460.PrefixMask.late_proper_mean_le N D J hN
    (translates b) (translates_admissible b)

/-- Uniform eventual approximation by convergent real sequences forces convergence.
This isolates the analytic seam from the arithmetic estimate. -/
theorem converges_of_uniform_eventual_approximation (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (hv : ∀ D, ∃ c : ℝ, Tendsto (v D) atTop (𝓝 c))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ D N : ℕ, ∀ n ≥ N, dist (u n) (v D n) < ε) :
    ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨D,N,hN⟩ := ha (ε/3) (by positivity)
  obtain ⟨c,hc⟩ := hv D
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hc (ε/6) (by positivity)
  refine ⟨max N M,?_⟩
  intro m hm n hn
  have h₁ := hN m ((le_max_left _ _).trans hm)
  have hmC := hM m ((le_max_right _ _).trans hm)
  have hnC := hM n ((le_max_right _ _).trans hn)
  have h₂ := dist_triangle (v D m) c (v D n)
  rw [dist_comm c (v D n)] at h₂
  have h₃ := hN n ((le_max_left _ _).trans hn)
  have h₄ := dist_triangle (u m) (v D m) (u n)
  have h₅ := dist_triangle (v D m) (v D n) (u n)
  rw [dist_comm (v D n) (u n)] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,hmC,hnC]

end FCReference.Erdos460
#print axioms FCReference.Erdos460.properSum_sub_truncated
#print axioms FCReference.Erdos460.actualProperMean_sub_truncated
#print axioms FCReference.Erdos460.actualProperMean_dist_truncated
#print axioms FCReference.Erdos460.converges_of_uniform_eventual_approximation


open Filter
open scoped Topology
namespace FCReference.Erdos460

/-- A real sequence periodic after a finite prefix has a Cesàro limit. -/
theorem rangeMean_tendsto_periodAverage (f : ℕ → ℝ) (K P : ℕ)
    (hP : 0 < P) (hf : ∀ n ≥ K, f (n+P) = f n) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n)/(N:ℝ)) atTop
      (𝓝 ((∑ i ∈ Finset.range P, f (K+i))/(P:ℝ))) := by
  let A := ∑ i ∈ Finset.range P, f (K+i)
  let μ := A/(P:ℝ)
  let E := fun n : ℕ => (∑ i ∈ Finset.range (K+n), f i) - ((K+n:ℕ):ℝ)*μ
  have hP' : (P:ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hmul : (P:ℝ)*μ = A := by
    dsimp [μ]
    rw [mul_comm,div_mul_cancel₀ _ hP']
  have hp : Function.Periodic E P := by
    intro n
    have h1 : (∑ i ∈ Finset.range (K+P+n), f i) =
        (∑ i ∈ Finset.range (K+P), f i) + ∑ i ∈ Finset.range n, f (K+P+i) := by
      rw [Finset.sum_range_add]
    have h2 : (∑ i ∈ Finset.range (K+P), f i) =
        (∑ i ∈ Finset.range K, f i) + A := by
      dsimp [A]
      rw [Finset.sum_range_add]
    have h3 : (∑ i ∈ Finset.range (K+n), f i) =
        (∑ i ∈ Finset.range K, f i) + ∑ i ∈ Finset.range n, f (K+i) := by
      rw [Finset.sum_range_add]
    have h4 : (∑ i ∈ Finset.range n, f (K+P+i)) =
        ∑ i ∈ Finset.range n, f (K+i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show K+P+i=K+i+P by omega,hf _ (by omega)]
    dsimp [E]
    rw [show K+(n+P)=K+P+n by omega,h1,h2,h3,h4]
    push_cast
    linarith only [hmul]
  let B := ∑ i ∈ Finset.range P, |E i|
  have hb (n : ℕ) : |E n| ≤ B := by
    rw [←hp.map_mod_nat n]
    change |E (n % P)| ≤ ∑ i ∈ Finset.range P, |E i|
    exact Finset.single_le_sum (fun i _ => abs_nonneg (E i))
      (Finset.mem_range.mpr (Nat.mod_lt _ hP))
  change Tendsto _ atTop (𝓝 μ)
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (B/ε)
  refine ⟨max (K+1) M,?_⟩
  intro n hn
  have hk : K ≤ n := by omega
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbound : |(∑ i ∈ Finset.range n, f i) - (n:ℝ)*μ| ≤ B := by
    have h := hb (n-K)
    dsimp [E] at h
    rwa [show K+(n-K)=n by omega] at h
  have hMn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hh : B < ε*(n:ℝ) := by
    have ht := (div_lt_iff₀ hε).mp (hM.trans_le hMn)
    simpa [mul_comm] using ht
  rw [Real.dist_eq,show (∑ i ∈ Finset.range n, f i)/(n:ℝ) - μ =
     ((∑ i ∈ Finset.range n, f i)-(n:ℝ)*μ)/(n:ℝ) by
      field_simp [hnpos.ne']]
  rw [abs_div,abs_of_pos hnpos]
  exact (div_lt_iff₀ hnpos).2 (hbound.trans_lt hh)

/-- Forget the exact finite-period value when only existence is needed. -/
theorem rangeMean_tendsto_of_eventually_periodic (f : ℕ → ℝ) (K P : ℕ)
    (hP : 0 < P) (hf : ∀ n ≥ K, f (n+P) = f n) :
    ∃ μ : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n)/(N:ℝ)) atTop (𝓝 μ) :=
  ⟨_,rangeMean_tendsto_periodAverage f K P hP hf⟩

/-- The actual truncation has a Cesàro limit for each finite offset cutoff. -/
theorem truncatedProperMean_tendsto (b : Bool) (D : ℕ) :
    ∃ μ : ℝ, Tendsto (truncatedProperMean b D) atTop (𝓝 μ) := by
  obtain ⟨μ,hμ⟩ := rangeMean_tendsto_of_eventually_periodic
    (fun n => truncatedProperSum b (n+1) D) D D.factorial (Nat.factorial_pos _)
    (by
      intro n hn
      have h : D < n+1 := by omega
      have h' : D < n+1+D.factorial := by omega
      rw [show n+D.factorial+1=n+1+D.factorial by omega,
        ←finiteProperPrefix_eq_truncated b h',←finiteProperPrefix_eq_truncated b h,
        finiteProperPrefix_factorial_period b h])
  refine ⟨μ,?_⟩
  have heq : truncatedProperMean b D =
      fun N : ℕ => (∑ n ∈ Finset.range N, truncatedProperSum b (n+1) D)/(N:ℝ) := by
    funext N
    unfold truncatedProperMean
    have hs : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
      ext n
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [hs,Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rwa [heq]

open _root_.Erdos460.ElementaryDyadic _root_.Erdos460.ElementaryTail
open _root_.SvyableDepthTariff

/-- The actual proper reciprocal arithmetic mean exists under either zero convention. -/
theorem actualProperMean_converges (b : Bool) :
    ∃ μ : ℝ, Tendsto (actualProperMean b) atTop (𝓝 μ) := by
  apply converges_of_uniform_eventual_approximation (actualProperMean b) (truncatedProperMean b)
    (truncatedProperMean_tendsto b)
  intro ε hε
  obtain ⟨J,_,hhi⟩ := _root_.Erdos460.CutoffOptimizer.exists_small_tail_at (ε/3) (by positivity)
  obtain ⟨D,hD⟩ := exists_nat_gt ((bandBase (J+1):ℝ)/(ε/2))
  have hlow : (bandBase (J+1):ℝ)/((D:ℝ)+1) < ε/2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (D:ℝ)+1)).2
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hD
    linarith only [hh,hε]
  refine ⟨D,4,?_⟩
  intro N hN
  have h := actualProperMean_dist_truncated b D J N hN
  exact h.trans_lt (by linarith only [hhi,hlow,hε])

end FCReference.Erdos460
#print axioms FCReference.Erdos460.rangeMean_tendsto_periodAverage
#print axioms FCReference.Erdos460.rangeMean_tendsto_of_eventually_periodic
#print axioms FCReference.Erdos460.truncatedProperMean_tendsto
#print axioms FCReference.Erdos460.actualProperMean_converges


namespace Erdos460.PrefixMask
open ElementaryCharge CutoffOptimizer

/-- The two-owner population is exactly the count of positive even
translates. This is a finite identity, not a density approximation. -/
theorem ownerCount_two (N : ℕ) : ownerCount N 2 = N/2 := by
  classical
  have hs : ownerRow N 2 = (Finset.Icc 1 (N/2)).image (fun k => 2*k) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hm
      have h := Finset.mem_Icc.mp hi
      have hd := (Nat.minFac_eq_two_iff m).mp hp
      have he : 2*(m/2)=m := by
        rw [Nat.mul_comm, Nat.div_mul_cancel hd]
      exact Finset.mem_image.mpr ⟨m/2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
    · intro hm
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
      have h := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        (Nat.minFac_eq_two_iff _).mpr (dvd_mul_right 2 k)⟩
  unfold ownerCount
  rw [hs,Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy he
    change 2*x=2*y at he
    omega

theorem optimalCutoff_two (N : ℕ) (hN : 4 ≤ N) : optimalCutoff N 2 = 2 := by
  unfold optimalCutoff
  rw [ownerCount_two]
  have hd : 2 ≤ N/2 := by omega
  have h1 : 2 ≤ N/(N/2) := (Nat.le_div_iff_mul_le (by omega : 0 < N/2)).2 (by omega)
  have h2 : N/(N/2) < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < N/2)).2 (by omega)
  omega

/-- The anchored literal greedy scan cannot have a proper translate whose
least prime is two, because the prefix has already spent it. -/
theorem anchored_owner_ne_two {n m : ℕ}
    (hm : m ∈ FCReference.Erdos460.translates true n \ roughSet n) :
    m.minFac ≠ 2 := by
  intro he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1
  have hh := proper_minFac_spec (FCReference.Erdos460.translates_admissible true n) hm
  have ha' := (Finset.mem_filter.mp ha).2
  have hle : 2 ≤ a := by rw [he] at hh; omega
  have hd : 2 ∣ n-a := he ▸ Nat.minFac_dvd _
  exact FCReference.Erdos460.anchored_no_proper_two ha hle hd

/-- Removing the spent two-owner far charge saves exactly N/2 against
the existing optimized finite majorant. -/
theorem anchored_proper_prefix_le_ledger_sub_half (N : ℕ) (hN : 4 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum true n) ≤
      (N:ℝ)*(cutoffLedger N (optimalCutoff N)-1/2) := by
  classical
  let A := FCReference.Erdos460.translates true
  let L := optimalCutoff N
  let P := primesThrough N
  have htwo : 2 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hL2 : L 2 = 2 := optimalCutoff_two N hN
  have hmask := proper_prefix_le_masked_budgets N A
    (FCReference.Erdos460.translates_admissible true) L
    (fun p _ => by unfold L optimalCutoff; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (fun p _ => p ≠ 2) (fun n m hm => anchored_owner_ne_two hm)
  have hfset : (P.filter (fun p => p ≠ 2)) = P.erase 2 := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact and_comm
  have hfar : (∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P.filter (fun p => p ≠ 2),1/(L p:ℝ)) =
      (N:ℝ)*((∑ p ∈ P,1/(L p:ℝ))-1/2) := by
    have he := Finset.sum_erase_add _ (fun p => 1/(L p:ℝ)) htwo
    rw [hL2] at he
    rw [hfset]
    simp only [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
    have hcard : N+1-1=N := by omega
    rw [hcard]
    congr 1
    linarith only [he]
  have hnear :
      (∑ m ∈ Finset.Icc 2 N, ∑ d ∈ (Finset.Ico m.minFac (L m.minFac)).filter
        (fun _ => m.minFac ≠ 2),1/(d:ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) :=
    Finset.sum_le_sum (fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
  have he := cutoffLedger_eq_charge N (by omega : 0<N) L
  change (N:ℝ)*cutoffLedger N L =
    (N:ℝ)*(∑ p∈P,1/(L p:ℝ)) +
    ∑ m∈Finset.Icc 2 N,∑ d∈Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) at he
  simp_rw [FCReference.Erdos460.properSum_eq]
  change (∑ n∈Finset.Icc 1 N,properWeight n (A n)) ≤
    (N:ℝ)*(cutoffLedger N L-1/2)
  calc
    _ ≤ (N:ℝ)*((∑ p∈P,1/(L p:ℝ))-1/2) +
        ∑ m∈Finset.Icc 2 N,∑ d∈Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) := by
      exact hmask.trans (add_le_add (le_of_eq hfar) hnear)
    _ = _ := by rw [mul_sub,mul_sub,he]; ring

end Erdos460.PrefixMask

open Filter
open scoped Topology
namespace FCReference.Erdos460

/-- The certified all-admissible 1.9 charging cap saves another half
on the anchored scan by excluding the two-owner row. -/
theorem eventual_actualProperMean_anchored_le_14 :
    ∀ᶠ N : ℕ in atTop, actualProperMean true N ≤ 7/5 := by
  filter_upwards [_root_.Erdos460.CutoffOptimizer.eventual_ledger_nineteen_tenths,
    eventually_ge_atTop (4:ℕ)] with N hN h4
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold actualProperMean
  apply (div_le_iff₀ hpos).2
  have h := _root_.Erdos460.PrefixMask.anchored_proper_prefix_le_ledger_sub_half N h4
  exact h.trans (by
    have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right hN (1/2:ℝ)) hpos.le
    linarith only [h'])

theorem actualProperMean_anchored_limit_le_14 :
    ∃ μ : ℝ, Tendsto (actualProperMean true) atTop (𝓝 μ) ∧ μ ≤ 7/5 := by
  obtain ⟨μ,hμ⟩ := actualProperMean_converges true
  exact ⟨μ,hμ,le_of_tendsto hμ eventual_actualProperMean_anchored_le_14⟩

end FCReference.Erdos460
#print axioms Erdos460.PrefixMask.ownerCount_two
#print axioms Erdos460.PrefixMask.optimalCutoff_two
#print axioms Erdos460.PrefixMask.anchored_owner_ne_two
#print axioms Erdos460.PrefixMask.anchored_proper_prefix_le_ledger_sub_half
#print axioms FCReference.Erdos460.eventual_actualProperMean_anchored_le_14
#print axioms FCReference.Erdos460.actualProperMean_anchored_limit_le_14

namespace Erdos460.PrefixMask
open ElementaryCharge CutoffOptimizer

/-- Under the unanchored convention, owner two is allowed only at even
endpoints. Exactly half of its former far charge can be saved asymptotically. -/
theorem unanchored_proper_prefix_le_ledger_sub_quarter (N : ℕ) (hN : 4 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum false n) ≤
      (N:ℝ)*(cutoffLedger N (optimalCutoff N)-1/4) := by
  classical
  let A := FCReference.Erdos460.translates false
  let L := optimalCutoff N
  let P := primesThrough N
  let allowed := fun p n : ℕ => p ≠ 2 ∨ n % 2 = 0
  have htwo : 2 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hL2 : L 2 = 2 := optimalCutoff_two N hN
  have hmask := proper_prefix_le_masked_budgets N A
    (FCReference.Erdos460.translates_admissible false) L
    (fun p _ => by unfold L optimalCutoff; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    allowed (by
      intro n m hm
      by_cases he : m.minFac = 2
      · right
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hm).1
        have hh := proper_minFac_spec (FCReference.Erdos460.translates_admissible false n) hm
        have hle : 2 ≤ a := by rw [he] at hh; omega
        exact FCReference.Erdos460.unanchored_proper_two_even
          ha hle (he ▸ Nat.minFac_dvd _)
      · exact Or.inl he)
  let C := ∑ p ∈ P, 1/(L p:ℝ)
  have he : (∑ p ∈ P.erase 2, 1/(L p:ℝ)) = C-1/2 := by
    have h := Finset.sum_erase_add _ (fun p => 1/(L p:ℝ)) htwo
    rw [hL2] at h
    dsimp [C]
    linarith only [h]
  have hrow (n : ℕ) : (∑ p ∈ P.filter (fun p => allowed p n),1/(L p:ℝ)) =
      C-1/2 + if n%2=0 then 1/2 else 0 := by
    by_cases hn : n%2=0
    · simp [allowed,hn,C]
    · have hf : P.filter (fun p => allowed p n) = P.erase 2 := by
        ext p
        simp only [Finset.mem_filter,Finset.mem_erase,allowed,hn,or_false]
        exact and_comm
      rw [hf,he]
      simp [hn]
  have howners : (Finset.Icc 1 N).filter (fun n => n%2=0) = ownerRow N 2 := by
    ext n
    simp only [ownerRow,Finset.mem_filter,Finset.mem_Icc,Nat.minFac_eq_two_iff,
      Nat.dvd_iff_mod_eq_zero]
    omega
  have hfar : (∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P.filter (fun p => allowed p n),1/(L p:ℝ)) ≤
      (N:ℝ)*(C-1/4) := by
    simp_rw [hrow]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,howners]
    simp only [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
    have hc : N+1-1=N := by omega
    rw [hc,show (ownerRow N 2).card = N/2 from ownerCount_two N]
    have hhalf : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by
      have hnat : 2*(N/2) ≤ N := by omega
      have hr : (2:ℝ)*((N/2:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hnear :
      (∑ m ∈ Finset.Icc 2 N, ∑ d ∈ (Finset.Ico m.minFac (L m.minFac)).filter
        (fun d => allowed m.minFac (m+d)),1/(d:ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) :=
    Finset.sum_le_sum (fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
  have hledger := cutoffLedger_eq_charge N (by omega : 0<N) L
  change (N:ℝ)*cutoffLedger N L =
    (N:ℝ)*C + ∑ m∈Finset.Icc 2 N,∑ d∈Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) at hledger
  simp_rw [FCReference.Erdos460.properSum_eq]
  change (∑ n∈Finset.Icc 1 N,properWeight n (A n)) ≤
    (N:ℝ)*(cutoffLedger N L-1/4)
  calc
    _ ≤ (N:ℝ)*(C-1/4) +
        ∑ m∈Finset.Icc 2 N,∑ d∈Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) :=
      hmask.trans (add_le_add hfar hnear)
    _ = _ := by rw [mul_sub,mul_sub,hledger]; ring

end Erdos460.PrefixMask

namespace FCReference.Erdos460

theorem eventual_actualProperMean_unanchored_le_165 :
    ∀ᶠ N : ℕ in atTop, actualProperMean false N ≤ 33/20 := by
  filter_upwards [_root_.Erdos460.CutoffOptimizer.eventual_ledger_nineteen_tenths,
    eventually_ge_atTop (4:ℕ)] with N hN h4
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold actualProperMean
  apply (div_le_iff₀ hpos).2
  have h := _root_.Erdos460.PrefixMask.unanchored_proper_prefix_le_ledger_sub_quarter N h4
  exact h.trans (by
    have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right hN (1/4:ℝ)) hpos.le
    linarith only [h'])

theorem actualProperMean_unanchored_limit_le_165 :
    ∃ μ : ℝ, Tendsto (actualProperMean false) atTop (𝓝 μ) ∧ μ ≤ 33/20 := by
  obtain ⟨μ,hμ⟩ := actualProperMean_converges false
  exact ⟨μ,hμ,le_of_tendsto hμ eventual_actualProperMean_unanchored_le_165⟩

end FCReference.Erdos460
#print axioms Erdos460.PrefixMask.unanchored_proper_prefix_le_ledger_sub_quarter
#print axioms FCReference.Erdos460.eventual_actualProperMean_unanchored_le_165
#print axioms FCReference.Erdos460.actualProperMean_unanchored_limit_le_165


namespace FCReference.Erdos460
open _root_.Erdos460.ElementaryDyadic _root_.Erdos460.ElementaryTail
open _root_.SvyableDepthTariff

/-- Exact finite-period mean of the actual proper prefix. Unlike the
charging majorant, this quantity is computed using the actual scan. -/
def periodProperMean (b : Bool) (D : ℕ) : ℝ :=
  (∑ i ∈ Finset.range D.factorial, truncatedProperSum b (D+i+1) D) /
    (D.factorial:ℝ)

theorem truncatedProperMean_tendsto_period (b : Bool) (D : ℕ) :
    Tendsto (truncatedProperMean b D) atTop (𝓝 (periodProperMean b D)) := by
  have hμ := rangeMean_tendsto_periodAverage
    (fun n => truncatedProperSum b (n+1) D) D D.factorial (Nat.factorial_pos _)
    (by
      intro n hn
      have h : D < n+1 := by omega
      have h' : D < n+1+D.factorial := by omega
      rw [show n+D.factorial+1=n+1+D.factorial by omega,
        ←finiteProperPrefix_eq_truncated b h',←finiteProperPrefix_eq_truncated b h,
        finiteProperPrefix_factorial_period b h])
  have heq : truncatedProperMean b D =
      fun N : ℕ => (∑ n ∈ Finset.range N, truncatedProperSum b (n+1) D)/(N:ℝ) := by
    funext N
    unfold truncatedProperMean
    have hs : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
      ext n
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [hs,Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [heq]
  exact hμ

/-- Two-sided certificate on the actual limiting mean: a finite prefix
is a lower bound, and adding the uniform tail tariff is an upper bound.
The two cutoffs can be chosen independently. -/
theorem actualProperMean_period_enclosure (b : Bool) (D J : ℕ) {μ : ℝ}
    (hμ : Tendsto (actualProperMean b) atTop (𝓝 μ)) :
    periodProperMean b D ≤ μ ∧
      μ ≤ periodProperMean b D +
        ((2+2*_root_.Erdos460.CutoffOptimizer.roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) +
        (bandBase (J+1):ℝ)/((D:ℝ)+1) := by
  have hp := truncatedProperMean_tendsto_period b D
  constructor
  · have hneg : ∀ᶠ N : ℕ in atTop,
        truncatedProperMean b D N - actualProperMean b N ≤ 0 := Eventually.of_forall fun N => by
      have hn : 0 ≤ actualProperMean b N - truncatedProperMean b D N := by
        rw [actualProperMean_sub_truncated]
        exact div_nonneg (Finset.sum_nonneg (fun n _ => by
          unfold _root_.Erdos460.weight
          positivity)) (by positivity)
      linarith only [hn]
    have h := le_of_tendsto (hp.sub hμ) hneg
    linarith only [h]
  · have h := le_of_tendsto (hμ.sub hp) (by
      filter_upwards [eventually_ge_atTop (4:ℕ)] with N hN
      have h' := actualProperMean_dist_truncated b D J N hN
      rw [Real.dist_eq] at h'
      exact (le_abs_self _).trans h')
    linarith only [h]

end FCReference.Erdos460
#print axioms FCReference.Erdos460.truncatedProperMean_tendsto_period
#print axioms FCReference.Erdos460.actualProperMean_period_enclosure


namespace FCReference.Erdos460

/-- Every actual future selection must avoid every prime already spent in
the literal finite prefix, not merely the owner prime's first hit. -/
theorem late_selected_coprime_prefix (b : Bool) {n D a c : ℕ}
    (ha : a ∈ selected b n) (hDa : D < a) (hc : c ∈ greedyPrefix b n D) :
    Nat.Coprime (n-a) (n-c) := by
  have hs := (Finset.mem_filter.mp ha).2
  have hn : 1 < n := by omega
  have hc' : c ∈ greedyPrefix b n (n-1) :=
    prefix_subset_of_le b n (by omega) hc
  have hca : c < a := (prefix_elem_le b n D c hc).trans_lt hDa
  exact (prefix_invariants b n hn (n-1) (by omega)).2
    (Finset.mem_filter.mp ha).1 hc' (ne_of_gt hca)

/-- Local wheel feasibility of a proper owner. For every small prime q,
an actual future owner avoids q if the prefix has spent it, or if q is
smaller than the claimed least prime. -/
theorem late_owner_avoids_small_prime (b : Bool) {n D a p q : ℕ}
    (ha : a ∈ selected b n) (hDa : D < a)
    (hp : (n-a).minFac = p) (hq : q.Prime)
    (havoid : q < p ∨ ∃ c ∈ greedyPrefix b n D, q ∣ n-c) :
    ¬ q ∣ n-a := by
  intro hd
  rcases havoid with hlt|⟨c,hc,hcd⟩
  · have hmin := Nat.minFac_le_of_dvd hq.two_le hd
    rw [hp] at hmin
    omega
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd,hcd⟩)
      (late_selected_coprime_prefix b ha hDa hc)

def lateOwnerOffsets (b : Bool) (n D p : ℕ) : Finset ℕ :=
  (selected b n).filter (fun a => D < a ∧ (n-a).minFac = p ∧ p ≤ a)

/-- The whole tail row has at most one term: distinct selected offsets
cannot share the owner prime. -/
theorem lateOwner_card_le_one (b : Bool) (n D p : ℕ) (hp : p.Prime) :
    (lateOwnerOffsets b n D p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha c hc
  have ha' := Finset.mem_filter.mp ha
  have hc' := Finset.mem_filter.mp hc
  have hda : p ∣ n-a := ha'.2.2.1 ▸ Nat.minFac_dvd _
  have hdc : p ∣ n-c := hc'.2.2.1 ▸ Nat.minFac_dvd _
  have hs := (Finset.mem_filter.mp ha'.1).2
  have hn : 1 < n := by omega
  rcases lt_trichotomy a c with h|h|h
  · exfalso
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdc,hda⟩)
      ((prefix_invariants b n hn (n-1) (by omega)).2
        (Finset.mem_filter.mp hc'.1).1 (Finset.mem_filter.mp ha'.1).1 (ne_of_gt h))
  · exact h
  · exfalso
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hda,hdc⟩)
      ((prefix_invariants b n hn (n-1) (by omega)).2
        (Finset.mem_filter.mp ha'.1).1 (Finset.mem_filter.mp hc'.1).1 (ne_of_gt h))

/-- The next-wheel-hole tariff. A certificate excludes every earlier
candidate between D and L by a small prime spent in the prefix or by
least-prime ordering. Thus the entire future owner row costs at most
1/L. Taking any certified L is sound; maximal L is the sharpest such
local tariff. -/
theorem lateOwner_weight_le_wheel (b : Bool) (n D p L : ℕ)
    (hp : p.Prime) (hL : 0 < L)
    (hholes : ∀ a : ℕ, D < a → p ≤ a → a < n → a < L → p ∣ n-a →
      ∃ q : ℕ, q.Prime ∧ q ∣ n-a ∧
        (q < p ∨ ∃ c ∈ greedyPrefix b n D, q ∣ n-c)) :
    (∑ a ∈ lateOwnerOffsets b n D p, 1/(a:ℝ)) ≤ 1/(L:ℝ) := by
  classical
  have hcut : ∀ a ∈ lateOwnerOffsets b n D p, L ≤ a := by
    intro a ha
    have h := Finset.mem_filter.mp ha
    have hs := (Finset.mem_filter.mp h.1).2
    by_contra hle
    obtain ⟨q,hq,hqd,havoid⟩ := hholes a h.2.1 h.2.2.2 hs.2
      (by omega) (h.2.2.1 ▸ Nat.minFac_dvd _)
    exact late_owner_avoids_small_prime b h.1 h.2.1 h.2.2.1 hq havoid hqd
  calc
    _ ≤ ∑ _a ∈ lateOwnerOffsets b n D p, 1/(L:ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact one_div_le_one_div_of_le (by exact_mod_cast hL) (by exact_mod_cast hcut a ha)
    _ = ((lateOwnerOffsets b n D p).card:ℝ)*(1/(L:ℝ)) := by
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hc : ((lateOwnerOffsets b n D p).card:ℝ) ≤ 1 := by
        exact_mod_cast lateOwner_card_le_one b n D p hp
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1/(L:ℝ) by positivity)]

/-- A prefix-spent prime is removed entirely from the future tariff. -/
theorem lateOwner_eq_empty_of_spent (b : Bool) {n D p c : ℕ}
    (hp : p.Prime) (hc : c ∈ greedyPrefix b n D) (hpc : p ∣ n-c) :
    lateOwnerOffsets b n D p = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨a,ha⟩
  have h := Finset.mem_filter.mp ha
  exact late_owner_avoids_small_prime b h.1 h.2.1 h.2.2.1 hp
    (Or.inr ⟨c,hc,hpc⟩) (h.2.2.1 ▸ Nat.minFac_dvd _)

end FCReference.Erdos460
#print axioms FCReference.Erdos460.late_selected_coprime_prefix
#print axioms FCReference.Erdos460.late_owner_avoids_small_prime
#print axioms FCReference.Erdos460.lateOwner_card_le_one
#print axioms FCReference.Erdos460.lateOwner_weight_le_wheel
#print axioms FCReference.Erdos460.lateOwner_eq_empty_of_spent


namespace Erdos460.PrefixMask
open ElementaryCharge ElementaryDyadic CutoffOptimizer SvyableDepthTariff

/-- Owner rows removed from a finite ledger pay neither their near
charges nor their far charges. No actual owner-density lower bound
is used to make the saving. -/
theorem proper_prefix_le_complement_ledger (N : ℕ) (hN : 0 < N)
    (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → 0 < L p)
    (hm : ∀ n m, m ∈ A n \ roughSet n → m.minFac ∉ S) :
    (∑ n ∈ Icc 1 N, properWeight n (A n)) ≤
      (N:ℝ)*(∑ p ∈ primesThrough N \ S,
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (L p)) := by
  classical
  let P := (primesThrough N).filter (fun p => p ∉ S)
  let H := fun p => ∑ d ∈ Ico p (L p),1/(d:ℝ)
  have h := proper_prefix_le_masked_budgets N A hA L hL (fun p _ => p ∉ S) hm
  have hnear :
      (∑ m ∈ Icc 2 N, ∑ d ∈ (Ico m.minFac (L m.minFac)).filter
        (fun _ => m.minFac ∉ S),1/(d:ℝ)) =
      ∑ p ∈ P,(ownerCount N p:ℝ)*H p := by
    let g : ℕ → ℝ := fun p => if p ∉ S then H p else 0
    have hgrp := owner_group_sum N g
    unfold g at hgrp
    simp_rw [mul_ite,mul_zero] at hgrp
    calc
      _ = ∑ m ∈ Icc 2 N, if m.minFac ∉ S then H m.minFac else 0 := by
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm' : m.minFac ∉ S <;> simp [hm',H]
      _ = _ := by simpa only [P,Finset.sum_filter] using hgrp
  have hfar :
      (∑ _n ∈ Icc 1 N, ∑ p ∈ P,1/(L p:ℝ)) =
      (N:ℝ)*(∑ p ∈ P,1/(L p:ℝ)) := by
    simp [Finset.sum_const,nsmul_eq_mul]
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hledger :
      (N:ℝ)*(∑ p ∈ P,chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (L p)) =
        (N:ℝ)*(∑ p ∈ P,1/(L p:ℝ)) + ∑ p ∈ P,(ownerCount N p:ℝ)*H p := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold chargeCost H
    field_simp [hNr.ne']
  have hP : P = primesThrough N \ S := by
    ext p
    simp [P,Finset.mem_sdiff]
  change _ ≤ (∑ _n ∈ Icc 1 N, ∑ p ∈ P,1/(L p:ℝ)) + _ at h
  rw [hfar,hnear,←hledger,hP] at h
  exact h

end Erdos460.PrefixMask

namespace Erdos460.CutoffOptimizer
open Finset Filter ElementaryDyadic SvyableDepthTariff

/-- Every subset of head rows has its own limiting budget, with the
full nonnegative head error usable as a common error bound. -/
theorem finiteHead_subset_le (N Y : ℕ) (hN : 0 < N)
    (T : Finset ℕ) (hT : T ⊆ (range Y).filter Nat.Prime) :
    (∑ p ∈ T, chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p)) ≤
      (∑ p ∈ T, limitingRowCharge (primeResidual p) p (densityCutoff p)) +
        headError Y/(N:ℝ) := by
  classical
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let E := fun p : ℕ => ((p-1).factorial.totient:ℝ) *
      ∑ d ∈ Ico p (densityCutoff p),1/(d:ℝ)
  have herr : (∑ p ∈ T,E p) ≤ headError Y := by
    unfold headError
    exact Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by dsimp [E]; positivity)
  apply le_trans (b := (∑ p ∈ T, limitingRowCharge (primeResidual p) p (densityCutoff p)) +
    (∑ p ∈ T,E p)/(N:ℝ)) _ (add_le_add le_rfl
      (div_le_div_of_nonneg_right herr hNr.le))
  rw [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := (Finset.mem_filter.mp (hT hp)).2
  have hb := ownerCount_le_density_plus_period N p hpr
  have hx : (ownerCount N p:ℝ)/(N:ℝ) ≤ primeResidual p/(p:ℝ) +
      ((p-1).factorial.totient:ℝ)/(N:ℝ) := by
    apply (div_le_iff₀ hNr).mpr
    calc
      _ ≤ (N:ℝ)*(primeResidual p/(p:ℝ)) + ((p-1).factorial.totient:ℝ) := hb
      _ = _ := by field_simp [hNr.ne']
  unfold chargeCost limitingRowCharge E
  let H := ∑ d ∈ Finset.Ico p (densityCutoff p),1/(d:ℝ)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  change 1/(densityCutoff p:ℝ)+((ownerCount N p:ℝ)/(N:ℝ))*H ≤
    (1/(densityCutoff p:ℝ)+(primeResidual p/(p:ℝ))*H) +
          ((p-1).factorial.totient:ℝ)*H/(N:ℝ)
  calc
    _ ≤ 1/(densityCutoff p:ℝ)+(primeResidual p/(p:ℝ)+
        ((p-1).factorial.totient:ℝ)/(N:ℝ))*H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hx hH)
    _ = _ := by ring

/-- Exact limiting row saving for any finite prime subset of the head. -/
theorem finiteHead_complement_le (N Y : ℕ) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ (range Y).filter Nat.Prime) :
    (∑ p ∈ ((range Y).filter Nat.Prime) \ S,
      chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p)) ≤
      limitingPrefix Y -
        (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) +
        headError Y/(N:ℝ) := by
  classical
  have h := finiteHead_subset_le N Y hN (((range Y).filter Nat.Prime) \ S)
    (Finset.sdiff_subset)
  have he : (∑ p ∈ ((range Y).filter Nat.Prime) \ S,
      limitingRowCharge (primeResidual p) p (densityCutoff p)) +
        (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) =
      limitingPrefix Y := by
    unfold limitingPrefix
    exact Finset.sum_sdiff hS
  linarith only [h,he]

end Erdos460.CutoffOptimizer
#print axioms Erdos460.PrefixMask.proper_prefix_le_complement_ledger
#print axioms Erdos460.CutoffOptimizer.finiteHead_subset_le
#print axioms Erdos460.CutoffOptimizer.finiteHead_complement_le

namespace Erdos460.CutoffOptimizer
open Finset ElementaryDyadic SvyableDepthTariff

/-- The complement retains the old upper tail and subtracts exactly the
removed limiting head rows. The removed rows can now be priced by any
separate pointwise certificate. -/
theorem mixed_complement_le (N J : ℕ) (hN : 4 ≤ N)
    (hY : 12 ≤ bandBase (J+1)) (hNY : bandBase (J+1) ≤ N)
    (S : Finset ℕ) (hS : S ⊆ (range (bandBase (J+1))).filter Nat.Prime) :
    (∑ p ∈ primesThrough N \ S,
      chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤
      379/200 - (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) +
        headError (bandBase (J+1))/(N:ℝ) +
        (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J := by
  classical
  let Y := bandBase (J+1)
  let P := primesThrough N \ S
  change (∑ p ∈ P, chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not P (fun p => J < bandLevel p)]
  have htail :
      (∑ p ∈ P.filter (fun p => J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤
          (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J := by
    rw [show (∑ p ∈ P.filter (fun p => J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) =
          ∑ p ∈ P.filter (fun p => J < bandLevel p),
            chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (cutoff p) from
      Finset.sum_congr rfl (fun p hp => by rw [mixedCutoff,ite_eq_left (Finset.mem_filter.mp hp).2])]
    apply le_trans _ (finiteTail_le N J hN)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h.1).1,h.2⟩
    · intro p _ _
      unfold chargeCost
      positivity
  have hset : P.filter (fun p => ¬ J < bandLevel p) = ((range Y).filter Nat.Prime) \ S := by
    ext p
    simp only [P,primesThrough,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h2,_⟩,hp⟩,hnot⟩,hj⟩
      have hlt : p < Y := by
        by_contra! h
        exact hj ((bandLevel_gt_iff p J h2).mpr h)
      exact ⟨⟨hlt,hp⟩,hnot⟩
    · rintro ⟨⟨hY',hp⟩,hnot⟩
      refine ⟨⟨⟨⟨hp.two_le,hY'.le.trans hNY⟩,hp⟩,hnot⟩,?_⟩
      intro hj
      exact (not_le_of_gt hY') ((bandLevel_gt_iff p J hp.two_le).mp hj)
  have hhead :
      (∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) ≤
          379/200 - (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) +
              headError Y/(N:ℝ) := by
    rw [show (∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
        chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (mixedCutoff J p)) =
        ∑ p ∈ P.filter (fun p => ¬J < bandLevel p),
          chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (densityCutoff p) from
      Finset.sum_congr rfl (fun p hp => by rw [mixedCutoff,ite_eq_right (Finset.mem_filter.mp hp).2])]
    rw [hset]
    have h := finiteHead_complement_le N Y (by omega) S hS
    have hcap := sharp_limitingPrefix_plain_le Y hY
    linarith only [h,hcap]
  linarith only [hhead,htail]

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.mixed_complement_le


namespace Erdos460.PrefixMask
open ElementaryCharge ElementaryDyadic CutoffOptimizer SvyableDepthTariff

/-- The actual portions of the proper sum, separated by least-prime
ownership rather than by an independent sampling assumption. -/
def ownerPart (n : ℕ) (S A : Finset ℕ) : ℝ :=
  weight n ((A \ roughSet n).filter (fun m => m.minFac ∈ S))

theorem properWeight_split_owner (n : ℕ) (S A : Finset ℕ) :
    properWeight n A =
      properWeight n (A.filter (fun m => m.minFac ∉ S)) + ownerPart n S A := by
  classical
  unfold properWeight ownerPart weight
  have hset : A.filter (fun m => m.minFac ∉ S) \ roughSet n =
      (A \ roughSet n).filter (fun m => m.minFac ∉ S) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hset]
  have h := Finset.sum_filter_add_sum_filter_not (A \ roughSet n)
    (fun m => m.minFac ∉ S) (fun m => 1/((n-m:ℕ):ℝ))
  simpa only [not_not] using h.symm

/-- Replace selected rows by an arbitrary certified pointwise tariff.
The original mean budget is charged only for the complement. -/
theorem proper_prefix_with_replacement_le (N J : ℕ) (hN : 4 ≤ N)
    (hY : 12 ≤ bandBase (J+1)) (hNY : bandBase (J+1) ≤ N)
    (S : Finset ℕ) (hS : S ⊆ (range (bandBase (J+1))).filter Nat.Prime)
    (A : ℕ → Finset ℕ) (hA : ∀ n, Admissible n (A n))
    (B : ℕ → ℝ) (hB : ∀ n, ownerPart n S (A n) ≤ B n) :
    (∑ n ∈ Icc 1 N, properWeight n (A n)) ≤
      (N:ℝ)*(379/200 - (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) +
        headError (bandBase (J+1))/(N:ℝ) +
        (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) + ∑ n ∈ Icc 1 N, B n := by
  classical
  let A' := fun n => (A n).filter (fun m => m.minFac ∉ S)
  have hA' (n : ℕ) : Admissible n (A' n) := by
    constructor
    · exact (Finset.filter_subset _ _).trans (hA n).1
    · intro x hx y hy hxy
      exact (hA n).2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have hL : ∀ p : ℕ, p.Prime → 0 < mixedCutoff J p :=
    fun p hp => hp.pos.trans_le (mixedCutoff_feasible J p hp)
  have hm : ∀ n m, m ∈ A' n \ roughSet n → m.minFac ∉ S :=
    fun _ _ hm => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
  have h := proper_prefix_le_complement_ledger N (by omega) S A' hA'
    (mixedCutoff J) hL hm
  have hmix := mixed_complement_le N J hN hY hNY S hS
  calc
    _ = ∑ n ∈ Icc 1 N, (properWeight n (A' n) + ownerPart n S (A n)) :=
      Finset.sum_congr rfl (fun n _ => properWeight_split_owner n S (A n))
    _ = (∑ n ∈ Icc 1 N, properWeight n (A' n)) +
        (∑ n ∈ Icc 1 N, ownerPart n S (A n)) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (h.trans (mul_le_mul_of_nonneg_left hmix (by positivity)))
      (Finset.sum_le_sum fun n _ => hB n)

end Erdos460.PrefixMask

namespace Erdos460.CutoffOptimizer
open ElementaryDyadic SvyableDepthTariff

/-- Increasing the band cutoff only decreases the tail tariff. -/
theorem tail_tariff_antitone : Antitone (fun J : ℕ =>
    (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) := by
  have hC : 0 ≤ roughBandConstant := by
    unfold roughBandConstant
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  apply antitone_nat_of_succ_le
  intro J
  change (2+2*roughBandConstant*(((J+1:ℕ):ℝ)+2))*(1/2:ℝ)^(J+1) ≤ _
  rw [Nat.cast_add,Nat.cast_one,pow_succ,mul_comm ((1/2:ℝ)^J) (1/2),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [hC,mul_nonneg hC (show 0 ≤ (J:ℝ) by positivity)]

end Erdos460.CutoffOptimizer

namespace FCReference.Erdos460
open Filter
open scoped Topology
open _root_.Erdos460.CutoffOptimizer _root_.Erdos460.ElementaryDyadic
open _root_.Erdos460.PrefixMask _root_.SvyableDepthTariff

/-- Exact replacement theorem for a convergent owner tariff. The old
limiting row weights are subtracted before the period average is added.
This is a statement about the actual proper arithmetic mean. -/
theorem actualProperMean_limit_le_of_owner_tariff (b : Bool)
    (S : Finset ℕ) (J₀ : ℕ) (hJ₀ : 1 ≤ J₀)
    (hS : S ⊆ (range (bandBase (J₀+1))).filter Nat.Prime)
    (B : ℕ → ℝ) (ν : ℝ)
    (hB : ∀ n, ownerPart n S (translates b n) ≤ B n)
    (hν : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,B n)/(N:ℝ)) atTop (𝓝 ν)) :
    ∃ μ : ℝ, Tendsto (actualProperMean b) atTop (𝓝 μ) ∧
      μ ≤ 379/200 - (∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)) + ν := by
  obtain ⟨μ,hμ⟩ := actualProperMean_converges b
  refine ⟨μ,hμ,?_⟩
  let C : ℝ := 379/200 - ∑ p ∈ S,limitingRowCharge (primeResidual p) p (densityCutoff p)
  change μ ≤ C+ν
  by_contra hn
  have hgt : C+ν < μ := lt_of_not_ge hn
  let ε := (μ-(C+ν))/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨j,_,hj⟩ := exists_small_tail_at ε hε
  let J := max J₀ j
  let Y := bandBase (J+1)
  have hJ : 1 ≤ J := hJ₀.trans (le_max_left _ _)
  have htail := (tail_tariff_antitone (le_max_right J₀ j)).trans hj
  have hYS : bandBase (J₀+1) ≤ Y := by
    unfold Y bandBase
    exact pow_le_pow_right' (by decide : 1 ≤ (2:ℕ))
      (pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (by dsimp [J]; omega))
  have hS' : S ⊆ (range Y).filter Nat.Prime := by
    intro p hp
    have h := Finset.mem_filter.mp (hS hp)
    exact Finset.mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h.1).trans_le hYS),h.2⟩
  have hY : 12 ≤ Y := by
    have hh : (2:ℕ)^2 ≤ 2^(J+1) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (by omega)
    have hhh : (2:ℕ)^(2^2:ℕ) ≤ 2^(2^(J+1):ℕ) :=
      pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hh
    change 12 ≤ 2^(2^(J+1):ℕ)
    norm_num at hhh
    omega
  obtain ⟨T,hT⟩ := exists_nat_gt (headError Y/ε)
  have hm : ∀ᶠ N : ℕ in atTop, actualProperMean b N ≤ C+ν+3*ε := by
    filter_upwards [eventually_ge_atTop (max Y T),
      (tendsto_order.1 hν).2 (ν+ε) (by linarith)] with N hN hνN
    have hNY : Y ≤ N := (le_max_left _ _).trans hN
    have hNT : T ≤ N := (le_max_right _ _).trans hN
    have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have herror : headError Y/(N:ℝ) ≤ ε := by
      apply (div_le_iff₀ hNr).mpr
      have hh := (div_lt_iff₀ hε).mp hT
      have hTN : (T:ℝ) ≤ N := by exact_mod_cast hNT
      nlinarith only [hh,mul_le_mul_of_nonneg_right hTN hε.le]
    have h := proper_prefix_with_replacement_le N J (by omega) hY hNY S hS'
      (translates b) (translates_admissible b) B hB
    simp_rw [←properSum_eq] at h
    unfold actualProperMean
    change (∑ n ∈ Icc 1 N,properSum b n)/(N:ℝ) ≤ _
    have hratio := (div_le_div_of_nonneg_right h hNr.le)
    rw [add_div,mul_div_cancel_left₀ _ hNr.ne'] at hratio
    change _ ≤ C + headError Y/(N:ℝ) +
      (2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J +
      (∑ n ∈ Icc 1 N,B n)/(N:ℝ) at hratio
    linarith only [hratio,herror,htail,hνN]
  have hc := le_of_tendsto hμ hm
  dsimp [ε] at hc
  linarith only [hc,hgt]

end FCReference.Erdos460
#print axioms Erdos460.PrefixMask.properWeight_split_owner
#print axioms Erdos460.PrefixMask.proper_prefix_with_replacement_le
#print axioms Erdos460.CutoffOptimizer.tail_tariff_antitone
#print axioms FCReference.Erdos460.actualProperMean_limit_le_of_owner_tariff


namespace FCReference.Erdos460
open _root_.Erdos460.PrefixMask

/-- The owner slice on translates is literally the same sum over
selected proper offsets with the indicated least prime. -/
theorem actual_ownerPart_eq (b : Bool) (n : ℕ) (S : Finset ℕ) :
    ownerPart n S (translates b n) = (by
      classical
      exact ∑ a ∈ ((selected b n).filter (Proper n)).filter
        (fun a => (n-a).minFac ∈ S), 1/(a:ℝ)) := by
  classical
  let Q := ((selected b n).filter (Proper n)).filter (fun a => (n-a).minFac ∈ S)
  have hset : ((translates b n \ _root_.Erdos460.roughSet n).filter
      (fun m => m.minFac ∈ S)) = Q.image (fun a => n-a) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hh,hS⟩ := Finset.mem_filter.mp hm
      obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hh
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hin
      have h := (Finset.mem_filter.mp ha).2
      have hprop : Proper n a := (proper_iff_not_rough n a h.2).mpr (by
        intro hr
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hr⟩))
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,hprop⟩,hS⟩,rfl⟩
    · intro hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨haS,hS⟩ := Finset.mem_filter.mp ha
      obtain ⟨hsel,hprop⟩ := Finset.mem_filter.mp haS
      have h := (Finset.mem_filter.mp hsel).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a,hsel,rfl⟩,?_⟩,hS⟩
      intro hr
      exact (proper_iff_not_rough n a h.2).mp hprop (Finset.mem_filter.mp hr).2
  unfold ownerPart
  rw [hset,_root_.Erdos460.weight,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    rw [show n-(n-a)=a by omega]
  · intro a ha c hc he
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    change n-a = n-c at he
    omega

/-- Charge the prefix as a whole and group only the genuinely late
offsets by their precise least-prime labels. -/
theorem actual_ownerPart_le_prefix_add_rows (b : Bool) (n D : ℕ) (S : Finset ℕ) :
    ownerPart n S (translates b n) ≤ truncatedProperSum b n D +
      ∑ p ∈ S, ∑ a ∈ lateOwnerOffsets b n D p, 1/(a:ℝ) := by
  classical
  let Q := ((selected b n).filter (Proper n)).filter (fun a => (n-a).minFac ∈ S)
  rw [actual_ownerPart_eq]
  change (∑ a ∈ Q,1/(a:ℝ)) ≤ _
  have hearly : (∑ a ∈ Q.filter (fun a => a ≤ D),1/(a:ℝ)) ≤
      truncatedProperSum b n D := by
    unfold truncatedProperSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha,hD⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hD⟩
    · intro a _ _
      positivity
  let L := Q.filter (fun a => D < a)
  have hsplit := Finset.sum_filter_add_sum_filter_not Q (fun a => a ≤ D)
    (fun a => 1/(a:ℝ))
  simp only [not_le] at hsplit
  have hlate : (∑ a ∈ L,1/(a:ℝ)) ≤
      ∑ p ∈ S, ∑ a ∈ lateOwnerOffsets b n D p,1/(a:ℝ) := by
    calc
      _ = ∑ a ∈ L, ∑ p ∈ S, if (n-a).minFac=p then 1/(a:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        symm
        rw [Finset.sum_eq_single ((n-a).minFac)]
        · simp
        · intro p _ hp
          rw [ite_eq_right (Ne.symm hp)]
        · intro h
          exact (h hs).elim
      _ = ∑ p ∈ S, ∑ a ∈ L, if (n-a).minFac=p then 1/(a:ℝ) else 0 :=
        Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        rw [←Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
          obtain ⟨ha,hDa⟩ := Finset.mem_filter.mp ha
          obtain ⟨ha,_⟩ := Finset.mem_filter.mp ha
          obtain ⟨hsel,hproper⟩ := Finset.mem_filter.mp ha
          obtain ⟨q,hq,hqa,hqd⟩ := hproper
          have hmin := Nat.minFac_le_of_dvd hq.two_le hqd
          exact Finset.mem_filter.mpr ⟨hsel,hDa,hp,by omega⟩
        · intro a _ _
          positivity
  change (∑ a ∈ Q.filter (fun a => D < a),1/(a:ℝ)) ≤ _ at hlate
  linarith only [hsplit,hearly,hlate]

/-- A finite certificate may be checked on a wheel representative and
transported to the actual endpoint. Every used witness prime must
divide the wheel, and the certified search stays below the representative. -/
theorem lateOwner_weight_le_wheel_rep (b : Bool) (n n' D M p L : ℕ)
    (hn : D < n) (hn' : D < n') (hp : p.Prime) (hpM : p ∣ M)
    (hL : 0 < L) (hLn' : L ≤ n')
    (hM : ∀ q : ℕ, q.Prime → q ≤ D → q ∣ M)
    (he : n ≡ n' [MOD M])
    (hholes : ∀ a : ℕ, D < a → p ≤ a → a < L → p ∣ n'-a →
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ n'-a ∧
        (q < p ∨ ∃ c ∈ greedyPrefix b n' D, q ∣ n'-c)) :
    (∑ a ∈ lateOwnerOffsets b n D p,1/(a:ℝ)) ≤ 1/(L:ℝ) := by
  apply lateOwner_weight_le_wheel b n D p L hp hL
  intro a haD hpa han haL hpd
  have hpa' := (Nat.ModEq.sub_right (by omega : a ≤ n)
    (by omega : a ≤ n') (he.of_dvd hpM)).dvd_iff (dvd_refl p)
  obtain ⟨q,hq,hqM,hqd,havoid⟩ := hholes a haD hpa haL (hpa'.mp hpd)
  have hqa' := (Nat.ModEq.sub_right (by omega : a ≤ n)
    (by omega : a ≤ n') (he.of_dvd hqM)).dvd_iff (dvd_refl q)
  refine ⟨q,hq,hqa'.mpr hqd,?_⟩
  rcases havoid with hqP|⟨c,hc,hqc⟩
  · exact Or.inl hqP
  · have hcD := prefix_elem_le b n' D c hc
    have hc' : c ∈ greedyPrefix b n D := by
      rw [prefix_eq_of_wheel b hn hn' hM he]
      exact hc
    have hq' := (Nat.ModEq.sub_right (by omega : c ≤ n)
      (by omega : c ≤ n') (he.of_dvd hqM)).dvd_iff (dvd_refl q)
    exact Or.inr ⟨c,hc',hq'.mpr hqc⟩

theorem lateOwner_eq_empty_of_rep_spent (b : Bool) (n n' D M p : ℕ)
    (hn : D < n) (hn' : D < n') (hp : p.Prime) (hpM : p ∣ M)
    (hM : ∀ q : ℕ, q.Prime → q ≤ D → q ∣ M)
    (he : n ≡ n' [MOD M])
    (hspent : ∃ c ∈ greedyPrefix b n' D, p ∣ n'-c) :
    lateOwnerOffsets b n D p = ∅ := by
  obtain ⟨c,hc,hpc⟩ := hspent
  have hcD := prefix_elem_le b n' D c hc
  have hc' : c ∈ greedyPrefix b n D := by
    rw [prefix_eq_of_wheel b hn hn' hM he]
    exact hc
  have hpc' := (Nat.ModEq.sub_right (by omega : c ≤ n)
    (by omega : c ≤ n') (he.of_dvd hpM)).dvd_iff (dvd_refl p)
  exact lateOwner_eq_empty_of_spent b hp hc' (hpc'.mpr hpc)

end FCReference.Erdos460
#print axioms FCReference.Erdos460.actual_ownerPart_eq
#print axioms FCReference.Erdos460.actual_ownerPart_le_prefix_add_rows
#print axioms FCReference.Erdos460.lateOwner_weight_le_wheel_rep
#print axioms FCReference.Erdos460.lateOwner_eq_empty_of_rep_spent

namespace FCReference.Erdos460
open _root_.Erdos460.PrefixMask
open _root_.Erdos460.CutoffOptimizer
open Filter
open scoped Topology

/-- The 210-wheel uses exactly the prime owners at most ten. -/
def wheel10Primes : Finset ℕ := {2,3,5,7}

theorem wheel10_prime_dvd {p : ℕ} (hp : p∈wheel10Primes) : p.Prime ∧ p∣210 := by
  simp [wheel10Primes] at hp
  rcases hp with h|h|h|h <;> subst p <;> decide

theorem wheel10_covers {p : ℕ} (hp : p.Prime) (h : p≤10) : p∈wheel10Primes := by
  interval_cases p <;> norm_num [wheel10Primes] at *

/-- A zero entry means spent owner; a positive entry is the first
unexcluded hole. The numeric values are checked, not assumed. -/
def wheel10Cuts (b : Bool) : List (List ℕ) :=
  if b then
    [[0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,13,11],
    [0,0,14,12],
    [0,11,0,13],
    [0,0,0,0],
    [0,0,17,0],
    [0,0,18,0],
    [0,0,19,17],
    [0,0,0,18],
    [0,0,0,0],
    [0,0,0,20],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,23],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,33],
    [0,0,0,34],
    [0,0,17,0],
    [0,0,18,0],
    [0,0,0,0],
    [0,0,0,38],
    [0,0,0,39],
    [0,0,0,40],
    [0,0,13,41],
    [0,0,24,0],
    [0,11,0,0],
    [0,0,0,0],
    [0,0,27,0],
    [0,0,28,0],
    [0,0,29,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,17],
    [0,0,0,18],
    [0,0,0,0],
    [0,0,0,20],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,23],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,0],
    [0,0,13,0],
    [0,0,14,0],
    [0,11,0,0],
    [0,0,0,0],
    [0,0,17,0],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,13,17],
    [0,0,14,18],
    [0,11,0,19],
    [0,0,0,20],
    [0,0,17,0],
    [0,0,18,0],
    [0,0,19,23],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,13,0],
    [0,0,14,0],
    [0,11,0,0],
    [0,0,0,0],
    [0,0,17,0],
    [0,0,18,0],
    [0,0,19,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,17],
    [0,0,0,18],
    [0,0,0,0],
    [0,0,0,20],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,23],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,13,0],
    [0,0,14,0],
    [0,11,0,0],
    [0,0,0,0],
    [0,0,17,11],
    [0,0,18,12],
    [0,0,19,13],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,19],
    [0,0,0,20],
    [0,0,27,0],
    [0,0,28,0],
    [0,0,0,0],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,31],
    [0,0,0,32],
    [0,0,0,0],
    [0,0,0,34],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,13,37],
    [0,0,14,38],
    [0,11,0,39],
    [0,0,0,40],
    [0,0,17,41],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0]]
  else
    [[0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,14,12],
    [0,0,15,13],
    [0,12,0,14],
    [0,0,0,0],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,20,18],
    [0,0,0,19],
    [0,0,0,0],
    [0,0,0,21],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,28],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,34],
    [0,0,0,35],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,0,0],
    [0,0,0,39],
    [0,0,0,40],
    [0,0,0,41],
    [0,0,14,42],
    [0,0,25,0],
    [0,12,0,0],
    [0,0,0,0],
    [0,0,28,0],
    [0,0,29,0],
    [0,0,30,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,18],
    [0,0,0,19],
    [0,0,0,0],
    [0,0,0,21],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,28],
    [0,0,0,0],
    [0,0,14,0],
    [0,0,15,0],
    [0,12,0,0],
    [0,0,0,0],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,20,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,14,18],
    [0,0,15,19],
    [0,12,0,20],
    [0,0,0,21],
    [0,0,18,0],
    [0,0,19,0],
    [0,0,20,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,28],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,11],
    [0,0,0,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,14,0],
    [0,0,15,0],
    [0,12,0,0],
    [0,0,0,0],
    [0,0,18,0],
    [0,0,19,11],
    [0,0,20,12],
    [0,0,0,13],
    [0,0,0,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,18],
    [0,0,0,19],
    [0,0,0,0],
    [0,0,0,21],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,24],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,28],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,14,0],
    [0,0,15,0],
    [0,12,0,0],
    [0,0,0,11],
    [0,0,18,12],
    [0,0,19,13],
    [0,0,20,14],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,20],
    [0,0,0,21],
    [0,0,28,0],
    [0,0,29,0],
    [0,0,0,0],
    [0,0,0,25],
    [0,0,0,26],
    [0,0,0,27],
    [0,0,0,28],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,32],
    [0,0,0,33],
    [0,0,0,0],
    [0,0,0,35],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,14,38],
    [0,0,15,39],
    [0,12,0,40],
    [0,0,0,41],
    [0,0,18,42],
    [0,0,19,0],
    [0,0,20,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0],
    [0,0,0,0]]

def wheel10Cut (b : Bool) (r p : ℕ) : ℕ :=
  ((wheel10Cuts b).getD r []).getD (if p=2 then 0 else if p=3 then 1 else if p=5 then 2 else 3) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Bounded representatives and actual greedy-prefix witnesses certify
all four owner rows, with no assertion about a tail beyond the cut. -/
theorem wheel10_finite_certificate :
    ∀ (b : Bool) (r : Fin 210) (p : ℕ), p∈wheel10Primes →
      let n := 210+r.val
      let L := wheel10Cut b r.val p
      L≤42 ∧ (if L=0 then ∃ c∈greedyPrefix b n 10, p∣n-c
        else ∀ a : Fin 43, 10<a.val → p≤a.val → a.val<L → p∣n-a.val →
          ∃ q∈wheel10Primes, q∣n-a.val ∧
            (q<p ∨ ∃ c∈greedyPrefix b n 10, q∣n-c)) := by
  suffices h : ∀ (b : Bool) (r : Fin 210), ∀ p∈wheel10Primes,
      let n := 210+r.val
      let L := wheel10Cut b r.val p
      L≤42 ∧ (if L=0 then ∃ c∈greedyPrefix b n 10, p∣n-c
        else ∀ a : Fin 43, 10<a.val → p≤a.val → a.val<L → p∣n-a.val →
          ∃ q∈wheel10Primes, q∣n-a.val ∧
            (q<p ∨ ∃ c∈greedyPrefix b n 10, q∣n-c)) from h
  decide +kernel

/-- Filter the literal finite prefix by a finite prime cover. Keeping D
symbolic avoids reducing the greedy recursion at a large concrete cutoff
during the cast proof. -/
def wheelPrefixRat (b : Bool) (n D : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ a ∈ (greedyPrefix b n D).filter (fun a => 0<a ∧
    ∃ p∈S, p≤a ∧ p∣n-a), 1/(a:ℚ)

theorem wheelPrefixRat_cast (b : Bool) (n D : ℕ) (S : Finset ℕ)
    (hS : ∀ p∈S, p.Prime)
    (hcovers : ∀ p : ℕ, p.Prime → p≤D → p∈S) :
    (wheelPrefixRat b n D S:ℝ)=finiteProperPrefix b n D := by
  classical
  have hset : (greedyPrefix b n D).filter (fun a => 0<a ∧
      ∃ p∈S, p≤a ∧ p∣n-a) =
      (greedyPrefix b n D).filter (fun a => 0<a ∧ Proper n a) := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      obtain ⟨hpre,hpos,p,hp,hpa,hpd⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨hpre,hpos,?_⟩
      exact ⟨p,hS p hp,hpa,hpd⟩
    · intro ha
      obtain ⟨hpre,hpos,hproper⟩ := Finset.mem_filter.mp ha
      obtain ⟨p,hp,hpa,hpd⟩ := hproper
      have haD := prefix_elem_le b n D a hpre
      exact Finset.mem_filter.mpr ⟨hpre,hpos,p,hcovers p hp (hpa.trans haD),hpa,hpd⟩
  unfold wheelPrefixRat finiteProperPrefix
  rw [hset]
  push_cast
  rfl

def wheel10PrefixRat (b : Bool) (r : ℕ) : ℚ :=
  wheelPrefixRat b (210+r) 10 wheel10Primes

theorem wheel10PrefixRat_cast (b : Bool) (r : ℕ) :
    (wheel10PrefixRat b r:ℝ)=finiteProperPrefix b (210+r) 10 :=
  wheelPrefixRat_cast b (210+r) 10 wheel10Primes
    (fun _ hp => (wheel10_prime_dvd hp).1)
    (fun _ hp h => wheel10_covers hp h)

def wheel10Tariff (b : Bool) (r : ℕ) : ℚ :=
  wheel10PrefixRat b r + ∑ p ∈ wheel10Primes, 1/(wheel10Cut b r p:ℚ)

/-- Transfer every checked representative row to the actual endpoint,
including the zero tariff for an already spent prime. -/
theorem wheel10_row_bound (b : Bool) {n : ℕ} (hn : 10<n)
    (p : ℕ) (hp : p∈wheel10Primes) :
    (∑ a ∈ lateOwnerOffsets b n 10 p,1/(a:ℝ)) ≤
      (1/(wheel10Cut b (n%210) p:ℚ):ℝ) := by
  let r : Fin 210 := ⟨n%210,Nat.mod_lt _ (by decide)⟩
  let n' := 210+r.val
  let L := wheel10Cut b r.val p
  have hmod : n ≡ n' [MOD 210] := by simp [Nat.ModEq,n',r]
  have hM : ∀ q : ℕ, q.Prime → q≤10 → q∣210 :=
    fun q hq hqd => (wheel10_prime_dvd (wheel10_covers hq hqd)).2
  obtain ⟨hprime,hpM⟩ := wheel10_prime_dvd hp
  have hcert := wheel10_finite_certificate b r p hp
  change L≤42 ∧ (if L=0 then ∃ c∈greedyPrefix b n' 10, p∣n'-c
    else ∀ a : Fin 43, 10<a.val → p≤a.val → a.val<L → p∣n'-a.val →
      ∃ q∈wheel10Primes, q∣n'-a.val ∧
        (q<p ∨ ∃ c∈greedyPrefix b n' 10, q∣n'-c)) at hcert
  obtain ⟨hL,hcert⟩ := hcert
  change _ ≤ (1/(L:ℚ):ℝ)
  by_cases hz : L=0
  · rw [ite_eq_left hz] at hcert
    rw [lateOwner_eq_empty_of_rep_spent b n n' 10 210 p hn
      (by dsimp [n']; omega) hprime hpM hM hmod hcert]
    simp [hz]
  · rw [ite_eq_right hz] at hcert
    have hbound := lateOwner_weight_le_wheel_rep b n n' 10 210 p L hn
      (by dsimp [n']; omega) hprime hpM (by omega)
      (by dsimp [n']; omega) hM hmod (by
        intro a haD hpa haL hpd
        obtain ⟨q,hq,hqd,havoid⟩ := hcert ⟨a,by omega⟩ haD hpa haL hpd
        exact ⟨q,(wheel10_prime_dvd hq).1,(wheel10_prime_dvd hq).2,hqd,havoid⟩)
    push_cast
    exact hbound

/-- The actual four-owner cost is bounded by an exact rational,
210-periodic function of the endpoint after the first ten values. -/
theorem wheel10_actual_bound (b : Bool) {n : ℕ} (hn : 10<n) :
    ownerPart n wheel10Primes (translates b n) ≤ (wheel10Tariff b (n%210):ℝ) := by
  have hmod : n ≡ 210+n%210 [MOD 210] := by simp [Nat.ModEq]
  have hM : ∀ q : ℕ, q.Prime → q≤10 → q∣210 :=
    fun q hq hqd => (wheel10_prime_dvd (wheel10_covers hq hqd)).2
  have hpref : truncatedProperSum b n 10 = (wheel10PrefixRat b (n%210):ℝ) := by
    rw [wheel10PrefixRat_cast,←finiteProperPrefix_eq_truncated b hn]
    exact finiteProperPrefix_wheel b hn (by omega) hM hmod
  calc
    _ ≤ truncatedProperSum b n 10 +
        ∑ p ∈ wheel10Primes, ∑ a ∈ lateOwnerOffsets b n 10 p,1/(a:ℝ) :=
      actual_ownerPart_le_prefix_add_rows b n 10 wheel10Primes
    _ ≤ (wheel10PrefixRat b (n%210):ℝ) +
        ∑ p ∈ wheel10Primes,(1/(wheel10Cut b (n%210) p:ℚ):ℝ) := by
      rw [hpref]
      exact add_le_add (le_refl _) (Finset.sum_le_sum (wheel10_row_bound b hn))
    _ = (wheel10Tariff b (n%210):ℝ) := by
      unfold wheel10Tariff
      push_cast
      rfl

end FCReference.Erdos460
#print axioms FCReference.Erdos460.wheel10_prime_dvd
#print axioms FCReference.Erdos460.wheel10_covers
#print axioms FCReference.Erdos460.wheel10_finite_certificate
#print axioms FCReference.Erdos460.wheel10PrefixRat_cast
#print axioms FCReference.Erdos460.wheel10_row_bound
#print axioms FCReference.Erdos460.wheel10_actual_bound

namespace FCReference.Erdos460
open _root_.Erdos460.PrefixMask _root_.Erdos460.CutoffOptimizer
open Filter _root_.Erdos460.ElementaryDyadic _root_.SvyableDepthTariff
open scoped Topology
noncomputable def wheel10Majorant (b : Bool) (n : ℕ) : ℝ :=
  if 10<n then (wheel10Tariff b (n%210):ℝ)
  else ownerPart n wheel10Primes (translates b n)

theorem wheel10Majorant_ge (b : Bool) (n : ℕ) :
    ownerPart n wheel10Primes (translates b n) ≤ wheel10Majorant b n := by
  unfold wheel10Majorant
  split
  · exact wheel10_actual_bound b ‹10<n›
  · exact le_rfl

def wheel10AverageRat (b : Bool) : ℚ :=
  (∑ i∈range 210, wheel10Tariff b i)/210

theorem wheel10Majorant_tendsto (b : Bool) :
    Tendsto (fun N : ℕ => (∑ n∈Icc 1 N,wheel10Majorant b n)/(N:ℝ))
      atTop (𝓝 (wheel10AverageRat b:ℝ)) := by
  have h := rangeMean_tendsto_periodAverage (fun n => wheel10Majorant b (n+1))
    209 210 (by decide) (by
      intro n hn
      have h1 : 10<n+1 := by omega
      have h2 : 10<n+210+1 := by omega
      have he : (n+210+1)%210=(n+1)%210 := by omega
      change wheel10Majorant b (n+210+1)=wheel10Majorant b (n+1)
      unfold wheel10Majorant
      rw [ite_eq_left h2,ite_eq_left h1,he])
  have hs : (∑ i∈range 210,wheel10Majorant b (209+i+1)) =
      ((∑ i∈range 210,wheel10Tariff b i : ℚ):ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h10 : 10<209+i+1 := by omega
    have hmod : (209+i+1)%210=i := by omega
    unfold wheel10Majorant
    rw [ite_eq_left h10,hmod]
  have heq : (fun N : ℕ => (∑ n∈Icc 1 N,wheel10Majorant b n)/(N:ℝ)) =
      (fun N : ℕ => (∑ n∈range N,wheel10Majorant b (n+1))/(N:ℝ)) := by
    funext N
    have ht : Finset.Icc 1 N=Finset.Ico 1 (N+1) := by
      ext n
      simp only [mem_Icc,mem_Ico]
      omega
    rw [ht,Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [heq]
  rw [hs] at h
  unfold wheel10AverageRat
  push_cast
  push_cast at h
  exact h

private theorem sum_range_blocks (f : ℕ → ℚ) (k len : ℕ) :
    (∑ i∈range (k*len),f i) = ∑ j∈range k, ∑ i∈range len,f (j*len+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

def wheel10Block (b : Bool) (j : ℕ) : ℚ :=
  ∑ i∈range 10,wheel10Tariff b (j*10+i)

def wheel10BlockTarget (b : Bool) (j : ℕ) : ℚ :=
  (if b then [89459/72072, 400963/360360, 1162669/1662804, 1383971/1412775, 40060847/56812470, 734651/1205820, 813081/680680, 2622007/2825550, 59923/71060, 28039/32760, 7988311/6126120, 4366726477/5736673800, 499/504, 352607/360360, 850059/923780, 11815957/10674300, 75121/98280, 850059/923780, 7876909/9336600, 42410537243/48547830240, 363339169/681749640]
   else [1658219/360360, 120803/27720, 562117/155610, 1039063/245700, 1722249029/433840680, 105653/30450, 3398233/760760, 1027363/245700, 981017/263340, 141763/32760, 530813/120120, 4870127/1333800, 10783/2520, 1536383/360360, 13261091/3423420, 1118329/259350, 4489/1080, 12772031/3423420, 29349317/7125300, 1221089/300960, 86947489/25520040]).getD j 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wheel10Block_eval (b : Bool) (j : Fin 21) :
    wheel10Block b j.val=wheel10BlockTarget b j.val := by
  cases b <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wheel10AverageRat_eval (b : Bool) : wheel10AverageRat b =
    if b then (839632315219139381:ℚ)/9200527969062830400
    else (707561895707773:ℚ)/1743779229192000 := by
  have hs : (∑ j∈range 21,wheel10Block b j) =
      ∑ j∈range 21,wheel10BlockTarget b j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact wheel10Block_eval b ⟨j,mem_range.mp hj⟩
  unfold wheel10AverageRat
  rw [show (210:ℕ)=21*10 by decide,sum_range_blocks]
  change (∑ j∈range 21,wheel10Block b j)/210=_
  rw [hs]
  cases b <;> decide +kernel

theorem wheel10_removed_limit :
    (∑ p∈wheel10Primes,limitingRowCharge (primeResidual p) p (densityCutoff p)) =
      (725419242731:ℝ)/702742540500 := by
  have hs : (range 8).filter Nat.Prime = wheel10Primes := by decide
  calc
    _ = limitingPrefix 8 := by
      unfold limitingPrefix
      rw [hs]
    _ = _ := limitingPrefix_eight

theorem actualProperMean_wheel10_strict (b : Bool) :
    ∃ μ : ℝ, Tendsto (actualProperMean b) atTop (𝓝 μ) ∧
      μ < (if b then (477:ℝ)/500 else 1269/1000) := by
  have hS : wheel10Primes ⊆ (range (bandBase (1+1))).filter Nat.Prime := by decide
  obtain ⟨μ,hμ,hbound⟩ := actualProperMean_limit_le_of_owner_tariff b wheel10Primes 1
    (by decide) hS (wheel10Majorant b) (wheel10AverageRat b:ℝ)
    (wheel10Majorant_ge b) (wheel10Majorant_tendsto b)
  refine ⟨μ,hμ,?_⟩
  rw [wheel10_removed_limit] at hbound
  cases b <;> rw [wheel10AverageRat_eval] at hbound <;> norm_num at hbound ⊢ <;> linarith
end FCReference.Erdos460

#print axioms FCReference.Erdos460.wheelPrefixRat_cast
#print axioms FCReference.Erdos460.wheel10Majorant_ge
#print axioms FCReference.Erdos460.wheel10Majorant_tendsto
#print axioms FCReference.Erdos460.wheel10Block_eval
#print axioms FCReference.Erdos460.wheel10AverageRat_eval
#print axioms FCReference.Erdos460.wheel10_removed_limit
#print axioms FCReference.Erdos460.actualProperMean_wheel10_strict
