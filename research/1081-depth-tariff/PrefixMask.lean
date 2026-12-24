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
open _root_.Erdos460.SvyableDepthTariff

theorem actualProperMean_dist_truncated (b : Bool) (D J N : ℕ) (hN : 4 ≤ N) :
    dist (actualProperMean b N) (truncatedProperMean b D N) ≤
      ((2+2*roughBandConstant*((J:ℝ)+2))*(1/2:ℝ)^J) +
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
  have hC := (Metric.cauchySeq_iff.mp (hc.cauchySeq)) (ε/3) (by positivity)
  obtain ⟨M,hM⟩ := hC
  refine ⟨max N M,?_⟩
  intro m hm n hn
  have h₁ := hN m ((le_max_left _ _).trans hm)
  have h₂ := hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have h₃ := hN n ((le_max_left _ _).trans hn)
  have h₄ := dist_triangle (u m) (v D m) (u n)
  have h₅ := dist_triangle (v D m) (v D n) (u n)
  rw [dist_comm (v D n) (u n)] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end FCReference.Erdos460
#print axioms FCReference.Erdos460.properSum_sub_truncated
#print axioms FCReference.Erdos460.actualProperMean_sub_truncated
#print axioms FCReference.Erdos460.actualProperMean_dist_truncated
#print axioms FCReference.Erdos460.converges_of_uniform_eventual_approximation
