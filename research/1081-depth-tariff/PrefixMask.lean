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
