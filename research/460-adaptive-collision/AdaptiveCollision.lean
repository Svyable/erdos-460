/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Adaptive sieve collision budget and exact conditioned thinning controls.
-/
module
public import Mathlib
@[expose] public section

namespace AdaptiveCollision
open Finset

def orderedPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun ab => ab.1 < ab.2)

def collisions (S : Finset ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (orderedPairs S).filter (fun ab => p ∣ ab.2-ab.1)

theorem large_prime_unique {K a b p q : ℕ}
    (hab : a < b) (hshort : b-a < K*K)
    (hp : p.Prime) (hq : q.Prime) (hKp : K ≤ p) (hKq : K ≤ q)
    (hpd : p ∣ b-a) (hqd : q ∣ b-a) : p=q := by
  by_contra hne
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hd := hc.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle := Nat.le_of_dvd (by omega : 0 < b-a) hd
  have hmul := Nat.mul_le_mul hKp hKq
  omega

theorem adaptive_pair_budget (S P : Finset ℕ) (K : ℕ)
    (T : ℕ → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → b-a < K*K)
    (hT : ∀ p ∈ P, T p ⊆ S) :
    (∑ p ∈ P, (collisions (T p) p).card) ≤ (orderedPairs S).card := by
  classical
  let F := P.sigma (fun p => collisions (T p) p)
  have hmaps (z : Sigma (fun _ : ℕ => ℕ × ℕ)) (hz : z ∈ F) :
      z.2 ∈ orderedPairs S := by
    obtain ⟨hp,hz'⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hpair,_⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hpair
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT z.1 hp ha,hT z.1 hp hb⟩,hlt⟩
  have hinj : Set.InjOn (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) F := by
    intro x hx y hy hxy
    obtain ⟨p,ab⟩ := x
    obtain ⟨q,cd⟩ := y
    change ab=cd at hxy
    subst cd
    obtain ⟨hp,hp'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq,hq'⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hab,hpd⟩ := Finset.mem_filter.mp hp'
    have hqd := (Finset.mem_filter.mp hq').2
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp (hmaps ⟨p,ab⟩ hx)
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    have he := large_prime_unique hlt (hS ab.1 ha ab.2 hb hlt)
      (hP p hp).1 (hP q hq).1 (hP p hp).2 (hP q hq).2 hpd hqd
    subst q
    rfl
  have hc := Finset.card_le_card_of_injOn
    (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) hmaps hinj
  simpa [F,Finset.card_sigma] using hc

theorem adaptive_weighted_pair_budget (S P : Finset ℕ) (K : ℕ)
    (T : ℕ → Finset ℕ) (w : ℕ × ℕ → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → b-a < K*K)
    (hT : ∀ p ∈ P, T p ⊆ S) :
    (∑ p ∈ P, ∑ z ∈ collisions (T p) p, w z) ≤ ∑ z ∈ orderedPairs S, w z := by
  classical
  let F := P.sigma (fun p => collisions (T p) p)
  have hmaps (z : Sigma (fun _ : ℕ => ℕ × ℕ)) (hz : z ∈ F) :
      z.2 ∈ orderedPairs S := by
    obtain ⟨hp,hz'⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hpair,_⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hpair
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT z.1 hp ha,hT z.1 hp hb⟩,hlt⟩
  have hinj : Set.InjOn (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) F := by
    intro x hx y hy hxy
    obtain ⟨p,ab⟩ := x
    obtain ⟨q,cd⟩ := y
    change ab=cd at hxy
    subst cd
    obtain ⟨hp,hp'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq,hq'⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hab,hpd⟩ := Finset.mem_filter.mp hp'
    have hqd := (Finset.mem_filter.mp hq').2
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp (hmaps ⟨p,ab⟩ hx)
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    have he := large_prime_unique hlt (hS ab.1 ha ab.2 hb hlt)
      (hP p hp).1 (hP q hq).1 (hP p hp).2 (hP q hq).2 hpd hqd
    subst q
    rfl
  calc
    _ = ∑ z ∈ F, w z.2 := by rw [show F = P.sigma (fun p => collisions (T p) p) by rfl, Finset.sum_sigma]
    _ = ∑ z ∈ F.image (fun z => z.2), w z := by
      exact (Finset.sum_image hinj).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact hmaps x hx
      · intro z _ _
        exact hw z

theorem adaptive_discounted_collision_budget (S P : Finset ℕ) (K : ℕ)
    (hK : 0 < K) (T : ℕ → Finset ℕ) (w : ℕ × ℕ → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hP : ∀ p ∈ P, p.Prime ∧ K ≤ p)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → b-a < K*K)
    (hT : ∀ p ∈ P, T p ⊆ S) :
    (∑ p ∈ P, (1/(p:ℝ)) * ∑ z ∈ collisions (T p) p, w z) ≤
      (1/(K:ℝ)) * ∑ z ∈ orderedPairs S, w z := by
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  calc
    _ ≤ ∑ p ∈ P, (1/(K:ℝ)) * ∑ z ∈ collisions (T p) p, w z := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le hKr (by exact_mod_cast (hP p hp).2))
        (Finset.sum_nonneg (fun z _ => hw z))
    _ = (1/(K:ℝ)) * ∑ p ∈ P, ∑ z ∈ collisions (T p) p, w z := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (adaptive_weighted_pair_budget S P K T w hw hP hS hT) (by positivity)


def conditionalSurvivors : Finset ℕ :=
  (Finset.Icc 23 37).filter (fun d => d % 2 ≠ 0 ∧ d % 3 ≠ 0 ∧ d % 5 ≠ 0)

def remaining (r : ℕ) : ℕ :=
  (conditionalSurvivors.filter (fun d => d % 7 ≠ r)).card

theorem exact_control : conditionalSurvivors = {23,29,31,37} := by decide

theorem lower_mgf_falsifier :
    (∑ r ∈ Finset.range 7, (1/2:ℚ)^(remaining r))/7 >
      (1/7 + (6/7:ℚ)*(1/2))^4 := by
  have h0 : remaining 0=4 := by decide
  have h1 : remaining 1=3 := by decide
  have h2 : remaining 2=2 := by decide
  have h3 : remaining 3=3 := by decide
  have h4 : remaining 4=4 := by decide
  have h5 : remaining 5=4 := by decide
  have h6 : remaining 6=4 := by decide
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5,h6]

theorem conditional_variance_falsifier :
    (∑ r ∈ Finset.range 7, ((remaining r:ℚ)-24/7)^2)/7 = 26/49 ∧
      (26/49:ℚ) > 4*(6/7)*(1/7) := by
  have h0 : remaining 0=4 := by decide
  have h1 : remaining 1=3 := by decide
  have h2 : remaining 2=2 := by decide
  have h3 : remaining 3=3 := by decide
  have h4 : remaining 4=4 := by decide
  have h5 : remaining 5=4 := by decide
  have h6 : remaining 6=4 := by decide
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5,h6]

end AdaptiveCollision

#print axioms AdaptiveCollision.large_prime_unique
#print axioms AdaptiveCollision.adaptive_pair_budget
#print axioms AdaptiveCollision.adaptive_weighted_pair_budget
#print axioms AdaptiveCollision.adaptive_discounted_collision_budget
#print axioms AdaptiveCollision.exact_control
#print axioms AdaptiveCollision.lower_mgf_falsifier
#print axioms AdaptiveCollision.conditional_variance_falsifier
