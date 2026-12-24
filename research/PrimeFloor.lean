/-
Copyright 2026 Sven Hardy Benson
Released under the MIT license of this repository.
Finite transport for a written prime-window floor; analytic supply is an explicit premise.
-/
module
public import ProblemSpec
@[expose] public section
open scoped BigOperators
namespace Erdos460.PrimeFloor
open Finset Filter

/-- Positive prime translates in a half-open offset band, on the rough side. -/
def primeBand (n L U : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun m => m.Prime ∧ L ≤ n-m ∧ n-m < U ∧ n-m < m

theorem primeBand_subset (n L U : ℕ) : primeBand n L U ⊆ roughSet n := by
  classical
  intro m hm
  obtain ⟨hmem,hp,_,_,hr⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hmem,Or.inr ?_⟩
  intro p hprime hd
  have he := (hp.dvd_iff_eq hprime.ne_one).mp hd
  omega

theorem primeBand_disjoint (n L M U : ℕ) :
    Disjoint (primeBand n L M) (primeBand n M U) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have ha := (Finset.mem_filter.mp h1).2
  have hb := (Finset.mem_filter.mp h2).2
  omega

theorem primeBand_weight_ge (n L U : ℕ) (hU : 0 < U) :
    ((primeBand n L U).card:ℝ)/(U:ℝ) ≤ weight n (primeBand n L U) := by
  unfold weight
  have hUr : 0 < (U:ℝ) := by exact_mod_cast hU
  calc
    _ = ∑ _m ∈ primeBand n L U, (1/(U:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm',_,_,hu,_⟩ := Finset.mem_filter.mp hm
      have hmn := (Finset.mem_Ico.mp hm').2
      apply one_div_le_one_div_of_le
      · exact_mod_cast Nat.sub_pos_of_lt hmn
      · exact_mod_cast hu.le

/-- All genuinely composite rough translates occur below the square-root offset. -/
theorem composite_offset_sq {n m : ℕ} (hm : m∈roughSet n)
    (hm1 : 1 < m) (hnp : ¬m.Prime) : (n-m)^2 < m := by
  classical
  have hR := (Finset.mem_filter.mp hm).2
  have hp := Nat.minFac_prime (show m≠1 by omega)
  have hlt := (hR.resolve_left (by omega)) m.minFac hp (Nat.minFac_dvd m)
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide)) (Nat.minFac_sq_le_self (by omega) hnp)

/-- Beyond the cube-root offset, a nonunit composite rough translate is exactly two primes,
each greater than the offset. -/
theorem semiprime_of_rough_cube {n m : ℕ} (hm : m∈roughSet n)
    (hm1 : 1 < m) (hnp : ¬m.Prime) (hcube : n ≤ (n-m)^3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q ∧ n-m<p ∧ n-m<q := by
  classical
  have hmem := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  have hR := (Finset.mem_filter.mp hm).2
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨q,hpq⟩ := hpd
  have hq1 : q≠1 := by
    intro hq
    rw [hq,mul_one] at hpq
    exact hnp (hpq ▸ hp)
  have hqpos : 0<q := by
    by_contra! h
    rw [show q=0 by omega,mul_zero] at hpq
    omega
  have hpl := (hR.resolve_left (by omega)) p hp (by rw [hpq]; exact dvd_mul_right p q)
  have hqprime : q.Prime := by
    by_contra hnot
    have hqf := Nat.minFac_prime hq1
    have hqd : q.minFac ∣ m := dvd_trans (Nat.minFac_dvd q) (by rw [hpq]; exact dvd_mul_left q p)
    have hql := (hR.resolve_left (by omega)) q.minFac hqf hqd
    have hqs := Nat.minFac_sq_le_self hqpos hnot
    have hds : (n-m)^2 < q := lt_of_lt_of_le (Nat.pow_lt_pow_left hql (by decide)) hqs
    have hprod : (n-m)^3 < p*q := by
      rw [pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_lt_of_lt hds hpl
    omega
  refine ⟨p,q,hp,hqprime,hpq,hpl,?_⟩
  exact (hR.resolve_left (by omega)) q hqprime (hpq ▸ dvd_mul_left q p)

/-- Distinct fixed anchors can be kept while adding two remote prime bands. -/
theorem anchor_plus_bands (n L M U : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ roughSet n) (hLM : L ≤ M)
    (hA : ∀ m∈A, n-m < L) :
    weight n A + weight n (primeBand n L M) + weight n (primeBand n M U) ≤
      ProblemSpec.forcedWeight n := by
  classical
  have hd1 : Disjoint A (primeBand n L M) := by
    rw [Finset.disjoint_left]
    intro m hm hmb
    exact (not_lt_of_ge (Finset.mem_filter.mp hmb).2.2.1) (hA m hm)
  have hd2 : Disjoint (A ∪ primeBand n L M) (primeBand n M U) := by
    rw [Finset.disjoint_left]
    intro m hm hmb
    rcases Finset.mem_union.mp hm with ha|hb
    · have hlow := (Finset.mem_filter.mp hmb).2.2.1
      have hA' := hA m ha
      omega
    · exact Finset.disjoint_left.mp (primeBand_disjoint n L M U) hb hmb
  unfold weight ProblemSpec.forcedWeight
  rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (Finset.union_subset hsub (primeBand_subset n L M)) (primeBand_subset n M U))
    (fun m _ _ => by positivity)
theorem one_plus_bands (n L M U : ℕ)
    (hn : 2 ≤ n) (hL : 2 ≤ L) (hLM : L ≤ M) :
    1 + weight n (primeBand n L M) + weight n (primeBand n M U) ≤
      ProblemSpec.forcedWeight n := by
  classical
  let A : Finset ℕ := {n-1}
  have hA : A ⊆ roughSet n := by
    intro m hm
    have he : m=n-1 := Finset.mem_singleton.mp hm
    subst m
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  have hsmall : ∀ m∈A, n-m<L := by
    intro m hm
    have := Finset.mem_singleton.mp hm
    omega
  have hweight : weight n A = 1 := by
    unfold weight
    simp [A,show n-(n-1)=1 by omega]
  have h := anchor_plus_bands n L M U A hA hLM hsmall
  rw [hweight] at h
  exact h

/-- Abstract analytic boundary: the two bands can be chosen separately
for each requested precision. Their prime contributions must be simultaneous
at every sufficiently late actual endpoint. -/
theorem eventual_floor_of_two_band_supply (c₁ c₂ : ℝ)
    (hsupply : ∀ e : ℝ, 0 < e → ∃ L M U : ℕ → ℕ,
      ∀ᶠ n : ℕ in atTop,
        2 ≤ L n ∧ L n ≤ M n ∧
        c₁-e ≤ weight n (primeBand n (L n) (M n)) ∧
        c₂-e ≤ weight n (primeBand n (M n) (U n))) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
      1+c₁+c₂-e ≤ ProblemSpec.forcedWeight n := by
  intro e he
  obtain ⟨L,M,U,h⟩ := hsupply (e/2) (by positivity)
  filter_upwards [h,Filter.eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hf := one_plus_bands n (L n) (M n) (U n) hn2 hn.1 hn.2.1
  linarith only [hf,hn.2.2.1,hn.2.2.2]

/-- This specialization deliberately exposes the BHP and Guth–Maynard
analytic supply, rather than taking it as an axiom. -/
theorem floor_3449_of_supply
    (hsupply : ∀ e : ℝ, 0 < e → ∃ L M U : ℕ → ℕ,
      ∀ᶠ n : ℕ in atTop,
        2 ≤ L n ∧ L n ≤ M n ∧
        (9/2400:ℝ)-e ≤ weight n (primeBand n (L n) (M n)) ∧
        (13/30:ℝ)-e ≤ weight n (primeBand n (M n) (U n))) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
      (3449/2400:ℝ)-e ≤ ProblemSpec.forcedWeight n := by
  have h := eventual_floor_of_two_band_supply (9/2400) (13/30) hsupply
  simpa only [show (1:ℝ)+9/2400+13/30=3449/2400 by norm_num] using h

/-- A product of two primes need not be rough at the offset, even if the
smaller factor equals the offset. -/
theorem P2_not_rough_control : ¬ Rough 35 5 := by
  intro h
  have hr := h.resolve_left (by decide)
  have hh := hr 5 (by decide) (by decide)
  omega

theorem rough_cube_iff_prime_or_semiprime {n m : ℕ}
    (hm : 1 < m) (hmn : m < n) (hcube : n ≤ (n-m)^3) :
    Rough m (n-m) ↔
      (m.Prime ∧ (n - m) < m) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q ∧ (n-m) < p ∧ (n-m) < q) := by
  classical
  constructor
  · intro hr
    by_cases hp : m.Prime
    · exact Or.inl ⟨hp,(hr.resolve_left (by omega)) m hp (dvd_refl m)⟩
    · exact Or.inr (semiprime_of_rough_cube
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hr⟩)
        hm hp hcube)
  · rintro (⟨hp,hlt⟩|⟨p,q,hp,hq,he,hpL,hqL⟩)
    · refine Or.inr fun r hr hd => ?_
      have he := (hp.dvd_iff_eq hr.ne_one).mp hd
      omega
    · refine Or.inr fun r hr hd => ?_
      rw [he] at hd
      rcases hr.dvd_mul.mp hd with h|h
      · have he := (hp.dvd_iff_eq hr.ne_one).mp h
        omega
      · have he := (hq.dvd_iff_eq hr.ne_one).mp h
        omega

theorem primeBand_union (n L M U : ℕ) (hLM : L ≤ M) (hMU : M ≤ U) :
    primeBand n L M ∪ primeBand n M U = primeBand n L U := by
  ext p
  simp only [Finset.mem_union,primeBand,Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro (⟨h,hp,hl,hm,hr⟩|⟨h,hp,hm,hu,hr⟩)
    · exact ⟨h,hp,hl,by omega,hr⟩
    · exact ⟨h,hp,by omega,hu,hr⟩
  · rintro ⟨h,hp,hl,hu,hr⟩
    by_cases hmid : n-p < M
    · exact Or.inl ⟨h,hp,hl,hmid,hr⟩
    · exact Or.inr ⟨h,hp,by omega,hu,hr⟩

theorem primeBand_add (n L M U : ℕ) (hLM : L ≤ M) (hMU : M ≤ U) :
    weight n (primeBand n L M) + weight n (primeBand n M U) =
      weight n (primeBand n L U) := by
  unfold weight
  rw [←Finset.sum_union (primeBand_disjoint n L M U),primeBand_union n L M U hLM hMU]

theorem shell_weights_eq (n J : ℕ) (b : ℕ→ℕ) (hb : Monotone b) :
    (∑ j ∈ range J, weight n (primeBand n (b j) (b (j+1)))) =
      weight n (primeBand n (b 0) (b J)) := by
  induction J with
  | zero =>
    have hz : primeBand n (b 0) (b 0) = ∅ := by
      ext m
      simp only [primeBand,Finset.mem_filter,Finset.mem_Ico,Finset.notMem_empty,iff_false]
      omega
    simp [hz,weight]
  | succ J ih =>
    rw [Finset.sum_range_succ,ih,primeBand_add n (b 0) (b J) (b (J+1))
        (hb (Nat.zero_le J)) (hb (Nat.le_succ J))]

/-- Exact lower transfer from a finite grid of prime-counting intervals. -/
theorem anchor_plus_shell_counts (n J : ℕ) (b : ℕ→ℕ) (hb : Monotone b)
    (h2 : 2 ≤ b 0) (hn : 2 ≤ n) :
    1 + ∑ j ∈ range J, ((primeBand n (b j) (b (j+1))).card:ℝ)/(b (j+1):ℝ) ≤
      ProblemSpec.forcedWeight n := by
  have hh : ∑ j ∈ range J, ((primeBand n (b j) (b (j+1))).card:ℝ)/(b (j+1):ℝ) ≤
      ∑ j ∈ range J, weight n (primeBand n (b j) (b (j+1))) := by
    apply Finset.sum_le_sum
    intro j _
    exact primeBand_weight_ge n (b j) (b (j+1)) (by have := hb (Nat.zero_le (j+1)); omega)
  rw [shell_weights_eq n J b hb] at hh
  have h := one_plus_bands n (b 0) (b J) (b J) hn h2 (hb (Nat.zero_le J))
  have hz : primeBand n (b J) (b J) = ∅ := by
    ext m
    simp only [primeBand,Finset.mem_filter,Finset.mem_Ico,Finset.notMem_empty,iff_false]
    omega
  rw [hz,show weight n ∅=0 by simp [weight],add_zero] at h
  linarith only [hh,h]

end Erdos460.PrimeFloor


#print axioms Erdos460.PrimeFloor.primeBand_subset
#print axioms Erdos460.PrimeFloor.primeBand_disjoint
#print axioms Erdos460.PrimeFloor.primeBand_weight_ge
#print axioms Erdos460.PrimeFloor.composite_offset_sq
#print axioms Erdos460.PrimeFloor.semiprime_of_rough_cube
#print axioms Erdos460.PrimeFloor.anchor_plus_bands
#print axioms Erdos460.PrimeFloor.one_plus_bands
#print axioms Erdos460.PrimeFloor.eventual_floor_of_two_band_supply
#print axioms Erdos460.PrimeFloor.floor_3449_of_supply
#print axioms Erdos460.PrimeFloor.P2_not_rough_control
#print axioms Erdos460.PrimeFloor.rough_cube_iff_prime_or_semiprime
#print axioms Erdos460.PrimeFloor.primeBand_union
#print axioms Erdos460.PrimeFloor.primeBand_add
#print axioms Erdos460.PrimeFloor.shell_weights_eq
#print axioms Erdos460.PrimeFloor.anchor_plus_shell_counts
