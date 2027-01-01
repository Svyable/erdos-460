module
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Erdős 460(i) and (iii) — uniform sparsity on arithmetic progressions

Partial result. See uniform_progressions and simultaneous_high for the conclusions.
Includes adapted code from Svyable/erdos-460, revision 62c0edca5bcef09456d441293ca37e829d07bea8.
MIT License, copyright 2026 Sven Hardy Benson, except where indicated.
-/

/-! ## PrimesLog -/
section

namespace Progression460
open Finset

/-- The prime factors of one integer spend at most its logarithm. -/
lemma row_log_le {m a : ℕ} (hm : m ∈ Ioc 0 a) :
    (∑ p ∈ Nat.primesLE a, if p ∣ m then Real.log p else 0) ≤ Real.log a := by
  let s := (Nat.primesLE a).filter fun p => p ∣ m
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h =>
    (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hd : (∏ p ∈ s, p) ∣ m :=
    Finset.prod_primes_dvd m (fun p h => (hp p h).prime) (fun _ h => (mem_filter.mp h).2)
  have hpos : 0 < ∏ p ∈ s, p := prod_pos (fun p h => (hp p h).pos)
  rw [← sum_filter]
  change ∑ p ∈ s, Real.log (p : ℝ) ≤ Real.log (a : ℝ)
  rw [← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (s := s)
      (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero), ← Nat.cast_prod]
  apply Real.log_le_log (by exact_mod_cast hpos)
  exact_mod_cast (Nat.le_of_dvd (mem_Ioc.mp hm).1 hd).trans (mem_Ioc.mp hm).2

lemma sum_primes_log (a : ℕ) (ha : 2 ≤ a) :
    (∑ p ∈ Nat.primesLE a, Real.log p / (p:ℝ)) ≤ 2 * Real.log a := by
  have htot : (∑ p ∈ Nat.primesLE a, ((a / p : ℕ) : ℝ) * Real.log p) ≤
      a * Real.log a := by
    have h := sum_le_sum (s := Ioc 0 a) fun m hm => row_log_le hm
    rw [sum_comm, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
    simp_rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul] at h
    exact h
  have hpos : 0 < (a : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE a, 2 * (((a / p : ℕ) : ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpa, hprime⟩ := Nat.mem_primesLE.mp hp
      have hpp := hprime.pos
      have h1 : p ≤ a / p * p := Nat.le_mul_of_pos_left p (Nat.div_pos hpa hpp)
      have h2 := Nat.lt_div_mul_add (a := a) hpp
      have h3 : a ≤ 2 * (a / p) * p := by rw [Nat.mul_assoc]; omega
      have h4 : (a:ℝ) / p ≤ 2 * ((a / p : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
        exact_mod_cast h3
      calc
        _ = ((a:ℝ) / p) * Real.log p := by ring
        _ ≤ _ := by
          rw [← mul_assoc 2]
          exact mul_le_mul_of_nonneg_right h4 (Real.log_natCast_nonneg p)
    _ ≤ _ := by
      rw [← mul_sum, mul_left_comm (a:ℝ) 2]
      exact mul_le_mul_of_nonneg_left htot (by norm_num)

end Progression460

end

/-! ## Harmonic -/
section

namespace Progression460

/-- Upper harmonic bound by adding one logarithmic increment at each step. -/
lemma harmonic_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ m ∈ Finset.Icc 1 x, (m : ℝ)⁻¹) ≤ 1 + Real.log x := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hm : (0 : ℝ) < ↑(n + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hm)
    rw [Real.log_div hn'.ne' hm.ne'] at hlog
    have hratio : (n : ℝ) / ↑(n + 1 : ℕ) - 1 = -(↑(n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_add_one]
      field_simp
      ring
    rw [hratio] at hlog
    have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hi, Finset.sum_insert (by simp)]
    linarith only [ih, hlog]

/-- Omitting the composite factors only increases the telescoping product
`∏_{2 ≤ m ≤ n} (1 - 1/m²) = (1 + 1/n) / 2`. -/
private lemma euler_bound (a : ℕ) (ha : 1 ≤ a) :
    (1 + (a : ℝ)⁻¹) / 2 ≤
      ∏ p ∈ Nat.primesLE a, ((1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)) := by
  induction a, ha using Nat.le_induction with
  | base =>
    simp only [Nat.primesLE_one, Finset.prod_empty, Nat.cast_one, inv_one]
    linarith
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hm : (1 : ℝ) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    let f := (1 - (↑(n + 1 : ℕ) : ℝ)⁻¹) * (1 + (↑(n + 1 : ℕ) : ℝ)⁻¹)
    have hf : 0 ≤ f := mul_nonneg
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm)) (by positivity)
    have htel : (1 + (↑(n + 1 : ℕ) : ℝ)⁻¹) / 2 = f * ((1 + (n : ℝ)⁻¹) / 2) := by
      dsimp [f]
      rw [Nat.cast_add_one]
      field_simp
      ring
    rw [Nat.primesLE_succ, htel]
    split
    · rw [Finset.prod_insert (Nat.notMem_primesLE n)]
      exact mul_le_mul_of_nonneg_left ih hf
    · have hf' : f ≤ 1 := by
        dsimp [f]
        linarith only [sq_nonneg ((↑(n + 1 : ℕ) : ℝ)⁻¹)]
      exact (mul_le_of_le_one_left (show 0 ≤ (1 + (n : ℝ)⁻¹) / 2 by positivity) hf').trans ih

lemma euler_lower (a : ℕ) (ha : 2 ≤ a) :
    (1 : ℝ) / 2 ≤ (∏ p ∈ Nat.primesLE a, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ Nat.primesLE a, (1 + (p : ℝ)⁻¹)) := by
  rw [← Finset.prod_mul_distrib]
  refine le_trans ?_ (euler_bound a (by omega))
  linarith only [show (0 : ℝ) ≤ (a : ℝ)⁻¹ by positivity]

end Progression460

end

/-! ## ElementaryV -/
section

/-! An elementary lower bound on the finite Euler product via the first
logarithmic moment of squarefree divisors. -/

namespace Progression460
open Finset

private def label (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private lemma label_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < label s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

private lemma label_inj {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (he : label s = label t) : s = t := by
  exact (Nat.primeFactors_prod hs).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod ht))

private lemma divisor_sum (s : Finset ℕ) :
    ∑ t ∈ s.powerset, (label t : ℝ)⁻¹ = ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  rw [Finset.prod_one_add]
  simp only [label, Nat.cast_prod, Finset.prod_inv_distrib]

private lemma log_moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ t ∈ s.powerset, Real.log (label t) * (label t : ℝ)⁻¹) ≤
      (∑ p ∈ s, Real.log p / (p : ℝ)) * ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp [label]
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self p s)
    have hps : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hsp : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlp : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast hpp.pos)
    let M := ∑ t ∈ s.powerset, Real.log (label t) * (label t : ℝ)⁻¹
    let Z := ∏ q ∈ s, (1 + (q : ℝ)⁻¹)
    let L := ∑ q ∈ s, Real.log q / (q : ℝ)
    have hz : 0 ≤ Z := Finset.prod_nonneg (fun q _ => by positivity)
    have hi : M ≤ L * Z := ih hps
    have hid : (∑ t ∈ (insert p s).powerset, Real.log (label t) * (label t : ℝ)⁻¹) =
        M + (p : ℝ)⁻¹ * (Real.log p * Z + M) := by
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · congr 1
        change _ = (p : ℝ)⁻¹ * (Real.log p * (∏ q ∈ s, (1 + (q : ℝ)⁻¹)) +
          ∑ t ∈ s.powerset, Real.log (label t) * (label t : ℝ)⁻¹)
        rw [← divisor_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hts := mem_powerset.mp ht
        have htp : p ∉ t := fun h => hp (hts h)
        have hlt : (label t : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (label_pos (fun q hq => hps q (hts hq))).ne'
        have he : label (insert p t) = p * label t := Finset.prod_insert htp
        rw [he, Nat.cast_mul, Real.log_mul hsp.ne' hlt, mul_inv_rev]
        ring
      · exact insert_erase_invOn.2.injOn.mono fun t ht =>
          notMem_mono (mem_powerset.mp ht) hp
      · exact disjoint_left.mpr fun t ht hu => by
          obtain ⟨u, _, rfl⟩ := mem_image.mp hu
          exact hp ((mem_powerset.mp ht) (mem_insert_self p u))
    rw [hid, Finset.sum_insert hp, Finset.prod_insert hp]
    change _ ≤ (Real.log p / (p : ℝ) + L) * ((1 + (p : ℝ)⁻¹) * Z)
    calc
      _ ≤ L * Z + (p : ℝ)⁻¹ * (Real.log p * Z + L * Z) := by
        exact add_le_add hi (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by positivity))
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        nlinarith only [show 0 ≤ Real.log p * (p : ℝ)⁻¹ ^ 2 * Z by positivity]

/-- Distinct squarefree divisors up to x fit in the corresponding harmonic sum. -/
private lemma short_divisors (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (x : ℕ) (hx : 1 ≤ x) :
    (∑ t ∈ s.powerset with label t ≤ x, (label t : ℝ)⁻¹) ≤ 1 + Real.log x := by
  let A := s.powerset.filter fun t => label t ≤ x
  have hp : ∀ t ∈ A, ∀ p ∈ t, Nat.Prime p :=
    fun t ht p hpt => hs p ((mem_powerset.mp (mem_filter.mp ht).1) hpt)
  have hsub : A.image label ⊆ Icc 1 x := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨label_pos (hp t ht), (mem_filter.mp ht).2⟩
  have hi : Set.InjOn label (A : Set (Finset ℕ)) :=
    fun t ht u hu h => label_inj (hp t ht) (hp u hu) h
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m : ℝ)⁻¹)
    hsub (by intros; positivity)
  rw [Finset.sum_image hi] at h
  exact h.trans (harmonic_le x hx)

private lemma plus_product_le (a : ℕ) (ha : 2 ≤ a) :
    (∏ p ∈ Nat.primesLE a, (1 + (p : ℝ)⁻¹)) ≤ 12 * Real.log a := by
  let s := Nat.primesLE a
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  let Z := ∏ p ∈ s, (1 + (p : ℝ)⁻¹)
  have hz : 0 ≤ Z := Finset.prod_nonneg (fun p _ => by positivity)
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog : (1 : ℝ) / 2 ≤ Real.log a := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [h, Real.log_le_log (by norm_num) ha2]
  have hlog' : 0 < Real.log a := by linarith
  let x := a ^ 4
  have hx : 1 ≤ x := by exact pow_pos (show 0 < a by omega) 4
  have hxlog : Real.log x = 4 * Real.log a := by
    unfold x
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  let W := fun t : Finset ℕ => (label t : ℝ)⁻¹
  let A := s.powerset.filter fun t => label t ≤ x
  let B := s.powerset.filter fun t => ¬ label t ≤ x
  have hsmall : (∑ t ∈ A, W t) ≤ 6 * Real.log a := by
    have h := short_divisors s hs x hx
    rw [hxlog] at h
    exact h.trans (by linarith)
  have hlarge : (∑ t ∈ B, W t) ≤ Z / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log a by positivity)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ B, Real.log (label t) * W t := by
        refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (by unfold W; positivity)
        rw [← hxlog]
        apply Real.log_le_log (by exact_mod_cast (show 0 < x from hx))
        exact_mod_cast (lt_of_not_ge (mem_filter.mp ht).2).le
      _ ≤ ∑ t ∈ s.powerset, Real.log (label t) * W t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro t ht _
        have htpos : 1 ≤ label t :=
          label_pos (fun p hp => hs p ((mem_powerset.mp ht) hp))
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast htpos)) (by unfold W; positivity)
      _ ≤ (∑ p ∈ s, Real.log p / (p : ℝ)) * Z := log_moment s hs
      _ ≤ (2 * Real.log a) * Z := mul_le_mul_of_nonneg_right (sum_primes_log a ha) hz
      _ = _ := by ring
  have hsplit : (∑ t ∈ A, W t) + (∑ t ∈ B, W t) = Z :=
    (Finset.sum_filter_add_sum_filter_not s.powerset (fun t => label t ≤ x) W).trans
      (divisor_sum s)
  change Z ≤ _
  linarith only [hsmall, hlarge, hsplit]

/-- Elementary one-sided Mertens bound. No asymptotic sieve inputs are needed. -/
theorem elementary_mertens :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, 2 ≤ a →
      c / Real.log a ≤ ∏ p ∈ Nat.primesLE a, (1 - (p : ℝ)⁻¹) := by
  refine ⟨1 / 24, by norm_num, ?_⟩
  intro a ha
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hl : 0 < Real.log a := Real.log_pos (by linarith)
  have hv : 0 ≤ ∏ p ∈ Nat.primesLE a, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_nonneg fun p hp => sub_nonneg.mpr ?_
    have hp1 : 1 ≤ (p : ℝ) :=
      by exact_mod_cast (show 1 ≤ p from (Nat.mem_primesLE.mp hp).2.pos)
    exact inv_le_one_of_one_le₀ hp1
  apply (div_le_iff₀ hl).mpr
  linarith only [(euler_lower a ha).trans (mul_le_mul_of_nonneg_left (plus_product_le a ha) hv)]

end Progression460

end

/-! ## FC460Reference -/
section

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace FCReference.Erdos460

/-- Selected values through candidate t, including zero when `includeZero` is true. -/
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

/-- Exactly the positive selected values strictly below n. -/
def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

/-- The original subsum condition, including primes equal to a. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

/-- No prime at most a divides n-a; this handles n-a=1 correctly. -/
def Rough (n a : ℕ) : Prop := ¬ Proper n a

noncomputable def totalSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ selected includeZero n, (1 : ℝ) / (a : ℝ)

noncomputable def properSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Proper n), (1 : ℝ) / (a : ℝ)

noncomputable def roughSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Rough n), (1 : ℝ) / (a : ℝ)

end FCReference.Erdos460

end

/-! ## GreedyMembership -/
section

/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/

/-! Greedy selection lemmas extracted from RoughLevBridge.lean. -/

open Filter Finset

namespace FCReference.Erdos460.RoughTail

/-- Every element of a greedy prefix is at most the prefix length. -/
theorem greedyPrefix_le (b : Bool) (n t : ℕ) :
    ∀ x ∈ greedyPrefix b n t, x ≤ t := by
  induction t with
  | zero =>
    intro x hx
    by_cases hb : b
    · simp [greedyPrefix, hb] at hx
      omega
    · simp [greedyPrefix, hb] at hx
  | succ t ih =>
    intro x hx
    by_cases hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
        Nat.Coprime (n - (t + 1)) (n - b')
    · simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact (ih x hx).trans (Nat.le_succ t)
    · simp only [greedyPrefix, hcond, ↓reduceIte] at hx
      exact (ih x hx).trans (Nat.le_succ t)

/-- **Rough implies selected (unconditional).** A rough `a` with `1 ≤ a < n`
is inserted by the greedy algorithm under either zero convention: any
common prime divisor of `n - a` and an earlier `n - b` divides `a - b`,
hence is at most `a`, contradicting roughness. -/
theorem rough_mem_selected (b : Bool) {n a : ℕ} (ha1 : 1 ≤ a) (han : a < n)
    (hrough : Rough n a) : a ∈ selected b n := by
  have hmem : ∀ t, a ≤ t → a ∈ greedyPrefix b n t := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro hat
      by_cases hEq : a = t + 1
      · subst hEq
        have hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
            Nat.Coprime (n - (t + 1)) (n - b') := by
          by_cases h1 : t + 1 = 1
          · exact Or.inl h1
          · refine Or.inr fun b' hb' ↦ ?_
            have hb'le : b' ≤ t := greedyPrefix_le b n t b' hb'
            -- Suppose a prime divides both `n - (t+1)` and `n - b'`.
            by_contra hcop
            have hgcd : Nat.gcd (n - (t + 1)) (n - b') ≠ 1 := hcop
            obtain ⟨p, hpPrime, hpDvd⟩ := Nat.exists_prime_and_dvd hgcd
            have hp : p.Prime := hpPrime
            have hpA : p ∣ n - (t + 1) :=
              hpDvd.trans (Nat.gcd_dvd_left _ _)
            have hpB : p ∣ n - b' :=
              hpDvd.trans (Nat.gcd_dvd_right _ _)
            -- `p ∣ (n - b') - (n - (t+1)) = t + 1 - b'`, so `p ≤ t + 1`.
            have hdiff : n - b' = (n - (t + 1)) + (t + 1 - b') := by omega
            have hpDiff : p ∣ t + 1 - b' := by
              have h := Nat.dvd_sub hpB hpA
              rwa [show n - b' - (n - (t + 1)) = t + 1 - b' by omega] at h
            have hpPos : 0 < t + 1 - b' := by omega
            have hpLe : p ≤ t + 1 := (Nat.le_of_dvd hpPos hpDiff).trans (by omega)
            exact hrough ⟨p, hp, hpLe, hpA⟩
        simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert]
        exact Or.inl trivial
      · have hat' : a ≤ t := by omega
        have ih' := ih hat'
        by_cases hcond : t + 1 = 1 ∨ ∀ b' ∈ greedyPrefix b n t,
            Nat.Coprime (n - (t + 1)) (n - b')
        · simp only [greedyPrefix, hcond, ↓reduceIte, mem_insert]
          exact Or.inr ih'
        · simp only [greedyPrefix, hcond, ↓reduceIte]
          exact ih'
  simp only [selected, mem_filter]
  exact ⟨hmem (n - 1) (by omega), ha1, han⟩

end FCReference.Erdos460.RoughTail

end

/-! ## Finite -/
section

/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/

open scoped BigOperators
open Filter
namespace Erdos460

/-- A number has no prime factor at most the cutoff (1 is always rough). -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers m=n-a corresponding to the forced rough offsets. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in [1,n). -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates. Larger m means
an earlier offset. With includeZero=true the initial translated integer
n is also required to be coprime to each selected m. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The proper-only sum: the selected offsets with a prime divisor of
their translate no larger than the offset. -/
noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)

private theorem exists_greedyOn (k : ℕ) :
    ∀ U : Finset ℕ, (∀ x ∈ U, x < k) →
      ∃ A : Finset ℕ, A ⊆ U ∧ (A : Set ℕ).Pairwise Nat.Coprime ∧
        ∀ x ∈ U, (∀ y ∈ A, x < y → Nat.Coprime x y) → x ∈ A := by
  classical
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_, ?_⟩
    · simp
    · intro x hx _
      exact (Nat.not_lt_zero x (hU x hx)).elim
  | succ k ih =>
    intro U hU
    by_cases hk : k ∈ U
    · let V := U.filter (fun x ↦ x < k ∧ Nat.Coprime x k)
      have hv : ∀ x ∈ V, x < k := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2.1
      obtain ⟨A, hAs, hAp, hAg⟩ := ih V hv
      have hAU : A ⊆ U := fun x hx ↦ (Finset.mem_filter.mp (hAs hx)).1
      have hAc : ∀ x ∈ A, Nat.Coprime x k := fun x hx ↦
        (Finset.mem_filter.mp (hAs hx)).2.2
      refine ⟨insert k A, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hk
        · exact hAU hx
      · intro x hx y hy hxy
        change x ∈ insert k A at hx
        change y ∈ insert k A at hy
        rcases Finset.mem_insert.mp hx with hxe | hxA
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · exact (hxy (hxe.trans hye.symm)).elim
          · rw [hxe]
            exact (hAc y hyA).symm
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · rw [hye]
            exact hAc x hxA
          · exact hAp hxA hyA hxy
      · intro x hx hcop
        by_cases heq : x = k
        · simp [heq]
        have hxk : x < k := by have := hU x hx; omega
        have hxc : Nat.Coprime x k :=
          hcop k (Finset.mem_insert_self _ _) hxk
        have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx, hxk, hxc⟩
        exact Finset.mem_insert_of_mem
          (hAg x hxV (fun y hy hxy ↦ hcop y (Finset.mem_insert_of_mem hy) hxy))
    · apply ih U
      intro x hx
      have h := hU x hx
      have hne : x ≠ k := fun he ↦ hk (he ▸ hx)
      omega

/-- A finite greedy set exists for every input and both initial conventions. -/
theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  classical
  let U := (Finset.Ico 1 n).filter (fun m ↦ b = true → Nat.Coprime m n)
  have hU : ∀ x ∈ U, x < n := by
    intro x hx
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  obtain ⟨A, hAs, hAp, hAg⟩ := exists_greedyOn n U hU
  refine ⟨A, ⟨?_, hAp⟩, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).2
  · intro x hx hzero hcop
    exact hAg x (Finset.mem_filter.mpr ⟨hx, hzero⟩) hcop

private theorem rough_coprime_later {n m b : ℕ} (hm : Rough m (n-m))
    (hmb : m < b) (hbn : b ≤ n) : Nat.Coprime m b := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap : p ∣ b - m := Nat.dvd_sub hpb hpm
  have hle : p ≤ b - m := Nat.le_of_dvd (Nat.sub_pos_of_lt hmb) hgap
  have hle' : p ≤ n - m := by omega
  rcases hm with hOne | hDiv
  · subst m
    exact hp.not_dvd_one hpm
  · exact (not_lt_of_ge hle') (hDiv p hp hpm)

theorem rough_forced {b : Bool} {n : ℕ} {A : Finset ℕ}
    (h : Greedy b n A) : roughSet n ⊆ A := by
  classical
  intro m hm
  have hm' : m ∈ Finset.Ico 1 n ∧ Rough m (n - m) := by
    simpa only [roughSet, Finset.mem_filter] using hm
  have hmn : m < n := (Finset.mem_Ico.mp hm'.1).2
  apply h.2.2 m hm'.1
  · intro _
    exact rough_coprime_later hm'.2 hmn le_rfl
  · intro a ha hma
    exact rough_coprime_later hm'.2 hma
      (Finset.mem_Ico.mp (h.1.1 ha)).2.le

end Erdos460

end

/-! ## Finite sums and coprime products for the smaller import list -/
namespace Progression460

theorem realSumDiv {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ) :
    (∑ x ∈ s, f x) / b = ∑ x ∈ s, f x / b := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem coprimeProdRight {a : ℕ} {S : Finset ℕ}
    (h : ∀ p ∈ S, a.Coprime p) : a.Coprime (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self _ _)).mul_right
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem coprimeProdLeft {a : ℕ} {S : Finset ℕ}
    (h : ∀ p ∈ S, p.Coprime a) : Nat.Coprime (∏ p ∈ S, p) a :=
  (coprimeProdRight fun p hp => (h p hp).symm).symm

end Progression460

/-! ## DensityOne -/
section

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
  rw [Finset.sum_comm, Progression460.realSumDiv]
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

end

/-! ## PeriodVariance -/
section

/-! # Erdős 460: the period variance of the truncated rough sum is bounded

This file proves the `hVar` hypothesis of `Erdos460.DensityOne.theoremB_of_mean_var`
(Theorem A of the written note, period form) **without hypotheses**:

`periodVar_roughTrunc_le : periodVar (roughTrunc D) (primorial D) ≤ 2` for every `D`.

The proof is finite CRT arithmetic over one primorial period, organised around one lemma
(`sum_prod_local_le`, the *prefix-sign lemma*): for a finite set `S` of primes the pair factors
`c(h) = ∏_{p ∈ S} (p - 2 + 1[p ∣ h])` satisfy `∑_{h=1}^{H} c(h) ≤ H · ∏_{p ∈ S} (p-1)²/p` for
every `H`.  Expanding the product over subsets `T ⊆ S` writes `c(h)` as a nonnegative
combination of the divisibility indicators `1[∏T ∣ h]`, mixing prime (`|T| = 1`) and composite
(`|T| ≥ 2`) moduli, and each indicator has prefix count `⌊H/∏T⌋ ≤ H/∏T`.

Steps:
* `card_filter_and_of_coprime` — CRT product count for predicates periodic modulo coprime moduli;
* `card_avoid_two_prime`, `card_avoid_two_prod` — residues avoiding two classes modulo each prime;
* `card_roughAt_mul`, `card_pair_mul` — one- and two-offset counts over a primorial period;
* `Cv_eq` — covariance of `I_a/a` and `I_b/b` is `(1/(aφ_a))·(V_b/b)·(c(b-a) - φ_a²/a#)`;
* `abel_nonpos` — Abel summation against the nonincreasing weight `V_b/b`;
* `row_nonpos` — each row of later covariances sums to a nonpositive number;
* `periodVar_roughTrunc_le` — diagonal `≤ ∑ 1/a² ≤ 2`, off-diagonal `≤ 0`.

Consequently `theoremB_of_mertens` is Theorem B conditional only on `MertensLower`.
Written proof: `research/PeriodVarianceRowSign.md`.  The density-one statement is already
known (Li, arXiv:2606.17955); this is not a proof of pointwise divergence and not a
solution of Erdős 460. -/

open Finset

namespace Erdos460.PeriodVariance

/-- **CRT product count.** -/
theorem card_filter_and_of_coprime {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R) (hcop : Q.Coprime R)
    (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (hA : Function.Periodic A Q) (hB : Function.Periodic B R) :
    #{r ∈ range (Q * R) | A r ∧ B r} = #{r ∈ range Q | A r} * #{r ∈ range R | B r} := by
  rw [← card_product]
  refine card_bij (fun r _ ↦ (r % Q, r % R)) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    simp only [mem_product, mem_filter, mem_range]
    refine ⟨⟨Nat.mod_lt _ hQ, ?_⟩, ⟨Nat.mod_lt _ hR, ?_⟩⟩
    · rw [hA.map_mod_nat]; exact hr.2.1
    · rw [hB.map_mod_nat]; exact hr.2.2
  · intro r₁ h₁ r₂ h₂ he
    simp only [mem_filter, mem_range] at h₁ h₂
    simp only [Prod.mk.injEq] at he
    have hm : r₁ ≡ r₂ [MOD Q * R] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨he.1, he.2⟩
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at hm
  · rintro ⟨x, y⟩ hxy
    simp only [mem_product, mem_filter, mem_range] at hxy
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop x y
    refine ⟨k % (Q * R), ?_, ?_⟩
    · have e1 : k % (Q * R) % Q = x := by
        rw [Nat.mod_mul_right_mod]; unfold Nat.ModEq at hk1; rw [hk1, Nat.mod_eq_of_lt hxy.1.1]
      have e2 : k % (Q * R) % R = y := by
        rw [Nat.mod_mul_left_mod]; unfold Nat.ModEq at hk2; rw [hk2, Nat.mod_eq_of_lt hxy.2.1]
      simp only [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos hQ hR), ?_, ?_⟩
      · rw [← hA.map_mod_nat, e1]; exact hxy.1.2
      · rw [← hB.map_mod_nat, e2]; exact hxy.2.2
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.mod_mul_right_mod]; unfold Nat.ModEq at hk1; rw [hk1, Nat.mod_eq_of_lt hxy.1.1]
      · rw [Nat.mod_mul_left_mod]; unfold Nat.ModEq at hk2; rw [hk2, Nat.mod_eq_of_lt hxy.2.1]

/-- Local count at one prime: residues avoiding two classes. -/
theorem card_avoid_two_prime {p : ℕ} (hp : p.Prime) (u v : ℤ) :
    #((range p).filter fun r : ℕ ↦ ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      p - 2 + if (p : ℤ) ∣ v - u then 1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ (r : ℕ) (w : ℤ), (p : ℤ) ∣ (r : ℤ) - w ↔ ((r : ZMod p)) = (w : ZMod p) := by
    intro r w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero
  have hc : #((range p).filter fun r : ℕ ↦ ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      #((univ : Finset (ZMod p)) \ {(u : ZMod p), (v : ZMod p)}) := by
    apply card_nbij' (fun r : ℕ ↦ (r : ZMod p)) (fun x : ZMod p ↦ x.val)
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, key] at hr
      simp only [coe_sdiff, coe_univ, coe_insert, coe_singleton, Set.mem_sdiff, Set.mem_univ,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or]
      exact hr.2
    · intro x hx
      simp only [coe_sdiff, coe_univ, coe_insert, coe_singleton, Set.mem_sdiff, Set.mem_univ,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or] at hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, key, ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt x, hx⟩
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
      exact ZMod.val_cast_of_lt hr.1
    · intro x _
      simp
  rw [hc, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hdv : (p : ℤ) ∣ v - u ↔ (u : ZMod p) = (v : ZMod p) := by
    rw [eq_comm, ← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have h2 := hp.two_le
  by_cases h : (u : ZMod p) = (v : ZMod p)
  · have hd : (p : ℤ) ∣ v - u := hdv.mpr h
    simp only [hd, ↓reduceIte, h, insert_eq_self.mpr (mem_singleton_self _), card_singleton]
    omega
  · have hd : ¬ (p : ℤ) ∣ v - u := fun hh ↦ h (hdv.mp hh)
    simp only [hd, ↓reduceIte, card_pair h]
    omega

theorem dvd_shift_iff {q m : ℕ} (hq : q ∣ m) (r : ℕ) (w : ℤ) :
    (q : ℤ) ∣ ((r + m : ℕ) : ℤ) - w ↔ (q : ℤ) ∣ (r : ℤ) - w := by
  have he : ((r + m : ℕ) : ℤ) - w = ((r : ℤ) - w) + (m : ℤ) := by push_cast; ring
  rw [he]
  exact dvd_add_left (Int.natCast_dvd_natCast.mpr hq)

/-- **Multiplicativity of the two-class avoidance count** over a finite set of primes. -/
theorem card_avoid_two_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (u v : ℤ) :
    #((range (∏ p ∈ S, p)).filter fun r : ℕ ↦
        ∀ p ∈ S, ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      ∏ p ∈ S, (p - 2 + if (p : ℤ) ∣ v - u then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS, prod_insert hpS, ← ih hS', ← card_avoid_two_prime hp u v]
    have hcop : p.Coprime (∏ q ∈ S, q) := Progression460.coprimeProdRight fun q hq ↦
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h ↦ hpS (h ▸ hq))
    have hPpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq ↦ (hS' q hq).pos
    rw [← card_filter_and_of_coprime hp.pos hPpos hcop]
    · congr 1
      apply filter_congr
      intro r _
      simp only [forall_mem_insert]
    · intro r
      simp only [dvd_shift_iff (dvd_refl p)]
    · intro r
      apply propext
      refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
      rw [dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hq), dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hq)]

/-- Products of `0/1` divisibility indicators over distinct primes. -/
theorem prod_ind_dvd (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (h : ℕ) :
    (∏ p ∈ T, if p ∣ h then (1 : ℝ) else 0) = if (∏ p ∈ T, p) ∣ h then 1 else 0 := by
  classical
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro hall
    exact Finset.prod_primes_dvd h (fun p hp ↦ (hT p hp).prime) hall
  · intro hd p hp
    exact (dvd_prod_of_mem _ hp).trans hd

/-- **Prefix-sign lemma (one-sided CRT covariance).**  For a finite set `S` of primes, the
local pair factors `∏_{p ∈ S} (p - 2 + 1[p ∣ h])` have every prefix sum at most `H` times their
mean `∏_{p ∈ S} (p - 1)^2 / p`. -/
theorem sum_prod_local_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (H : ℕ) :
    ∑ h ∈ Ioc 0 H, ∏ p ∈ S, (((p : ℝ) - 2) + if p ∣ h then 1 else 0) ≤
      H * ∏ p ∈ S, (((p : ℝ) - 1) ^ 2 / p) := by
  classical
  have hexp : ∀ h, ∏ p ∈ S, (((p : ℝ) - 2) + if p ∣ h then 1 else 0) =
      ∑ T ∈ S.powerset, (∏ p ∈ T, if p ∣ h then (1 : ℝ) else 0) * ∏ p ∈ S \ T, ((p : ℝ) - 2) := by
    intro h
    rw [← prod_add]
    exact prod_congr rfl fun p _ ↦ add_comm _ _
  have hfin : ∏ p ∈ S, (((p : ℝ) - 1) ^ 2 / p) =
      ∑ T ∈ S.powerset, (∏ p ∈ T, (1 / (p : ℝ))) * ∏ p ∈ S \ T, ((p : ℝ) - 2) := by
    rw [← prod_add]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    field_simp
    ring
  simp_rw [hexp]
  rw [sum_comm, hfin, mul_sum]
  apply sum_le_sum
  intro T hT
  have hTS : T ⊆ S := mem_powerset.mp hT
  have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (hTS hp)
  have hc : 0 ≤ ∏ p ∈ S \ T, ((p : ℝ) - 2) := prod_nonneg fun p hp ↦ by
    have := (hS p (sdiff_subset hp)).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  rw [← sum_mul]
  simp_rw [prod_ind_dvd T hTp]
  rw [sum_boole]
  have hq : 0 < ∏ p ∈ T, p := prod_pos fun p hp ↦ (hTp p hp).pos
  have hcount : (#{h ∈ Ioc 0 H | (∏ p ∈ T, p) ∣ h} : ℝ) ≤ (H : ℝ) * ∏ p ∈ T, (1 / (p : ℝ)) := by
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, ← div_eq_mul_one_div]
    exact Nat.cast_div_le
  calc (#{h ∈ Ioc 0 H | (∏ p ∈ T, p) ∣ h} : ℝ) * ∏ p ∈ S \ T, ((p : ℝ) - 2)
      ≤ ((H : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))) * ∏ p ∈ S \ T, ((p : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right hcount hc
    _ = _ := by ring

/-- **Abel summation with a nonincreasing nonnegative weight.** -/
theorem abel_nonpos (w x : ℕ → ℝ) (H : ℕ) (hw : ∀ h, 0 ≤ w h) (hmono : ∀ h, w (h + 1) ≤ w h)
    (hx : ∀ K ≤ H, ∑ h ∈ Ioc 0 K, x h ≤ 0) : ∑ h ∈ Ioc 0 H, w h * x h ≤ 0 := by
  have key : ∀ K ≤ H, ∑ h ∈ Ioc 0 K, w h * x h ≤ w K * ∑ h ∈ Ioc 0 K, x h := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      rw [sum_Ioc_succ_top (Nat.zero_le K), sum_Ioc_succ_top (Nat.zero_le K)]
      have h1 := ih (by omega)
      have hS : ∑ h ∈ Ioc 0 K, x h ≤ 0 := hx K (by omega)
      have h2 : w K * ∑ h ∈ Ioc 0 K, x h ≤ w (K + 1) * ∑ h ∈ Ioc 0 K, x h :=
        mul_le_mul_of_nonpos_right (hmono K) hS
      nlinarith
  exact (key H le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos (hw H) (hx H le_rfl))

/-! ## The rough indicator over one primorial period -/

open Erdos460.DensityOne

/-- Finset form of the rough condition: no prime `p ≤ t` divides `r - w`. -/
def RoughAt (t : ℕ) (w : ℤ) (r : ℕ) : Prop := ∀ p ∈ Nat.primesLE t, ¬ (p : ℤ) ∣ (r : ℤ) - w

instance (t : ℕ) (w : ℤ) : DecidablePred (RoughAt t w) := fun r ↦ by
  unfold RoughAt; infer_instance

theorem roughOffset_iff_roughAt (a r : ℕ) : RoughOffset a r ↔ RoughAt a a r := by
  unfold RoughOffset RoughAt
  simp only [Nat.mem_primesLE]
  constructor
  · intro h p hp; exact h p hp.2 hp.1
  · intro h p hp hpa; exact h p ⟨hpa, hp⟩

/-- `φ_t = ∏_{p ≤ t} (p - 1) = φ(t#)`. -/
def phiP (t : ℕ) : ℕ := ∏ p ∈ Nat.primesLE t, (p - 1)

/-- The complementary modulus `D# / t# = ∏_{t < p ≤ D} p`. -/
def complP (t D : ℕ) : ℕ := ∏ p ∈ Nat.primesLE D \ Nat.primesLE t, p

theorem primorial_eq_prod (t : ℕ) : primorial t = ∏ p ∈ Nat.primesLE t, p := rfl

theorem primorial_eq_mul {t D : ℕ} (h : t ≤ D) : primorial D = primorial t * complP t D := by
  rw [primorial_eq_prod, primorial_eq_prod, complP, mul_comm,
    prod_sdiff (Nat.primesLE_mono h)]

theorem coprime_complP (t D : ℕ) : (primorial t).Coprime (complP t D) := by
  rw [primorial_eq_prod]
  apply Progression460.coprimeProdLeft; intro p hp
  apply Progression460.coprimeProdRight; intro q hq
  have hp' := Nat.mem_primesLE.mp hp
  have hq' := mem_sdiff.mp hq
  have hq'' := Nat.mem_primesLE.mp hq'.1
  refine (Nat.coprime_primes hp'.2 hq''.2).mpr ?_
  rintro rfl; exact hq'.2 hp

theorem complP_pos (t D : ℕ) : 0 < complP t D :=
  prod_pos fun _p hp ↦ (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.pos

theorem phiP_pos (t : ℕ) : 0 < phiP t :=
  prod_pos fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega

theorem roughAt_periodic (t : ℕ) (w : ℤ) : Function.Periodic (RoughAt t w) (primorial t) := by
  intro r
  apply propext
  unfold RoughAt
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
  rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp)]

/-- Count of one rough condition over a primorial period: `#{RoughAt t w} · t# = D# · φ_t`. -/
theorem card_roughAt_mul {t D : ℕ} (h : t ≤ D) (w : ℤ) :
    #{r ∈ range (primorial D) | RoughAt t w r} * primorial t = primorial D * phiP t := by
  have hc := card_filter_and_of_coprime (primorial_pos t) (complP_pos t D) (coprime_complP t D)
      (RoughAt t w) (fun _ ↦ True) (roughAt_periodic t w) (fun _ ↦ rfl)
  have hR : #{r ∈ range (complP t D) | True} = complP t D := by simp
  simp only [and_true] at hc
  rw [hR] at hc
  have hA : #{r ∈ range (primorial t) | RoughAt t w r} = phiP t := by
    have := card_avoid_two_prod (Nat.primesLE t) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) w w
    simp only [and_self, sub_self, dvd_zero, ↓reduceIte] at this
    rw [primorial_eq_prod]
    unfold RoughAt
    rw [this]
    unfold phiP
    exact prod_congr rfl fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  rw [primorial_eq_mul h, hc, hA]
  ring

/-- The pair factor `∏_{p ≤ a} (p - 2 + 1[p ∣ b - a])`. -/
def pairP (a : ℕ) (u v : ℤ) : ℕ := ∏ p ∈ Nat.primesLE a, (p - 2 + if (p : ℤ) ∣ v - u then 1 else 0)

/-- **Two-offset CRT count.** For `a ≤ b ≤ D`,
`#{RoughAt a a ∧ RoughAt b b} · φ_a = #{RoughAt b b} · pairP a a b`. -/
theorem card_pair_mul {a b D : ℕ} (hab : a ≤ b) (hbD : b ≤ D) :
    #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r} * phiP a =
      #{r ∈ range (primorial D) | RoughAt b b r} * pairP a a b := by
  classical
  set Tail : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE b \ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - b
  set Pair : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - a ∧ ¬ (p : ℤ) ∣ (r : ℤ) - b
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hsplit : ∀ r, RoughAt b b r ↔ RoughAt a b r ∧ Tail r := by
    intro r
    unfold RoughAt
    constructor
    · intro h; exact ⟨fun p hp ↦ h p (hsub hp), fun p hp ↦ h p (mem_sdiff.mp hp).1⟩
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpa : p ∈ Nat.primesLE a
      · exact h1 p hpa
      · exact h2 p (mem_sdiff.mpr ⟨hp, hpa⟩)
  have hpair : ∀ r, RoughAt a a r ∧ RoughAt b b r ↔ Pair r ∧ Tail r := by
    intro r
    rw [hsplit]
    unfold RoughAt
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun p hp ↦ ⟨h1 p hp, h2 p hp⟩, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨fun p hp ↦ (h1 p hp).1, fun p hp ↦ (h1 p hp).2, h3⟩
  have hTail : Function.Periodic Tail (complP a D) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have hpD : p ∈ Nat.primesLE D \ Nat.primesLE a :=
      mem_sdiff.mpr ⟨Nat.primesLE_mono hbD (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
    rw [show complP a D = ∏ p ∈ Nat.primesLE D \ Nat.primesLE a, p from rfl,
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hpD)]
  have hPair : Function.Periodic Pair (primorial a) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp),
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp)]
  have e1 : #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r} =
      #{r ∈ range (primorial a) | Pair r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) Pair Tail hPair hTail]
    congr 1
    exact filter_congr fun r _ ↦ hpair r
  have e2 : #{r ∈ range (primorial D) | RoughAt b b r} =
      #{r ∈ range (primorial a) | RoughAt a b r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) (RoughAt a b) Tail (roughAt_periodic a b) hTail]
    congr 1
    exact filter_congr fun r _ ↦ hsplit r
  have hc : #{r ∈ range (primorial a) | Pair r} = pairP a a b := by
    rw [primorial_eq_prod]
    exact card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) a b
  have hA : #{r ∈ range (primorial a) | RoughAt a b r} = phiP a := by
    have := card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) b b
    simp only [and_self, sub_self, dvd_zero, ↓reduceIte] at this
    rw [primorial_eq_prod]
    unfold RoughAt
    rw [this]
    unfold phiP
    exact prod_congr rfl fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  rw [e1, e2, hc, hA]
  ring

/-! ## Variance expansion over one period -/

theorem periodVar_sum_eq {P : ℕ} (hP : 0 < P) (s : Finset ℕ) (X : ℕ → ℕ → ℝ) :
    periodVar (fun r ↦ ∑ a ∈ s, X a r) P =
      ∑ a ∈ s, ∑ b ∈ s, ((∑ r ∈ range P, X a r * X b r) / P -
        ((∑ r ∈ range P, X a r) / P) * ((∑ r ∈ range P, X b r) / P)) := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  set m : ℕ → ℝ := fun a ↦ (∑ r ∈ range P, X a r) / P with hm
  have hmean : periodMean (fun r ↦ ∑ a ∈ s, X a r) P = ∑ a ∈ s, m a := by
    unfold periodMean; rw [sum_comm, Progression460.realSumDiv]
  have hsum : ∀ a, ∑ r ∈ range P, X a r = P * m a := by
    intro a; simp only [hm]; field_simp
  have hcov : ∀ a b, ∑ r ∈ range P, (X a r - m a) * (X b r - m b) =
      ∑ r ∈ range P, X a r * X b r - P * (m a * m b) := by
    intro a b
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, hsum]
    ring
  unfold periodVar
  rw [hmean]
  have hpt : ∀ r, (∑ a ∈ s, X a r - ∑ a ∈ s, m a) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (X a r - m a) * (X b r - m b) := by
    intro r; rw [← sum_sub_distrib, sq, sum_mul_sum]
  simp_rw [hpt]
  rw [sum_comm, Progression460.realSumDiv]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm, Progression460.realSumDiv]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [hcov, sub_div, mul_div_cancel_left₀ _ hP']

theorem sum_sum_symm (s : Finset ℕ) (C : ℕ → ℕ → ℝ) (hC : ∀ a b, C a b = C b a) :
    ∑ a ∈ s, ∑ b ∈ s, C a b =
      ∑ a ∈ s, C a a + 2 * ∑ a ∈ s, ∑ b ∈ s with a < b, C a b := by
  have h1 : ∀ a ∈ s, ∑ b ∈ s, C a b =
      C a a + ∑ b ∈ s with a < b, C a b + ∑ b ∈ s with b < a, C a b := by
    intro a ha
    rw [← sum_filter_add_sum_filter_not s (fun b ↦ a < b)]
    rw [← sum_filter_add_sum_filter_not (s.filter fun b ↦ ¬ a < b) (fun b ↦ b < a)]
    have e1 : ((s.filter fun b ↦ ¬ a < b).filter fun b ↦ ¬ b < a) = {a} := by
      ext b
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; omega
      · rintro rfl; exact ⟨⟨ha, lt_irrefl _⟩, lt_irrefl _⟩
    have e2 : ((s.filter fun b ↦ ¬ a < b).filter fun b ↦ b < a) = s.filter (fun b ↦ b < a) := by
      rw [filter_filter]; exact filter_congr fun b _ ↦ by omega
    rw [e1, e2, sum_singleton]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
  have h2 : ∑ a ∈ s, ∑ b ∈ s with b < a, C a b = ∑ a ∈ s, ∑ b ∈ s with a < b, C a b := by
    rw [sum_comm' (t' := s) (s' := fun b ↦ s.filter (b < ·))
      (fun a b ↦ by simp only [mem_filter]; tauto)]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ hC a b
  rw [h2]
  ring

/-! ## Assembly: the period variance of `R_D` is at most `2` -/

/-- The rough indicator `I_a(r)`. -/
noncomputable def ind (a r : ℕ) : ℝ := if RoughAt a a r then 1 else 0

theorem roughTrunc_eq (D : ℕ) :
    roughTrunc D = fun r ↦ ∑ a ∈ Icc 1 D, ind a r / a := by
  funext r
  unfold roughTrunc ind
  refine sum_congr rfl fun a _ ↦ ?_
  have := roughOffset_iff_roughAt a r
  split_ifs with h1 h2 h2 <;> simp_all

theorem sum_ind (a P : ℕ) : ∑ r ∈ range P, ind a r = #{r ∈ range P | RoughAt a a r} := by
  unfold ind; rw [sum_boole]

theorem sum_ind_mul (a b P : ℕ) : ∑ r ∈ range P, ind a r * ind b r =
    #{r ∈ range P | RoughAt a a r ∧ RoughAt b b r} := by
  unfold ind
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  rw [sum_boole]

/-- `V_t = φ_t / t# = ∏_{p ≤ t} (1 - 1/p)` in real form. -/
noncomputable def V (t : ℕ) : ℝ := (phiP t : ℝ) / primorial t

theorem V_eq_prod (t : ℕ) : V t = ∏ p ∈ Nat.primesLE t, (((p : ℝ) - 1) / p) := by
  unfold V phiP
  rw [primorial_eq_prod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have := (Nat.mem_primesLE.mp hp).2.one_le
  rw [Nat.cast_sub this, Nat.cast_one]

theorem V_nonneg (t : ℕ) : 0 ≤ V t := by unfold V; positivity

theorem V_succ_le (t : ℕ) : V (t + 1) ≤ V t := by
  rw [V_eq_prod, V_eq_prod, ← prod_sdiff (Nat.primesLE_mono (Nat.le_succ t))]
  have hg0 : ∀ p ∈ Nat.primesLE (t + 1), 0 ≤ ((p : ℝ) - 1) / p := fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
    exact div_nonneg (by linarith) (by linarith)
  have hg1 : ∀ p ∈ Nat.primesLE (t + 1), ((p : ℝ) - 1) / p ≤ 1 := fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
    rw [div_le_one (by linarith)]; linarith
  have hA : ∏ p ∈ Nat.primesLE (t + 1) \ Nat.primesLE t, ((p : ℝ) - 1) / p ≤ 1 :=
    prod_le_one₀ (fun p hp ↦ hg0 p (sdiff_subset hp)) (fun p hp ↦ hg1 p (sdiff_subset hp))
  have hB : 0 ≤ ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p :=
    prod_nonneg fun p hp ↦ hg0 p (Nat.primesLE_mono (Nat.le_succ t) hp)
  calc (∏ p ∈ Nat.primesLE (t + 1) \ Nat.primesLE t, ((p : ℝ) - 1) / p) *
        ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p
      ≤ 1 * ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p := mul_le_mul_of_nonneg_right hA hB
    _ = _ := one_mul _

/-- The real pair factor `∏_{p ≤ a} (p - 2 + 1[p ∣ h])`. -/
noncomputable def pairR (a h : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE a, (((p : ℝ) - 2) + if p ∣ h then 1 else 0)

theorem pairP_cast (a h : ℕ) : (pairP a a (a + h) : ℝ) = pairR a h := by
  unfold pairP pairR
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have h2 := (Nat.mem_primesLE.mp hp).2.two_le
  have hd : (p : ℤ) ∣ (a : ℤ) + (h : ℤ) - (a : ℤ) ↔ p ∣ h := by
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast
  by_cases hph : p ∣ h
  · rw [ite_eq_left (hd.mpr hph), ite_eq_left hph]; push_cast [Nat.cast_sub h2]; ring
  · rw [ite_eq_right (fun hh ↦ hph (hd.mp hh)), ite_eq_right hph]; push_cast [Nat.cast_sub h2]; ring

theorem phiP_sq_div (a : ℕ) :
    ((phiP a : ℝ) ^ 2 / primorial a) = ∏ p ∈ Nat.primesLE a, (((p : ℝ) - 1) ^ 2 / p) := by
  unfold phiP
  rw [primorial_eq_prod, Nat.cast_prod, Nat.cast_prod, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have := (Nat.mem_primesLE.mp hp).2.one_le
  rw [Nat.cast_sub this, Nat.cast_one]

/-- The covariance of two rough indicators, normalized by `ab`. -/
noncomputable def Cv (D a b : ℕ) : ℝ :=
  (∑ r ∈ range (primorial D), (ind a r / a) * (ind b r / b)) / primorial D -
    ((∑ r ∈ range (primorial D), ind a r / a) / primorial D) *
      ((∑ r ∈ range (primorial D), ind b r / b) / primorial D)

/-- **Covariance formula.** For `1 ≤ a < b ≤ D`,
`Cov(I_a/a, I_b/b) = (1/(a φ_a)) · (V_b / b) · (pair(a, b - a) - φ_a² / a#)`. -/
theorem Cv_eq {D a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbD : b ≤ D) :
    Cv D a b = (1 / (a * phiP a)) * (V b / b) *
      (pairR a (b - a) - (phiP a : ℝ) ^ 2 / primorial a) := by
  have hP : (primorial D : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos D).ne'
  have hPa : (primorial a : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos a).ne'
  have hPb : (primorial b : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos b).ne'
  have hφ : (phiP a : ℝ) ≠ 0 := by exact_mod_cast (phiP_pos a).ne'
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have G1a := card_roughAt_mul (show a ≤ D by omega) (a : ℤ)
  have G1b := card_roughAt_mul hbD (b : ℤ)
  have G2 := card_pair_mul hab.le hbD
  have hpair := pairP_cast a (b - a)
  rw [show ((a : ℤ) + ((b - a : ℕ) : ℤ)) = (b : ℤ) by omega] at hpair
  set Na := #{r ∈ range (primorial D) | RoughAt a a r}
  set Nb := #{r ∈ range (primorial D) | RoughAt b b r}
  set Nab := #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r}
  have hA : ∑ r ∈ range (primorial D), ind a r / a = Na / a := by rw [← Progression460.realSumDiv, sum_ind]
  have hB : ∑ r ∈ range (primorial D), ind b r / b = Nb / b := by rw [← Progression460.realSumDiv, sum_ind]
  have hAB : ∑ r ∈ range (primorial D), (ind a r / a) * (ind b r / b) = Nab / (a * b) := by
    simp_rw [div_mul_div_comm]; rw [← Progression460.realSumDiv, sum_ind_mul]
  have G1a' : (Na : ℝ) * primorial a = primorial D * phiP a := by exact_mod_cast G1a
  have G1b' : (Nb : ℝ) * primorial b = primorial D * phiP b := by exact_mod_cast G1b
  have G2' : (Nab : ℝ) * phiP a = Nb * pairR a (b - a) := by
    rw [← hpair]; exact_mod_cast G2
  have hNa : (Na : ℝ) = primorial D * phiP a / primorial a := by
    rw [← G1a']; field_simp
  have hNab : (Nab : ℝ) = Nb * pairR a (b - a) / phiP a := by
    rw [← G2']; field_simp
  have hVb : V b = Nb / primorial D := by
    unfold V; rw [div_eq_div_iff hPb hP]
    linarith [G1b', mul_comm (phiP b : ℝ) (primorial D : ℝ)]
  unfold Cv
  rw [hA, hB, hAB, hNa, hNab, hVb]
  field_simp

theorem Cv_symm (D a b : ℕ) : Cv D a b = Cv D b a := by
  unfold Cv; rw [mul_comm ((∑ r ∈ range (primorial D), ind a r / a) / primorial D)]
  congr 2; exact sum_congr rfl fun r _ ↦ mul_comm _ _

theorem Cv_diag_le (D a : ℕ) : Cv D a a ≤ ((a : ℝ) ^ 2)⁻¹ := by
  have hP : (0 : ℝ) < primorial D := by exact_mod_cast primorial_pos D
  unfold Cv
  have h1 : ∀ r, (ind a r / a) * (ind a r / a) ≤ ((a : ℝ) ^ 2)⁻¹ := by
    intro r; unfold ind
    split_ifs
    · rw [div_mul_div_comm, one_mul, ← sq, one_div]
    · simp
  have h2 : (∑ r ∈ range (primorial D), (ind a r / a) * (ind a r / a)) / primorial D ≤
      ((a : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hP]
    calc _ ≤ ∑ r ∈ range (primorial D), ((a : ℝ) ^ 2)⁻¹ := sum_le_sum fun r _ ↦ h1 r
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  nlinarith [sq_nonneg ((∑ r ∈ range (primorial D), ind a r / a) / primorial D)]

/-- **Row sign.** For `1 ≤ a ≤ D`, the covariances of `I_a/a` with all later `I_b/b` sum to
a nonpositive number. -/
theorem row_nonpos {D a : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) :
    ∑ b ∈ Icc 1 D with a < b, Cv D a b ≤ 0 := by
  have hset : (Icc 1 D).filter (a < ·) = (Ioc 0 (D - a)).map ⟨(a + ·), add_right_injective a⟩ := by
    ext b
    simp only [mem_filter, mem_Icc, mem_map, mem_Ioc, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨b - a, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨h, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ h ∈ Ioc 0 (D - a), Cv D a (a + h) =
      (1 / (a * phiP a)) * ((V (a + h) / ((a + h : ℕ) : ℝ)) *
        (pairR a h - (phiP a : ℝ) ^ 2 / primorial a)) := by
    intro h hh
    have hh' := mem_Ioc.mp hh
    rw [Cv_eq ha (by omega) (by omega), show a + h - a = h by omega]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply abel_nonpos (fun h ↦ V (a + h) / ((a + h : ℕ) : ℝ))
    (fun h ↦ pairR a h - (phiP a : ℝ) ^ 2 / primorial a)
  · intro h; exact div_nonneg (V_nonneg _) (Nat.cast_nonneg _)
  · intro h
    have hpos : (0 : ℝ) < ((a + h : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + h by omega)
    calc V (a + (h + 1)) / ((a + (h + 1) : ℕ) : ℝ) ≤ V (a + h) / ((a + (h + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (V_succ_le (a + h)) (Nat.cast_nonneg _)
      _ ≤ V (a + h) / ((a + h : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (V_nonneg _) hpos (by exact_mod_cast (by omega))
  · intro K _
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, phiP_sq_div]
    have := sum_prod_local_le (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) K
    unfold pairR
    linarith

/-- **Theorem A (period form, unconditional).** The variance of the truncated rough sum `R_D`
over one primorial period is at most `2`, for every `D`. -/
theorem periodVar_roughTrunc_le (D : ℕ) : periodVar (roughTrunc D) (primorial D) ≤ 2 := by
  rw [roughTrunc_eq, periodVar_sum_eq (primorial_pos D)]
  rw [sum_sum_symm _ _ (fun a b ↦ by
    have := Cv_symm D a b; unfold Cv at this; exact this)]
  have hdiag : ∑ a ∈ Icc 1 D, Cv D a a ≤ 2 := by
    calc ∑ a ∈ Icc 1 D, Cv D a a ≤ ∑ a ∈ Icc 1 D, ((a : ℝ) ^ 2)⁻¹ :=
          sum_le_sum fun a _ ↦ Cv_diag_le D a
      _ ≤ 2 := by
        have := sum_Ioo_inv_sq_le (α := ℝ) 0 (D + 1)
        have e : Ioo 0 (D + 1) = Icc 1 D := by ext; simp; omega
        rw [e] at this; simpa using this
  have hrow : ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D with a < b, Cv D a b ≤ 0 :=
    sum_nonpos fun a ha ↦ row_nonpos (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  unfold Cv at hdiag hrow
  linarith

/-- The `hVar` hypothesis of `theoremB_of_mean_var` holds (with `K = 2`). -/
theorem hVar_roughTrunc : ∃ K, ∀ D, periodVar (roughTrunc D) (primorial D) ≤ K :=
  ⟨2, periodVar_roughTrunc_le⟩

/-- **Theorem B, conditional only on a Mertens-type lower bound.** -/
theorem theoremB_of_mertens (b : Bool) (A : ℕ → Finset ℕ) (hA : ∀ n, Greedy b n (A n))
    (hMertens : MertensLower) (T : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (lowCount (fun n ↦ weight n (A n)) T N : ℝ) / N)
      Filter.atTop (nhds 0) :=
  theoremB_of_mertens_var b A hA hMertens hVar_roughTrunc T

end Erdos460.PeriodVariance

end

/-! ## RoughMinorant -/
section

open Filter Finset
open scoped Topology
open Erdos460.DensityOne

namespace RoughDensityOne460

/-- The residue-form predicate `RoughOffset a n` gives the FC `Rough n a` for `a < n`. -/
theorem roughOffset_rough {a n : ℕ} (han : a < n) (h : RoughOffset a n) :
    FCReference.Erdos460.Rough n a := by
  rintro ⟨p, hp, hpa, hpd⟩
  apply h p hp hpa
  have he : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by omega
  rw [← he]
  exact Int.natCast_dvd_natCast.mpr hpd

/-- The periodic truncation is a minorant of the FC rough sum once `n > D`. -/
theorem roughTrunc_le_roughSum {D n : ℕ} (hDn : D < n) :
    roughTrunc D n ≤ FCReference.Erdos460.roughSum true n := by
  classical
  unfold roughTrunc FCReference.Erdos460.roughSum
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, hD⟩ := Finset.mem_Icc.mp ha1
    have han : a < n := by omega
    have hr := roughOffset_rough han ha2
    exact Finset.mem_filter.mpr
      ⟨FCReference.Erdos460.RoughTail.rough_mem_selected true h1 han hr, hr⟩
  · intro _ _ _
    positivity

end RoughDensityOne460

end

/-! ## ProgressionCover -/
section

/-!
# Sparse periodic covers along arithmetic progressions

If a set admits arbitrarily sparse covers modulo primorials (up to a finite
initial segment), high frequency on a long progression forces its step to
have many different prime divisors. All bounds are independent of the start.
-/

namespace Progression460
open Finset

/-- Positions in the first N terms of an arithmetic progression that lie in E. -/
noncomputable def hits (E : ℕ → Prop) (a q N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun i => E (a + q * i)

theorem mem_hits {E : ℕ → Prop} {a q N i : ℕ} :
    i ∈ hits E a q N ↔ i < N ∧ E (a + q * i) := by
  classical
  simp [hits]

/-- Within each block of length P/gcd(P,q), the residues are distinct.
The quotient records which block the index came from. -/
theorem block_bound {E : ℕ → Prop} {P u a q N : ℕ} {B : Finset ℕ}
    (hp : 0 < P) (hq : 0 < q)
    (cover : ∀ n, u ≤ n → E n → n % P ∈ B) :
    (hits E a q N).card ≤ u + (N / (P / P.gcd q) + 1) * B.card := by
  let t := P / P.gcd q
  let H := hits E a q N
  have h : H \ range u ⊆ H := sdiff_subset
  have bound : (H \ range u).card ≤ ((range (N / t + 1)) ×ˢ B).card := by
    apply card_le_card_of_injOn (fun i => (i / t, (a + q * i) % P))
    · intro i hi
      obtain ⟨hin, hiE⟩ := mem_hits.mp (h hi)
      have hui := (mem_sdiff.mp hi).2
      have hui' : u ≤ i := Nat.le_of_not_gt fun hlt => hui (mem_range.mpr hlt)
      have hii : i ≤ q * i := Nat.le_mul_of_pos_left i hq
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hin.le)),
        cover _ (hui'.trans (hii.trans (Nat.le_add_left _ _))) hiE⟩
    · intro i _ j _ hij
      have hdiv : i / t = j / t := congrArg Prod.fst hij
      have heq : a + q * i ≡ a + q * j [MOD P] := congrArg Prod.snd hij
      have hmod : i % t = j % t :=
        (Nat.ModEq.add_left_cancel' a heq).cancel_left_div_gcd hp
      calc
        i = i % t + t * (i / t) := (Nat.mod_add_div i t).symm
        _ = j := by rw [hmod, hdiv, Nat.mod_add_div]
  rw [card_product, card_range] at bound
  have sub : H ⊆ range u ∪ (H \ range u) := by
    intro i hi
    by_cases hu : i ∈ range u
    · exact mem_union.mpr (.inl hu)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi, hu⟩))
  have ht := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at ht
  exact ht.trans (Nat.add_le_add_left bound _)

/-- A single sparse cover controls all steps whose common divisor with
the period is at most G. The factor 4 absorbs both incomplete ends. -/
theorem sparse_bound {E : ℕ → Prop} {P u a q N k G : ℕ} {B : Finset ℕ}
    (hp : 0 < P) (hq : 0 < q)
    (cover : ∀ n, u ≤ n → E n → n % P ∈ B)
    (sparse : 4 * k * G * B.card ≤ P)
    (hG : P.gcd q ≤ G) (hN : max (2 * k * u) P ≤ N) :
    k * (hits E a q N).card ≤ N := by
  let t := P / P.gcd q
  have small : 4 * k * B.card ≤ t := by
    apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left q hp)).mpr
    calc
      _ ≤ 4 * k * B.card * G := Nat.mul_le_mul_left _ hG
      _ = 4 * k * G * B.card := Nat.mul_right_comm _ _ _
      _ ≤ P := sparse
  have h₁ := (le_max_left _ _).trans hN
  have h₂ : t ≤ N := (Nat.div_le_self _ _).trans ((le_max_right _ _).trans hN)
  have h₃ : 4 * k * ((N / t + 1) * B.card) ≤ N + N := by
    calc
      _ = (N / t + 1) * (4 * k * B.card) := Nat.mul_left_comm _ _ _
      _ ≤ (N / t + 1) * t := Nat.mul_le_mul_left _ small
      _ ≤ N + N := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) h₂
  have h₄ := Nat.mul_le_mul_left k
    (block_bound (a := a) (N := N) hp hq cover)
  rw [Nat.mul_add] at h₄
  change 4 * k * ((N / (P / P.gcd q) + 1) * B.card) ≤ N + N at h₃
  rw [Nat.mul_assoc] at h₁ h₃
  omega

end Progression460

end

/-! ## ProgressionTower -/
section

namespace Progression460
open Finset

/-- Arbitrarily sparse covers of E, after discarding a finite prefix. -/
def SparseCovers (E : ℕ → Prop) : Prop :=
  ∀ d m : ℕ, ∃ D u : ℕ, d ≤ D ∧ ∃ B : Finset ℕ,
    m * B.card ≤ primorial D ∧ ∀ n, u ≤ n → E n → n % primorial D ∈ B

/-- A large common divisor with a squarefree period needs a new prime. -/
theorem fresh_prime {d D q : ℕ}
    (h : primorial d < (primorial D).gcd q) :
    ∃ p : ℕ, p.Prime ∧ d < p ∧ p ≤ D ∧ p ∣ q := by
  let g := (primorial D).gcd q
  have hgd : g ∣ primorial D := Nat.gcd_dvd_left _ _
  have hg : Squarefree g := (squarefree_primorial D).squarefree_of_dvd hgd
  by_contra! hn
  have sub : g.primeFactors ⊆ Nat.primesLE d := by
    intro p hp
    obtain ⟨hpp, hpg, _⟩ := Nat.mem_primeFactors.mp hp
    have hpD := hpp.dvd_primorial_iff.mp (hpg.trans hgd)
    have hpq := hpg.trans (Nat.gcd_dvd_right (primorial D) q)
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun hdp => hn p hpp hdp hpD hpq, hpp⟩
  have hd : g ∣ primorial d := by
    have hprod := Finset.prod_dvd_prod_of_subset g.primeFactors (Nat.primesLE d) id sub
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hg, primorial_eq_prod_primesLE]
      using hprod
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (primorial_pos d) hd)) h

/-- Once a lower cutoff d is prescribed, one fixed interval (d,D] has
to contain a prime divisor of every step witnessing high frequency. -/
theorem compulsory_interval {E : ℕ → Prop} (hs : SparseCovers E) (k d : ℕ) :
    ∃ D L : ℕ, d ≤ D ∧ ∀ a q N : ℕ, 0 < q → L ≤ N →
      N < k * (hits E a q N).card → ∃ p : ℕ, p.Prime ∧ d < p ∧ p ≤ D ∧ p ∣ q := by
  obtain ⟨D, u, hd, B, hB, cover⟩ := hs d (4 * k * primorial d)
  refine ⟨D, max (2 * k * u) (primorial D), hd, ?_⟩
  intro a q N hq hN hmany
  apply fresh_prime
  exact lt_of_not_ge fun hg =>
    (not_le_of_gt hmany) (sparse_bound (primorial_pos D) hq cover hB hg hN)

/-- A fixed finite band, independent of both start and step, must
contain r distinct prime factors of every sufficiently long bad step. -/
theorem many_factors {E : ℕ → Prop} (hs : SparseCovers E) (k r d : ℕ) :
    ∃ U L : ℕ, d ≤ U ∧ ∀ a q N : ℕ, 0 < q → L ≤ N →
      N < k * (hits E a q N).card →
      r ≤ (q.primeFactors.filter fun p => d < p ∧ p ≤ U).card := by
  induction r generalizing d with
  | zero => exact ⟨d, 0, le_rfl, fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨D, L, hd, hI⟩ := compulsory_interval hs k d
    obtain ⟨U, M, hD, hJ⟩ := ih D
    refine ⟨U, max L M, hd.trans hD, ?_⟩
    intro a q N hq hN hmany
    obtain ⟨p, hp, hdp, hpD, hpq⟩ :=
      hI a q N hq ((le_max_left _ _).trans hN) hmany
    have hcount := hJ a q N hq ((le_max_right _ _).trans hN) hmany
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt hcount
    apply Finset.card_lt_card
    constructor
    · intro x hx
      obtain ⟨hxq, hxD, hxU⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxq, hd.trans_lt hxD, hxU⟩
    · intro hsub
      have hp' : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
      have hmem := hsub (mem_filter.mpr ⟨hp', hdp, hpD.trans hD⟩)
      exact (not_lt_of_ge hpD) (mem_filter.mp hmem).2.1

/-- Uniform in the start and in all positive steps with ≤ r distinct prime factors. -/
theorem uniform_bound {E : ℕ → Prop} (hs : SparseCovers E) (k r : ℕ) :
    ∃ L : ℕ, ∀ a q N : ℕ, 0 < q → q.primeFactors.card ≤ r → L ≤ N →
      k * (hits E a q N).card ≤ N := by
  obtain ⟨U, L, _, h⟩ := many_factors hs k (r + 1) 0
  refine ⟨L, ?_⟩
  intro a q N hq hr hN
  by_contra! hbad
  have hmany := h a q N hq hN hbad
  exact (Nat.not_succ_le_self r) (hmany.trans ((card_filter_le _ _).trans hr))

end Progression460

end

/-! ## Uniform460 -/
section

/-!
# Uniform sparseness in Erdős 460(i) and (iii)

The conclusion bounds the fraction of low terms in every long progression
with boundedly many distinct prime factors in the positive step. The cutoff
in length depends on the threshold, the requested fraction and the number
of prime factors. A single isolated low term remains possible.
-/

namespace Progression460

open Finset Filter
open Erdos460.DensityOne
open FCReference.Erdos460

/-- Convert the elementary Euler estimate to the totient normalization. -/
theorem mertensLower_holds : MertensLower := by
  obtain ⟨c, hc, h⟩ := elementary_mertens
  refine ⟨c, hc, fun a ha => ?_⟩
  rw [totient_primorial_div, _root_.primeFactors_primorial]
  exact h a ha

/-- The periodic prefix has an arbitrarily small fraction of low residues.
This uses the period variance, not just natural density of actual low values. -/
theorem few_residues (T : ℝ) (d m : ℕ) :
    ∃ D : ℕ, d ≤ D ∧ m * lowCount (roughTrunc D) T (primorial D) ≤ primorial D := by
  obtain ⟨K, hK⟩ := Erdos460.PeriodVariance.hVar_roughTrunc
  let R : ℝ := m * max K 0 + 1
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hK0 := le_max_right K (0 : ℝ)
  have hR : 1 ≤ R := le_add_of_nonneg_left (mul_nonneg hm hK0)
  have hmean := tendsto_periodMean_of_mertens mertensLower_holds
  obtain ⟨D, hD, hμ⟩ :=
    ((eventually_ge_atTop d).and (hmean.eventually (eventually_ge_atTop (T + R)))).exists
  refine ⟨D, hD, ?_⟩
  let P := primorial D
  let μ := periodMean (roughTrunc D) P
  let V := periodVar (roughTrunc D) P
  let c := lowCount (roughTrunc D) T P
  change T + R ≤ μ at hμ
  have hdiff : 1 ≤ μ - T := by linarith
  have hV : (m : ℝ) * V ≤ (μ - T) ^ 2 := by
    have hv : V ≤ max K 0 := (hK D).trans (le_max_left _ _)
    have hr : (m : ℝ) * max K 0 + 1 ≤ μ - T := by
      change R ≤ μ - T
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hv hm]
  have hc : (c : ℝ) * (μ - T) ^ 2 ≤ P * V :=
    lowCount_period_mul_le (primorial_pos D) (show T < μ by linarith)
  have hreal : (m : ℝ) * c ≤ P := by
    apply le_of_mul_le_mul_right _ (show 0 < (μ - T) ^ 2 by nlinarith)
    calc
      _ = (m : ℝ) * (c * (μ - T) ^ 2) := mul_assoc _ _ _
      _ ≤ m * ((P : ℝ) * V) := mul_le_mul_of_nonneg_left hc hm
      _ = (P : ℝ) * (m * V) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
  change m * c ≤ P
  exact_mod_cast hreal

/-- Low rough or low full weight at the same endpoint, under the anchored rule. -/
def lowEither (T : ℝ) (n : ℕ) : Prop :=
  roughSum true n ≤ T ∨ totalSum true n ≤ T

theorem rough_le_full (n : ℕ) : roughSum true n ≤ totalSum true n := by
  classical
  unfold roughSum totalSum
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

theorem lowEither_covers (T : ℝ) : SparseCovers (lowEither T) := by
  intro d m
  obtain ⟨D, hD, hsmall⟩ := few_residues T d m
  refine ⟨D, D + 1, hD,
    (range (primorial D)).filter (fun x => roughTrunc D x ≤ T), hsmall, ?_⟩
  intro n hn he
  have hr : roughSum true n ≤ T := he.elim id ((rough_le_full n).trans ·)
  have ht := (RoughDensityOne460.roughTrunc_le_roughSum (show D < n by omega)).trans hr
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (primorial_pos D)), ?_⟩
  rw [(roughTrunc_periodic D).map_mod_nat]
  exact ht

/-- Every fixed positive proportion and every fixed lower prime cutoff force
arbitrarily many distinct prime factors from a *fixed finite interval*. -/
theorem lowEither_forces_prime_factors (T : ℝ) (k r d : ℕ) :
    ∃ U L : ℕ, d ≤ U ∧ ∀ a q N : ℕ, 0 < q → L ≤ N →
      N < k * (hits (lowEither T) a q N).card →
      r ≤ (q.primeFactors.filter fun p => d < p ∧ p ≤ U).card :=
  many_factors (lowEither_covers T) k r d

/-- For k ≥ 1 at most a 1/k fraction of the positions have either sum ≤ T,
uniformly over all starts and all positive steps having at most r distinct primes. -/
theorem uniform_progressions (T : ℝ) (k r : ℕ) :
    ∃ L : ℕ, ∀ a q N : ℕ, 0 < q → q.primeFactors.card ≤ r → L ≤ N →
      k * (hits (lowEither T) a q N).card ≤ N :=
  uniform_bound (lowEither_covers T) k r

end Progression460

end

/-! ## Simultaneous -/
section

namespace Progression460
open Finset FCReference.Erdos460

/-- One common index works for t possibly unrelated progressions.
The bound on the index is independent of their starts and steps. -/
theorem simultaneous_high (T : ℝ) (r t : ℕ) :
    ∃ L : ℕ, ∀ a q : Fin t → ℕ, (∀ i, 0 < q i) →
      (∀ i, (q i).primeFactors.card ≤ r) →
      ∃ j < L, ∀ i, T < roughSum true (a i + q i * j) ∧
        T < totalSum true (a i + q i * j) := by
  classical
  obtain ⟨L, hL⟩ := uniform_progressions T (t + 1) r
  let N := L + 1
  refine ⟨N, ?_⟩
  intro a q hq hr
  let B := fun i => hits (lowEither T) (a i) (q i) N
  have cap : (t + 1) * (univ.biUnion B).card ≤ t * N := by
    calc
      _ ≤ (t + 1) * ∑ i, (B i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, (t + 1) * (B i).card := mul_sum _ _ _
      _ ≤ ∑ _i : Fin t, N := sum_le_sum fun i _ =>
        hL (a i) (q i) N (hq i) (hr i) (Nat.le_succ _)
      _ = _ := by simp
  have hlt : (univ.biUnion B).card < (range N).card := by
    rw [card_range]
    by_contra! hn
    have h := (Nat.mul_le_mul_left (t + 1) hn).trans cap
    rw [Nat.add_mul, Nat.one_mul] at h
    unfold N at h
    omega
  obtain ⟨j, hj, good⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, mem_range.mp hj, ?_⟩
  intro i
  have hh : ¬lowEither T (a i + q i * j) := fun he =>
    good (mem_biUnion.mpr ⟨i, mem_univ _, mem_hits.mpr ⟨mem_range.mp hj, he⟩⟩)
  exact ⟨lt_of_not_ge (fun he => hh (.inl he)), lt_of_not_ge (fun he => hh (.inr he))⟩

/-- Every starting point has a nearby run of t consecutive endpoints
with both sums above T. The distance bound can depend on T and t. -/
theorem high_run (T : ℝ) (t : ℕ) :
    ∃ L : ℕ, ∀ a : ℕ, ∃ j < L, ∀ i < t,
      T < roughSum true (a + j + i) ∧ T < totalSum true (a + j + i) := by
  obtain ⟨L, hL⟩ := simultaneous_high T 0 t
  refine ⟨L, ?_⟩
  intro a
  obtain ⟨j, hj, h⟩ := hL (fun i => a + i.val) (fun _ => 1)
    (fun _ => Nat.one_pos) (by simp)
  refine ⟨j, hj, ?_⟩
  intro i hi
  simpa only [one_mul, Nat.add_right_comm a i j] using h ⟨i, hi⟩

end Progression460

end

#print axioms Progression460.block_bound
#print axioms Progression460.sparse_bound
#print axioms Progression460.fresh_prime
#print axioms Progression460.compulsory_interval
#print axioms Progression460.many_factors
#print axioms Progression460.uniform_bound
#print axioms Progression460.harmonic_le
#print axioms Progression460.euler_lower
#print axioms Progression460.sum_primes_log
#print axioms Progression460.elementary_mertens
#print axioms Erdos460.PeriodVariance.periodVar_roughTrunc_le
#print axioms Progression460.mertensLower_holds
#print axioms Progression460.few_residues
#print axioms Progression460.rough_le_full
#print axioms Progression460.lowEither_covers
#print axioms Progression460.lowEither_forces_prime_factors
#print axioms Progression460.uniform_progressions
#print axioms Progression460.simultaneous_high
#print axioms Progression460.high_run
/-! ## What the covering argument cannot prove

This set is an example about periodic covers alone. Its elements have
no asserted relation to the low values of either Erdős sum.
-/
namespace Progression460

def model (n : ℕ) : Prop :=
  ∃ i j : ℕ, j < i ∧ n = primorial i + primorial i * j

/-- The sparse-cover hypothesis allows arbitrarily long progressions
above any cutoff if the step is unrestricted. -/
theorem cover_limitation :
    SparseCovers model ∧
    ∀ L A : ℕ, ∃ a q : ℕ, A < a ∧ 0 < q ∧ ∀ j < L, model (a + q * j) := by
  constructor
  · intro d m
    let D := d + m + 3
    have hD : 2 < D := by omega
    have hP := lt_primorial_self hD
    refine ⟨D, primorial D + primorial D * D + 1, by omega, {0}, ?_, ?_⟩
    · rw [Finset.card_singleton, Nat.mul_one]
      omega
    · rintro n hn ⟨i, j, hji, rfl⟩
      have hDi : D ≤ i := by
        by_contra! hi
        have hpi := primorial_mono hi.le
        have hx := Nat.mul_le_mul hpi (hji.trans hi).le
        omega
      have hd := primorial_dvd_primorial hDi
      exact Finset.mem_singleton.mpr
        (Nat.mod_eq_zero_of_dvd (dvd_add hd (dvd_mul_of_dvd_left hd j)))
  · intro L A
    let i := L + A + 3
    have hi : 2 < i := by omega
    exact ⟨primorial i, primorial i, lt_trans (by omega) (lt_primorial_self hi),
      primorial_pos i, fun j hj => ⟨i, j, by omega, rfl⟩⟩

end Progression460

#print axioms Progression460.cover_limitation
