module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity.Basic
@[expose] public section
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

/-!
# Retaining every prime while defeating every prime test in a finite prefix

The six-prime Sierpiński cover of 271129 is classical. See Cowles and
Gamboa, arXiv:1110.4671. We apply it with the exponent reversed modulo 24,
using the gcd with 2^24 - 1 to check all six primes together. The same
calculation works for the second centre 271577.

An even endpoint agrees with this odd centre at every odd prime through B.
Any odd offset t above the centre with a non-power-of-two difference then
has an odd blocker strictly below t/2. The cover rules out a power-of-two
difference for prime t. This works simultaneously for all shell starts
above the same fixed centre. The endpoint depends on the upper cutoff B.
-/


namespace Simultaneous

private theorem cover_table {c : ℕ} (hc : c = 271129 ∨ c = 271577) :
    ∀ r : Fin 24, 1 < Nat.gcd (c + 2 ^ r.val) 16777215 ∧
      Nat.gcd (c + 2 ^ r.val) 16777215 ≤ 241 := by
  rcases hc with rfl | rfl <;> decide +kernel

/-- Reversing the Sierpiński cover excludes every surviving prime offset. -/
theorem cover {c : ℕ} (hc : c = 271129 ∨ c = 271577) (k : ℕ) : ¬ Nat.Prime (c + 2 ^ k) := by
  have hpow : 2 ^ 24 ≡ 1 [MOD 16777215] := by decide
  have hmod : 2 ^ k ≡ 2 ^ (k % 24) [MOD 16777215] := by
    calc
      2 ^ k = 2 ^ (24 * (k / 24) + k % 24) := by rw [Nat.div_add_mod]
      _ = (2 ^ 24) ^ (k / 24) * 2 ^ (k % 24) := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (k / 24) * 2 ^ (k % 24) [MOD 16777215] :=
        (hpow.pow _).mul_right _
      _ = _ := by rw [one_pow, one_mul]
  have heq : (c + 2 ^ k) % 16777215 = (c + 2 ^ (k % 24)) % 16777215 :=
    hmod.add_left _
  have hg : Nat.gcd (c + 2 ^ k) 16777215 =
      Nat.gcd (c + 2 ^ (k % 24)) 16777215 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, heq, ← Nat.gcd_rec, Nat.gcd_comm]
  obtain ⟨hlo, hhi⟩ := cover_table hc ⟨k % 24, Nat.mod_lt _ (by decide)⟩
  intro hp
  have hd := hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ 16777215)
  rw [hg] at hd
  change 1 < Nat.gcd (c + 2 ^ (k % 24)) 16777215 at hlo
  change Nat.gcd (c + 2 ^ (k % 24)) 16777215 ≤ 241 at hhi
  have hgt : 241 < c + 2^k := Nat.lt_of_lt_of_le (by omega : 241 < c) (Nat.le_add_right _ _)
  exact (ne_of_lt (lt_of_le_of_lt hhi hgt)) (hd.resolve_left (ne_of_gt hlo))

/-- Either a positive integer is a power of two or it has an odd prime divisor. -/
theorem support (d : ℕ) (hd : 0 < d) :
    (∃ k : ℕ, d = 2 ^ k) ∨ (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hone : d = 1
    · exact Or.inl ⟨0, hone⟩
    by_cases he : 2 ∣ d
    · obtain ⟨x, rfl⟩ := he
      rcases ih x (by omega) (by omega) with ⟨k, hk⟩ | ⟨q, hq, hne, hqd⟩
      · exact Or.inl ⟨k + 1, by rw [hk, pow_succ, Nat.mul_comm]⟩
      · exact Or.inr ⟨q, hq, hne, dvd_mul_of_dvd_right hqd _⟩
    · exact Or.inr ⟨d.minFac, Nat.minFac_prime hone,
        fun h => he (h ▸ Nat.minFac_dvd d), Nat.minFac_dvd _⟩

/-- Power-of-two gaps are the only possible exceptions to the strict half bound. -/
theorem support_gap {c B n t : ℕ} (hn : B < n)
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → n % q = c % q)
    (hc : 0 < c) (hct : c < t) (ht : t ≤ B) (he : 2 ∣ t - c)
    (hgap : ∀ k : ℕ, t ≠ c + 2 ^ k) :
    2 * (n - t).minFac < t := by
  obtain ⟨d, hd⟩ := he
  rcases support d (by omega) with ⟨k,hk⟩ | ⟨q,hq,hne,hqd⟩
  · apply False.elim
    apply hgap (k + 1)
    rw [pow_succ, ← hk]
    omega
  have hqle := Nat.le_of_dvd (by omega : 0 < d) hqd
  have hdiv : q ∣ t - c := by rw [hd]; exact dvd_mul_of_dvd_right hqd _
  have hmod : c % q = t % q := (Nat.modEq_iff_dvd' hct.le).mpr hdiv
  have hdiv' : q ∣ n - t := (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mp
    (hmod.symm.trans (hr q hq hne (by omega)).symm)
  have hmin := Nat.minFac_le_of_dvd hq.two_le hdiv'
  omega

/-- One odd multiple simultaneously enforces all the required congruences. -/
private theorem odd_multiple (B : ℕ) :
    ∃ m : ℕ, m % 2 = 1 ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → q ∣ m := by
  induction B with
  | zero =>
    refine ⟨1, rfl, fun q hq _ hle => ?_⟩
    have := hq.pos
    omega
  | succ B ih =>
    obtain ⟨m, hm, hall⟩ := ih
    by_cases h : (B + 1).Prime ∧ B + 1 ≠ 2
    · have ho : (B + 1) % 2 = 1 := (h.1.eq_two_or_odd).resolve_left h.2
      refine ⟨m * (B+1), by rw [Nat.mul_mod, hm, ho], ?_⟩
      intro q hq hne hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact Nat.dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (hall q hq hne (by omega)) _
    · refine ⟨m, hm, ?_⟩
      intro q hq hne hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact False.elim (h ⟨hq,hne⟩)
      · exact hall q hq hne (by omega)

/-- An even endpoint realizing the entire odd-prime pattern. -/
theorem realize {c : ℕ} (hc : c = 271129 ∨ c = 271577) (B N : ℕ) :
    ∃ n : ℕ, N < n ∧ B < n ∧ 2 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → n % q = c % q := by
  obtain ⟨m, hm, hall⟩ := odd_multiple B
  let s := 2 * (N+B) + 1
  have hs : s % 2 = 1 := by unfold s; omega
  have hge := Nat.le_mul_of_pos_left s (by omega : 0 < m)
  have he : 2 ∣ m * s + c := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hm, hs]
    omega
  refine ⟨m * s + c, by unfold s at *; omega, by unfold s at *; omega, he, ?_⟩
  intro q hq hne hle
  have hd := dvd_mul_of_dvd_left (hall q hq hne hle) s
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

/-- The lower cutoff is independent of the upper cutoff. For every shell
contained in (c,B], the least blocker lies below that shell. -/
theorem simultaneous {c : ℕ} (hc : c = 271129 ∨ c = 271577) (B N : ℕ) :
    ∃ n : ℕ, N < n ∧ B < n ∧ 2 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → n % q = c % q) ∧
      ∀ t : ℕ, t.Prime → c < t → t ≤ B → ¬ t ∣ n ∧ 2 * (n - t).minFac < t := by
  obtain ⟨n, hN, hn, he, hr⟩ := realize hc B N
  refine ⟨n, hN, hn, he, hr, ?_⟩
  intro t hp hct ht
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨?_, support_gap hn hr (by omega) hct ht (by omega) ?_⟩
  · intro hd
    have hmod := hr t hp (by omega) ht
    rw [Nat.mod_eq_of_lt hct, Nat.mod_eq_zero_of_dvd hd] at hmod
    omega
  · intro k hk
    exact cover hc k (hk ▸ hp)

end Simultaneous

/-
Finite proof of divergence for prime reciprocal tails.
The support induction is adapted from Svyable/erdos-460 at b8239c46c9c78dba60356739499300e62af9ea51,
research/CumulativeEscape.lean and research/ExceptionPincer.lean, under the MIT license.
-/

open Finset
namespace PrimeTail

noncomputable def supported (E : Finset ℕ) (D : ℕ) : Finset ℕ :=
  open Classical in (Icc 1 D).filter fun a => ∀ q : ℕ, q.Prime → q ∣ a → q ∈ E
private theorem supp {a D : ℕ} {E : Finset ℕ} :
    a ∈ supported E D ↔ a ∈ Icc 1 D ∧ ∀ q : ℕ, q.Prime → q ∣ a → q ∈ E := by
  classical
  exact mem_filter

theorem smooth_bill_euler (E : Finset ℕ) (D : ℕ) (pr : ∀ q ∈ E, Nat.Prime q) :
    (∑ a ∈ supported E D, 1 / (a:ℝ)) ≤ (∏ q ∈ E, ((q:ℝ)/((q:ℝ)-1))) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have sub : supported ∅ D ⊆ {1} := by
      intro a ha
      by_contra h
      obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by simpa using h)
      exact notMem_empty p ((supp.mp ha).2 p hp pa)
    have := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)
    simpa using this
  | @insert q E nq ih =>
    let F := supported (insert q E) D
    let U := F.filter (fun a => q ∣ a)
    have hq := (pr q (mem_insert_self _ _)).two_le
    have back : ∀ a ∈ U, a/q ∈ F := by
      intro a ha
      obtain ⟨h,d⟩ := mem_filter.mp ha
      obtain ⟨ran,fac⟩ := supp.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp ran
      refine supp.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo d) (by omega),
        (Nat.div_le_self a q).trans hi⟩,?_⟩
      intro p hp div
      exact fac p hp (dvd_trans div (Nat.div_dvd_of_dvd d))
    have inj : Set.InjOn (fun a : ℕ => a/q) (U : Set ℕ) := by
      intro a ha b hb e
      change a/q = b/q at e
      have t := congrArg (fun x => q*x) e
      change q*(a/q) = q*(b/q) at t
      rwa [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hb).2] at t
    have scaled : (q:ℝ) * (∑ a ∈ U, 1 / (a:ℝ)) ≤ ∑ a ∈ F, 1 / (a:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum_of_injOn (fun a => a/q) inj (image_subset_iff.mpr back) ?_ ?_
      · intro a ha
        have eq : (q:ℝ) * ((a/q : ℕ) : ℝ) = a := by
          exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp ha).2
        have pos : 0 < a := (mem_Icc.mp (supp.mp (mem_filter.mp ha).1).1).1
        have v : 0 < a/q := (mem_Icc.mp (supp.mp (back a ha)).1).1
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact eq.le
      · intros; positivity
    have sub : F \ U ⊆ supported E D := by
      intro a ha
      obtain ⟨h,notu⟩ := mem_sdiff.mp ha
      refine supp.mpr ⟨(supp.mp h).1,?_⟩
      intro p hp d
      rcases mem_insert.mp ((supp.mp h).2 p hp d) with e | t
      · exact False.elim (notu (mem_filter.mpr ⟨h,e ▸ d⟩))
      · exact t
    have rest := (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)).trans (ih fun r hr => pr r (mem_insert_of_mem hr))
    have bal := sum_sdiff (f := fun a : ℕ => 1 / (a:ℝ)) (show U ⊆ F from filter_subset _ _)
    rw [Finset.prod_insert nq]
    change (∑ a ∈ F, 1 / (a:ℝ)) ≤ _
    have qpos : 0 < (q:ℝ) - 1 := by
      exact sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ qpos).mpr
    have qrpos : 0 ≤ (q:ℝ) := by positivity
    have r := mul_le_mul_of_nonneg_left rest qrpos
    have qbal := congrArg (fun x : ℝ => (q:ℝ)*x) bal
    nlinarith [scaled, qbal, r]

theorem harmonic_dyadic (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ a ∈ Icc (1 : ℕ) (2 ^ m), 1 / (a : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let A : ℕ := 2 ^ m
    have hA : 0 < A := by unfold A; positivity
    have hi : 0 < (A:ℝ) := by exact_mod_cast hA
    have block : (1:ℝ)/2 ≤ ∑ a ∈ Ioc A (A*2), 1 / (a:ℝ) := by
      calc
        (1:ℝ)/2 = ∑ _ ∈ Ioc A (A*2), 1 / ((A:ℝ)*2) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show A*2-A=A by omega]
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro a ha
          obtain ⟨lo,hi'⟩ := mem_Ioc.mp ha
          exact one_div_le_one_div_of_le (by exact_mod_cast hA.trans lo)
            (by exact_mod_cast hi')
    have hdis : Disjoint (Icc 1 A) (Ioc A (A*2)) := by
      apply disjoint_left.mpr
      intro a ha hb
      exact not_lt.mpr (mem_Icc.mp ha).2 (mem_Ioc.mp hb).1
    have he : Icc 1 (A*2) = Icc 1 A ∪ Ioc A (A*2) := by
      ext a
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    rw [pow_succ,he,sum_union hdis]
    push_cast
    change (m:ℝ)/2 ≤ ∑ a ∈ Icc 1 A, 1 / (a:ℝ) at ih
    linarith

theorem harmonic_cap (K : ℕ) :
    (∑ a ∈ Icc 1 K, 1 / (a:ℝ)) ≤
      Real.exp (2 * ∑ p ∈ (Icc 1 K).filter Nat.Prime, 1/(p:ℝ)) := by
  let P := (Icc 1 K).filter Nat.Prime
  have pr : ∀ p ∈ P, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hsub : Icc 1 K ⊆ supported P K := by
    intro a ha
    refine supp.mpr ⟨ha,fun p hp hd => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,?_⟩,hp⟩⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    exact (Nat.le_of_dvd lo hd).trans hi
  apply (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1/(a:ℝ)) hsub
    (by intros; positivity)).trans
  apply (smooth_bill_euler P K pr).trans
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (pr p hp).one_lt
    exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (pr p hp).two_le
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hp0 : 0 < (p:ℝ) := by linarith
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    nlinarith

/-- The prime tail exceeds any requested height at a finite cutoff. -/
theorem exists_large (L : ℕ) (C : ℝ) :
    ∃ K : ℕ, C < ∑ p ∈ (Finset.Icc L K).filter Nat.Prime, 1/(p:ℝ) := by
  let H := (range L).filter Nat.Prime
  let X := ∑ p ∈ H, 1/(p:ℝ)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * Real.exp (2 * (X + C)))
  let K : ℕ := 2 ^ m
  let P := (Icc 1 K).filter Nat.Prime
  let T := (Icc L K).filter Nat.Prime
  refine ⟨K,?_⟩
  have hsub : P ⊆ H ∪ T := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    by_cases hl : p < L
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hl,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨le_of_not_gt hl,(mem_Icc.mp hi).2⟩,hp⟩)
  have hdis : Disjoint H T := by
    apply disjoint_left.mpr
    intro p hp ht
    exact not_lt.mpr (mem_Icc.mp (mem_filter.mp ht).1).1
      (mem_range.mp (mem_filter.mp hp).1)
  have hs := sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (1:ℝ)/p) hsub (by intros; positivity)
  rw [sum_union hdis] at hs
  by_contra! h
  have hC : (∑ p ∈ P, 1/(p:ℝ)) ≤ X + C := hs.trans (add_le_add_right h _)
  have bound := (harmonic_dyadic m).trans ((harmonic_cap K).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC (by norm_num))))
  linarith

end PrimeTail

#print axioms PrimeTail.exists_large

/-!
For a fixed odd centre c > 1 and an even endpoint n that agrees with c
modulo every odd prime through B, the greedy scan must select c + 2p
for each prime p > c with c + 2p ≤ B. These are proper offsets.
Rough offsets in the same range are exactly the shifted powers of two.
All statements use the strict Formal Conjectures scan with zero included.
-/

namespace FCReference.Erdos460.OddCentre

structure Profile (c B n : ℕ) : Prop where
  gt : 1 < c
  odd : c % 2 = 1
  lt : B < n
  even : 2 ∣ n
  agree : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ B → n % q = c % q

variable {c B n a t p : ℕ}

/-- The zero anchor persists, and every positive selection is coprime to it. -/
theorem anchored (n t : ℕ) (hn : 0 < n) :
    0 ∈ greedyPrefix true n t ∧
    ∀ b ∈ greedyPrefix true n t, b ≤ t ∧ (b ≠ 0 → Nat.Coprime (n-b) n) := by
  induction t with
  | zero => simp [greedyPrefix]
  | succ t ih =>
    rw [greedyPrefix]
    split
    · rename_i h
      refine ⟨Finset.mem_insert_of_mem ih.1, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · refine ⟨le_rfl, fun _ => ?_⟩
        rcases h with he | h
        · rw [he]
          have heq : n-1+1=n := by omega
          conv_rhs => rw [← heq]
          simp
        · simpa using h 0 ih.1
      · exact ⟨Nat.le_succ_of_le (ih.2 b hb).1, (ih.2 b hb).2⟩
    · exact ⟨ih.1, fun b hb => ⟨Nat.le_succ_of_le (ih.2 b hb).1, (ih.2 b hb).2⟩⟩

theorem persist (h : a ∈ greedyPrefix true n t) (htu : t ≤ B) :
    a ∈ greedyPrefix true n B := by
  induction B, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    rw [greedyPrefix]
    split
    · exact Finset.mem_insert_of_mem ih
    · exact ih

theorem enter (ha : 0 < a) (han : a < n)
    (hf : ∀ b ∈ greedyPrefix true n (a-1), Nat.Coprime (n-a) (n-b)) :
    a ∈ selected true n := by
  refine Finset.mem_filter.mpr ⟨persist (t := a) ?_ (by omega), ha, han⟩
  cases a with
  | zero => omega
  | succ a =>
    change ∀ b ∈ greedyPrefix true n a, Nat.Coprime (n-(a+1)) (n-b) at hf
    rw [greedyPrefix, ite_eq_left (Or.inr hf)]
    exact Finset.mem_insert_self _ _

theorem centre_dvd (h : Profile c B n) (hp : p.Prime) (hne : p ≠ 2) (hpB : p ≤ B)
    (hc : c ≤ a) (ha : a ≤ B) : p ∣ n - a ↔ p ∣ a - c := by
  have hn := h.lt
  rw [← Nat.modEq_iff_dvd' (show a ≤ n by omega), ← Nat.modEq_iff_dvd' hc]
  change a % p = n % p ↔ c % p = a % p
  rw [h.agree p hp hne hpB, eq_comm]

theorem centre_blocked (h : Profile c B n) (hcB : c ≤ B) :
    ¬ Nat.Coprime (n-c) n := by
  have hc := h.gt
  obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have hq2 : q ≠ 2 := by
    intro he
    have := h.odd
    subst q
    omega
  have hqB := (Nat.le_of_dvd (by omega : 0<c) hqc).trans hcB
  have hd := (centre_dvd h hq hq2 hqB (le_refl c) hcB).mpr (by simp)
  have hqn := Nat.dvd_of_mod_eq_zero ((h.agree q hq hq2 hqB).trans
    (Nat.mod_eq_zero_of_dvd hqc))
  exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hd hqn

theorem doubled_prime (h : Profile c B n) (hp : p.Prime)
    (hcp : c < p) (hb : c+2*p ≤ B) :
    c+2*p ∈ selected true n ∧ Proper n (c+2*p) := by
  have hn := h.lt
  have ho := h.odd
  have hc := h.gt
  have he := h.even
  have hp2 : p ≠ 2 := by omega
  have hop := hp.eq_two_or_odd.resolve_left hp2
  refine ⟨enter (by omega) (by omega) ?_, p, hp, by omega,
    (centre_dvd h hp hp2 (by omega) (by omega) hb).mpr (by simp)⟩
  intro b hsel
  obtain ⟨hle,hcop⟩ := (anchored n (c+2*p-1) (by omega)).2 b hsel
  by_contra hbad
  obtain ⟨q,hq,hqd,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hd := Nat.dvd_sub hqb hqd
  rw [show n-b-(n-(c+2*p))=c+2*p-b by omega] at hd
  have hmax := Nat.le_of_dvd (by omega : 0<c+2*p-b) hd
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hmul := (centre_dvd h hq hq2 (by omega) (by omega) hb).mp hqd
  rw [Nat.add_sub_cancel_left] at hmul
  have heq : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    ((hq.dvd_mul.mp hmul).resolve_left (fun h2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)))
  subst q
  obtain ⟨k,hk⟩ := hd
  have hk3 : k<3 := by
    by_contra! hge
    have := Nat.mul_le_mul_left p hge
    omega
  have hkcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hkcases with rfl | rfl | rfl
  · simp at hk
    omega
  · simp at hk
    have h2 : 2 ∣ n-b := by omega
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h2 he (hcop (by omega))
  · have hbc : b=c := by omega
    subst b
    exact centre_blocked h (by omega) (hcop (by omega))

end FCReference.Erdos460.OddCentre

/-! Exact rough support and a uniform bound for the rough prefix. -/

namespace FCReference.Erdos460.OddCentre

variable {c B n a : ℕ}

theorem rough_iff (h : Profile c B n) (hc : c < a) (ha : a ≤ B) :
    Rough n a ↔ ∃ k : ℕ, 0 < k ∧ a = c + 2^k := by
  have hodd := h.odd
  have hn := h.lt
  have he := h.even
  have ht := h.gt
  constructor
  · intro hr
    have hna : ¬ 2 ∣ n-a := fun hd => hr ⟨2,Nat.prime_two,by omega,hd⟩
    rcases Simultaneous.support (a-c) (by omega) with ⟨k,hk⟩ | ⟨q,hq,hq2,hd⟩
    · exact ⟨k, Nat.pos_of_ne_zero (fun heq => by
        subst k
        rw [pow_zero] at hk
        omega), by omega⟩
    · have hqle := Nat.le_of_dvd (by omega : 0 < a-c) hd
      exact False.elim (hr ⟨q,hq,by omega,(centre_dvd h hq hq2 (by omega) hc.le ha).mpr hd⟩)
  · rintro ⟨k,hk,hak⟩ ⟨q,hq,hqa,hd⟩
    have hd2 : 2 ∣ 2^k := dvd_pow_self _ hk.ne'
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hqpow := (centre_dvd h hq hq2 (by omega) hc.le ha).mp hd
    rw [show a-c=2^k by omega] at hqpow
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqpow))

noncomputable def roughPrefix (n B : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected true n).filter (fun a => a ≤ B ∧ Rough n a), 1 / (a : ℝ)

noncomputable def startCost (c : ℕ) : ℝ := ∑ a ∈ Finset.Icc 1 c, 1 / (a : ℝ)

private theorem geometric (D : ℕ) :
    (∑ k ∈ Finset.range D, (1:ℝ) / 2^(k+1)) ≤ 1 - 1/(2:ℝ)^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (1 - 1/(2:ℝ)^D) + 1/2^(D+1) := add_le_add_left ih _
      _ = _ := by rw [pow_succ]; field_simp; ring

theorem rough_le (h : Profile c B n) : roughPrefix n B ≤ startCost c + 1 := by
  classical
  let f := fun k : ℕ => c + 2^(k+1)
  let A := Finset.Icc 1 c
  let D := (Finset.range B).image f
  let R := (selected true n).filter (fun a => a ≤ B ∧ Rough n a)
  have hd : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha'
    have := (Finset.mem_Icc.mp ha).2
    have : c+2^(k+1) ≤ c := this
    have := Nat.two_pow_pos (k+1)
    omega
  have hs : R ⊆ A ∪ D := by
    intro a har
    obtain ⟨hsel,hab,hr⟩ := Finset.mem_filter.mp har
    have hap := (Finset.mem_filter.mp hsel).2.1
    by_cases hac : a ≤ c
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hap,hac⟩)
    · obtain ⟨k,hk,hak⟩ := (rough_iff h (by omega) hab).mp hr
      cases k with
      | zero => omega
      | succ k =>
        have hk' := Nat.lt_two_pow_self (n := k+1)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega),
          hak.symm⟩)
  have hD : (∑ a ∈ D, (1:ℝ)/a) ≤ 1 := by
    unfold D
    calc
      _ ≤ ∑ k ∈ Finset.range B, (1:ℝ)/(f k) :=
        Finset.sum_image_le_of_nonneg (g := f) (f := fun a : ℕ => (1:ℝ)/a) (fun _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range B, (1:ℝ)/2^(k+1) := by
        apply Finset.sum_le_sum
        intro k _
        apply one_div_le_one_div_of_le (by positivity)
        unfold f
        push_cast
        exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := (geometric B).trans (sub_le_self _ (by positivity))
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (1:ℝ)/a) hs
    (by intros; positivity)
  rw [Finset.sum_union hd] at hu
  exact hu.trans (add_le_add_right hD _)

end FCReference.Erdos460.OddCentre

/-! The two centres have opposite residues modulo three. No theorem about
primes in progressions is needed to make one composite subfamily diverge. -/

namespace FCReference.Erdos460.OddCentre

def sources (c K : ℕ) : Finset ℕ :=
  (Finset.Icc 271578 K).filter (fun p => p.Prime ∧ 3 ∣ c+2*p)

noncomputable def supply (c K : ℕ) : ℝ :=
  ∑ p ∈ sources c K, 1/(p:ℝ)

private theorem source_split (K : ℕ) :
    (∑ p ∈ (Finset.Icc 271578 K).filter Nat.Prime, 1/(p:ℝ)) =
      supply 271129 K + supply 271577 K := by
  have he : (Finset.Icc 271578 K).filter Nat.Prime =
      sources 271129 K ∪ sources 271577 K := by
    ext p
    simp only [sources, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hL,hK⟩,hp⟩
      have h3 : ¬ 3 ∣ p := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
        omega
      by_cases h : 3 ∣ 271129+2*p
      · exact Or.inl ⟨⟨hL,hK⟩,hp,h⟩
      · refine Or.inr ⟨⟨hL,hK⟩,hp,?_⟩
        have he : p=3*(p/3)+1 ∨ p=3*(p/3)+2 := by omega
        rcases he with he|he
        · exact False.elim (h ⟨90377+2*(p/3),by omega⟩)
        · exact ⟨90527+2*(p/3),by omega⟩
    · rintro (⟨ha,hp,_⟩|⟨ha,hp,_⟩) <;> exact ⟨ha,hp⟩
  have hd : Disjoint (sources 271129 K) (sources 271577 K) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_filter.mp hp).2.2
    have h2 := (Finset.mem_filter.mp hq).2.2
    omega
  rw [he, Finset.sum_union hd]
  rfl

theorem one_centre :
    ∃ c : ℕ, (c = 271129 ∨ c = 271577) ∧ ∀ T : ℝ, ∃ K : ℕ, T < supply c K := by
  by_cases h : ∀ T : ℝ, ∃ K : ℕ, T < supply 271129 K
  · exact ⟨271129, Or.inl rfl, h⟩
  · push Not at h
    obtain ⟨U,hU⟩ := h
    refine ⟨271577, Or.inr rfl, fun T => ?_⟩
    obtain ⟨K,hK⟩ := PrimeTail.exists_large 271578 (U+T)
    rw [source_split K] at hK
    exact ⟨K, by linarith [hU K]⟩

noncomputable def compositeSet (n B : ℕ) : Finset ℕ := by
  classical
  exact (selected true n).filter fun a =>
    a ≤ B ∧ 3 < a ∧ 3 ∣ a ∧ ¬ a.Prime ∧ Proper n a

noncomputable def compositeMass (n B : ℕ) : ℝ :=
  ∑ a ∈ compositeSet n B, 1/(a:ℝ)

theorem composite_le_total (n B : ℕ) : compositeMass n B ≤ totalSum true n := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ ha => (Finset.mem_filter.mp ha).1
  · intros
    positivity

theorem composite_le_proper (n B : ℕ) : compositeMass n B ≤ properSum true n := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hs,_,_,_,_,hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hs,hp⟩
  · intros
    positivity

theorem supply_le {n c B K : ℕ} (hc : c ≤ 271577)
    (h : Profile c B n) (hb : c + 2*K ≤ B) :
    supply c K / 3 ≤ compositeMass n B := by
  classical
  let f : ℕ → ℕ := fun p => c+2*p
  have hs : (sources c K).image f ⊆ compositeSet n B := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hmem,hprime,h3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmem
    obtain ⟨hsel,hproper⟩ := doubled_prime h hprime (by omega) (by omega)
    have hcomp : ¬ Nat.Prime (c+2*p) := by
      intro ht
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h3
      omega
    exact Finset.mem_filter.mpr ⟨hsel, show c+2*p ≤ B by omega, show 3 < c+2*p by omega,
      h3,hcomp,hproper⟩
  unfold supply
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ p ∈ sources c K, 1/(f p:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpos : 0 < f p := by unfold f; omega
      have hr : (f p:ℝ) ≤ (p:ℝ)*3 := by
        exact_mod_cast (show f p ≤ p*3 by unfold f; omega)
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) hr
    _ = ∑ a ∈ (sources c K).image f, 1/(a:ℝ) := by
      rw [Finset.sum_image]
      intro p _ q _ hpq
      unfold f at hpq
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

end FCReference.Erdos460.OddCentre

namespace FCReference.Erdos460.OddCentre

/-- Uniform over all realizations of a fixed odd centre, including
endpoints with no restriction on prime factors greater than B. -/
theorem fixed_odd_lower (c : ℕ) (T : ℝ) :
    ∃ L : ℕ, ∀ {B n : ℕ}, L ≤ B → Profile c B n →
      T < properSum true n ∧ T < totalSum true n := by
  classical
  obtain ⟨K,hK⟩ := PrimeTail.exists_large (c+1) (3*T)
  refine ⟨c+2*K,fun {B n} hb h => ?_⟩
  let P := (Finset.Icc (c+1) K).filter Nat.Prime
  let f := fun p : ℕ => c+2*p
  have hs : P.image f ⊆ (selected true n).filter (Proper n) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hmem,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmem
    exact Finset.mem_filter.mpr (doubled_prime h hprime (by omega) (by omega))
  have hlow : T < properSum true n := by
    calc
      T < (∑ p ∈ P, 1/(p:ℝ)) / 3 := by
        change 3*T < ∑ p ∈ P, 1/(p:ℝ) at hK
        linarith
      _ ≤ ∑ p ∈ P, 1/(f p:ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro p hp
        have hlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpos : 0 < f p := by unfold f; omega
        have hr : (f p:ℝ) ≤ (p:ℝ)*3 := by
          exact_mod_cast (show f p ≤ p*3 by unfold f; omega)
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) hr
      _ = ∑ a ∈ P.image f, 1/(a:ℝ) := by
        rw [Finset.sum_image]
        intro p _ q _ hpq
        unfold f at hpq
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  refine ⟨hlow,hlow.trans_le ?_⟩
  unfold properSum totalSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)

open Filter

theorem odd_limit {c : ℕ} (f : ℕ → ℕ)
    (h : ∀ B : ℕ, ∀ᶠ j in atTop, Profile c B (f j)) :
    Tendsto (fun j => properSum true (f j)) atTop atTop ∧
      Tendsto (fun j => totalSum true (f j)) atTop atTop := by
  constructor
  · apply tendsto_atTop.2
    intro T
    obtain ⟨L,hL⟩ := fixed_odd_lower c T
    exact (h L).mono (fun _ hprof => (hL le_rfl hprof).1.le)
  · apply tendsto_atTop.2
    intro T
    obtain ⟨L,hL⟩ := fixed_odd_lower c T
    exact (h L).mono (fun _ hprof => (hL le_rfl hprof).2.le)

end FCReference.Erdos460.OddCentre

namespace FCReference.Erdos460.OddCentre

variable {c B n a b : ℕ}

/-- A selected offset cannot share a prime with an earlier prefix entry. -/
theorem earlier_coprime (ha : 1 < a) (hs : a ∈ selected true n)
    (hb : b ∈ greedyPrefix true n (a-1)) : Nat.Coprime (n-a) (n-b) := by
  suffices ∀ t, a ∈ greedyPrefix true n t → Nat.Coprime (n-a) (n-b) from
    this _ (Finset.mem_filter.mp hs).1
  intro t
  induction t with
  | zero => simp [greedyPrefix, show a ≠ 0 by omega]
  | succ t ih =>
    rw [greedyPrefix]
    split
    · rename_i h
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm
      · subst a
        exact (h.resolve_left (by omega)) b hb
      · exact ih hm
    · exact ih

/-- The only selected proper offsets above 3c are c plus twice a prime. -/
theorem selected_proper_iff (h : Profile c B n) (hc : 3*c < a) (ha : a ≤ B) :
    a ∈ selected true n ∧ Proper n a ↔
      ∃ p : ℕ, Nat.Prime p ∧ c < p ∧ a = c + 2*p := by
  have hn := h.lt
  have ho := h.odd
  have hgt := h.gt
  have he := h.even
  constructor
  · rintro ⟨hs,p,hp,hpa,hpd⟩
    have free : ∀ b ∈ greedyPrefix true n (a-1), ¬p ∣ n-b := by
      intro b hb hd
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hd
        (earlier_coprime (by omega) hs hb)
    have co := (anchored n (n-1) (by omega)).2 a (Finset.mem_filter.mp hs).1
    have h2 : ¬ 2 ∣ n-a := fun hd =>
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hd he (co.2 (by omega))
    have hp2 : p ≠ 2 := by rintro rfl; contradiction
    have hdiv := (centre_dvd h hp hp2 (by omega) (by omega) ha).mp hpd
    have heven : 2 ∣ a-c := by omega
    have hgap : 2*p ∣ a-c :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).mul_dvd_of_dvd_of_dvd heven hdiv
    have hdle := Nat.le_of_dvd (by omega : 0 < a-c) hgap
    by_cases heq : a = c+2*p
    · exact ⟨p,hp,by omega,heq⟩
    have hd : p ∣ n-(c+2*p) :=
      (centre_dvd h hp hp2 (by omega) (by omega) (show c+2*p ≤ B by omega)).mpr (by simp)
    exfalso
    refine free (c+2*p) ?_ hd
    refine persist (t := c+2*p) ?_ (by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show c+2*p ≠ 0 by omega)
    rw [hu, greedyPrefix]
    suffices H : ∀ b ∈ greedyPrefix true n u, Nat.Coprime (n-(u+1)) (n-b) by
      rw [ite_eq_left (Or.inr H)]
      exact Finset.mem_insert_self _ _
    intro b hb
    have hbl := ((anchored n u (by omega)).2 b hb).1
    by_contra hbad
    obtain ⟨q,hq,hqd,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hqd' : q ∣ n-(c+2*p) := by rwa [hu]
    have hgd := Nat.dvd_sub hqb hqd'
    rw [show n-b-(n-(c+2*p))=c+2*p-b by omega] at hgd
    have hmax := Nat.le_of_dvd (by omega : 0<c+2*p-b) hgd
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hmul := (centre_dvd h hq hq2 (by omega) (by omega)
      (show c+2*p ≤ B by omega)).mp hqd'
    rw [Nat.add_sub_cancel_left] at hmul
    have eq : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((hq.dvd_mul.mp hmul).resolve_left (fun hq' =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq')))
    subst q
    exact free b (persist hb (by omega)) hqb
  · rintro ⟨p,hp,hcp,rfl⟩
    exact doubled_prime h hp hcp ha

end FCReference.Erdos460.OddCentre

/-!
# A separation in the actual anchored scan for Erdős 460

The bound on the rough weight stops at B. There is no corresponding bound
here for all a < n. The result on the entire total sum concerns a family
of endpoints with specified residues, not all sufficiently large n.
-/

namespace FCReference.Erdos460.OddCentre

theorem separation :
    ∃ c : ℕ, (c = 271129 ∨ c = 271577) ∧
      ∀ T : ℝ, ∃ L : ℕ, ∀ B ≥ L,
        (∀ n : ℕ, Profile c B n →
          roughPrefix n B ≤ startCost c + 1 ∧
          T < compositeMass n B ∧ T < properSum true n ∧ T < totalSum true n) ∧
        ∀ N : ℕ, ∃ n > N, Profile c B n ∧
          ∀ t : ℕ, t.Prime → c < t → t ≤ B → ¬ t ∣ n ∧ 2 * (n-t).minFac < t := by
  obtain ⟨c,hc,hs⟩ := one_centre
  refine ⟨c,hc,fun T => ?_⟩
  obtain ⟨K,hK⟩ := hs (3*T)
  refine ⟨c+2*K,fun B hB => ⟨?_,?_⟩⟩
  · intro n h
    have hl : T < compositeMass n B :=
      lt_of_lt_of_le (by linarith : T < supply c K / 3) (supply_le (by omega) h hB)
    exact ⟨rough_le h,hl,hl.trans_le (composite_le_proper n B),
      hl.trans_le (composite_le_total n B)⟩
  · intro N
    obtain ⟨n,hN,hn,he,hr,hall⟩ := Simultaneous.simultaneous hc B N
    exact ⟨n,hN,⟨by omega,by omega,hn,he,hr⟩,hall⟩

open Filter

/-- A pointwise limit on a family with growing wheel precision. -/
theorem family_limit :
    ∃ c : ℕ, (c = 271129 ∨ c = 271577) ∧
      (∀ B N : ℕ, ∃ n > N, Profile c B n) ∧
      ∀ f : ℕ → ℕ, (∀ B, Profile c B (f B)) →
        Tendsto f atTop atTop ∧
        Tendsto (fun B => totalSum true (f B)) atTop atTop ∧
        Tendsto (fun B => compositeMass (f B) B) atTop atTop ∧
        ∀ B, roughPrefix (f B) B ≤ startCost c + 1 := by
  obtain ⟨c,hc,hs⟩ := separation
  refine ⟨c,hc,?_,fun f hf => ⟨?_,?_,?_,fun B => rough_le (hf B)⟩⟩
  · intro B N
    obtain ⟨n,hN,hn,he,hr⟩ := Simultaneous.realize hc B N
    exact ⟨n,hN,by omega,by omega,hn,he,hr⟩
  · apply tendsto_atTop.2
    intro k
    exact eventually_atTop.2 ⟨k,fun B hB => hB.trans (hf B).lt.le⟩
  · apply tendsto_atTop.2
    intro T
    obtain ⟨L,hL⟩ := hs T
    exact eventually_atTop.2 ⟨L,fun B hB => ((hL B hB).1 _ (hf B)).2.2.2.le⟩
  · apply tendsto_atTop.2
    intro T
    obtain ⟨L,hL⟩ := hs T
    exact eventually_atTop.2 ⟨L,fun B hB => ((hL B hB).1 _ (hf B)).2.1.le⟩

end FCReference.Erdos460.OddCentre

open FCReference.Erdos460
open FCReference.Erdos460.OddCentre
#print axioms Simultaneous.cover
#print axioms Simultaneous.simultaneous
#print axioms doubled_prime
#print axioms rough_iff
#print axioms rough_le
#print axioms selected_proper_iff
#print axioms one_centre
#print axioms supply_le
#print axioms composite_le_total
#print axioms composite_le_proper
#print axioms fixed_odd_lower
#print axioms odd_limit
#print axioms separation
#print axioms family_limit
