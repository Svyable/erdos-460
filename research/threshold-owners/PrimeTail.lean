-- SPDX-License-Identifier: MIT
import Supply
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false
noncomputable section
open Finset
namespace Erdos460.WheelTest

def wt (d : ℕ) : ℚ := (d : ℚ)⁻¹
def total (S : Finset ℕ) : ℚ := ∑ d ∈ S, wt d

theorem nn (d : ℕ) : 0 ≤ wt d := inv_nonneg.mpr (Nat.cast_nonneg _)
theorem mono {S T : Finset ℕ} (h : S ⊆ T) : total S ≤ total T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => nn i

theorem scale (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    total (S.image (p * ·)) = wt p * total S := by
  unfold total
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h), mul_sum]
  simp [wt, mul_comm]

theorem cover {S T U : Finset ℕ} (h : S ⊆ T ∪ U) :
    total S ≤ total T + total U := by
  refine (mono h).trans ?_
  have he : total (T ∪ U) + total (T ∩ U) = total T + total U :=
    sum_union_inter
  have z : 0 ≤ total (T ∩ U) := sum_nonneg fun i _ => nn i
  linarith

theorem union_total (P : Finset ℕ) (f : ℕ → Finset ℕ) :
    total (P.biUnion f) ≤ ∑ p ∈ P, total (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [total]
  | @insert p P hp ih =>
    rw [biUnion_insert, sum_insert hp]
    exact (cover (Subset.refl _)).trans (add_le_add le_rfl ih)

def smooth (k n : ℕ) := (Ioc 0 n).filter fun d => ∀ p ∈ d.primeFactors, p ≤ k

theorem smooth_bound (k n : ℕ) : total (smooth k n) ≤ 2^k := by
  induction k with
  | zero =>
    have h : smooth 0 n ⊆ {1} := by
      intro d hd
      obtain ⟨ha,hb⟩ := mem_filter.mp hd
      by_contra bad
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by simpa using bad)
      exact hp.pos.not_ge (hb p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(mem_Ioc.mp ha).1.ne'⟩))
    exact (mono h).trans (by simp [total,wt])
  | succ k ih =>
    let S := smooth (k+1) n
    have h : S ⊆ smooth k n ∪ S.image ((k+1) * ·) := by
      intro d hd
      obtain ⟨ha,hb⟩ := mem_filter.mp hd
      obtain ⟨pos,le⟩ := mem_Ioc.mp ha
      apply mem_union.mpr
      by_cases dv : k+1 ∣ d
      · right
        obtain ⟨e,rfl⟩ := dv
        have he : 0 < e := Nat.pos_of_mul_pos_left pos
        refine mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_Ioc.mpr ⟨he,
          (Nat.le_mul_of_pos_left e (Nat.succ_pos k)).trans le⟩,?_⟩,rfl⟩
        intro p hp
        obtain ⟨pr,dv',_⟩ := Nat.mem_primeFactors.mp hp
        exact hb p (Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_right dv' _,pos.ne'⟩)
      · left
        refine mem_filter.mpr ⟨ha,fun p hp => ?_⟩
        have := hb p hp
        have ne : p ≠ k+1 := fun e => dv (e ▸ (Nat.mem_primeFactors.mp hp).2.1)
        omega
    have b := cover h
    rw [scale S (Nat.succ_pos _)] at b
    by_cases hk : k = 0
    · subst k
      have sub : S ⊆ smooth 0 n := by
        intro d hd
        obtain ⟨a,b'⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨a,fun p hp => False.elim
          (((Nat.mem_primeFactors.mp hp).1.two_le).not_gt (by have := b' p hp; omega))⟩
      exact (mono sub).trans (ih.trans (by norm_num))
    have half : wt (k+1) ≤ 1/2 := by
      rw [wt, one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ k+1 by omega))
    have zero : 0 ≤ total S := sum_nonneg fun i _ => nn i
    rw [pow_succ]
    change total S ≤ _
    linarith [mul_le_mul_of_nonneg_right half zero]

def primes (k n : ℕ) := (Ioc k n).filter Nat.Prime

theorem harm (k : ℕ) : (k : ℚ) / 2 ≤ total (Ioc 0 (2^k)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_div]
    exact sum_nonneg fun i _ => nn i
  | succ k ih =>
    have hp : 0 < 2^k := Nat.two_pow_pos _
    have ha : 2^k ≤ 2^(k+1) := by rw [pow_succ]; omega
    have hh : (1:ℚ)/2 ≤ total (Ioc (2^k) (2^(k+1))) := by
      calc
        _ = ∑ _i ∈ Ioc (2^k) (2^(k+1)), wt (2^(k+1)) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2^(k+1)-2^k = 2^k by rw [pow_succ];omega]
          simp only [wt, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp
          push_cast
          ring
        _ ≤ _ := sum_le_sum fun d hd => by
          obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
          exact inv_anti₀ (by exact_mod_cast hp.trans lo) (by exact_mod_cast hi)
    unfold total at *
    have dj : Disjoint (Ioc 0 (2^k)) (Ioc (2^k) (2^(k+1)) : Finset ℕ) :=
      disjoint_left.mpr fun i hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2
    rw [show Ioc 0 (2^(k+1)) = Ioc 0 (2^k) ∪ Ioc (2^k) (2^(k+1)) by
      ext i; simp only [mem_union,mem_Ioc]; omega, sum_union dj]
    push_cast
    linarith

private theorem split_sum (k n : ℕ) :
    total (Ioc 0 n) ≤ total (smooth k n) + total (primes k n) * total (Ioc 0 n) := by
  let T := Ioc 0 n
  let P := primes k n
  have h : T ⊆ smooth k n ∪ P.biUnion (fun p => T.image (p * ·)) := by
    intro d hd
    apply mem_union.mpr
    by_cases b : ∀ p ∈ d.primeFactors, p ≤ k
    · exact Or.inl (mem_filter.mpr ⟨hd,b⟩)
    push Not at b
    obtain ⟨p,hp,lt⟩ := b
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨pos,le⟩ := mem_Ioc.mp hd
    right
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,
      (Nat.le_of_dvd pos dv).trans le⟩,pr⟩,?_⟩
    obtain ⟨e,rfl⟩ := dv
    exact mem_image.mpr ⟨e,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left pos,
      (Nat.le_mul_of_pos_left e pr.pos).trans le⟩,rfl⟩
  refine (cover h).trans (add_le_add le_rfl ?_)
  unfold total
  rw [sum_mul]
  apply le_trans (union_total P (fun p => T.image (p * ·)))
  exact sum_le_sum fun p hp => (scale T (mem_filter.mp hp).2.pos).le

theorem block (k : ℕ) : ∃ n ≥ k, (1:ℚ)/2 < total (primes k n) := by
  let j := 4 * 2^k + 1
  let n := 2^j + k
  have lower := (harm j).trans (mono (show Ioc 0 (2^j) ⊆ Ioc 0 n from
    Ioc_subset_Ioc_right (Nat.le_add_right _ _)))
  dsimp [j] at lower
  push_cast at lower
  refine ⟨n,Nat.le_add_left _ _,?_⟩
  by_contra! small
  have h := mul_le_mul_of_nonneg_right small (show 0 ≤ total (Ioc 0 n) from sum_nonneg fun i _ => nn i)
  linarith [smooth_bound k n,split_sum k n]


theorem prime_tail (k b : ℕ) : ∃ n ≥ k, (b : ℚ) ≤ total (primes k n) := by
  suffices aux : ∀ j : ℕ, ∃ n ≥ k, (j : ℚ)/2 ≤ total (primes k n) by
    obtain ⟨n,h,g⟩ := aux (2*b)
    exact ⟨n,h,by push_cast at g; linarith⟩
  intro j
  induction j with
  | zero => exact ⟨k,le_rfl,by simp [total,primes]⟩
  | succ j ih =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn,g⟩ := block m
    refine ⟨n,hm.trans hn,?_⟩
    have dj : Disjoint (primes k m) (primes m n) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (mem_Ioc.mp (mem_filter.mp hj).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hi).1).2
    have sub : primes k m ∪ primes m n ⊆ primes k n := by
      intro i hi
      rcases mem_union.mp hi with a|a <;> simp only [primes,mem_filter,mem_Ioc] at * <;> grind
    have hh := mono sub
    unfold total at *
    rw [sum_union dj] at hh
    push_cast
    linarith

end Erdos460.WheelTest
