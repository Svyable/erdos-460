/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Classical
noncomputable section
namespace Erdos460.CoverBias

def band (k : ℕ) := Ico (2^k) (2^(k+1) : ℕ)

/-- The exact 9/20 power cutoff, without rounding. -/
def smallFree (n k a : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ p^20 ≤ 2^(9*k) ∧ p ∣ n-a

def hit (n k a : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2^(9*k) < p^20 ∧ p ≤ a ∧ p ∣ n-a

def survivors (n k : ℕ) := (band k).filter (smallFree n k)
def cover (n k : ℕ) := (band k).filter (hit n k)

def bias (n k : ℕ) : ℝ :=
  ((survivors n k ∩ cover n k).card : ℝ) / (survivors n k).card -
    (cover n k).card / (2:ℝ)^k

/-- Definitionally the bandWeight of RoughLevBridge. -/
def weight (n k : ℕ) : ℝ :=
  ∑ a ∈ (band k).filter (fun a => a < n ∧
    ¬ ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a), (1:ℝ) / a

theorem uncovered {n k : ℕ} (hn : 2^(k+1) ≤ n) :
    survivors n k \ cover n k =
      (band k).filter (fun a => a < n ∧
        ¬ ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a) := by
  ext a
  simp only [survivors, cover, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨⟨ha, hs⟩, hb⟩
    refine ⟨ha, (mem_Ico.mp ha).2.trans_le hn, ?_⟩
    rintro ⟨p, hp, hpa, hd⟩
    rcases le_or_gt (p^20) (2^(9*k)) with h|h
    · exact hs ⟨p,hp,h,hd⟩
    · exact hb ⟨ha,p,hp,h,hpa,hd⟩
  · rintro ⟨ha, _, hr⟩
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · rintro ⟨p,hp,h,hd⟩
      apply hr
      refine ⟨p,hp,?_,hd⟩
      by_contra! hlt
      have hpow : (2:ℕ)^(9*k) ≤ (2^k)^20 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_lt_of_ge (h.trans hpow))
        (Nat.pow_lt_pow_left ((mem_Ico.mp ha).1.trans_lt hlt) (by decide))
    · rintro ⟨_,p,hp,_,hpa,hd⟩
      exact hr ⟨p,hp,hpa,hd⟩

theorem cost {n k : ℕ} (hn : 2^(k+1) ≤ n) :
    ((survivors n k \ cover n k).card : ℝ) ≤ 2 * (2:ℝ)^k * weight n k := by
  rw [uncovered hn]
  unfold weight
  rw [Finset.mul_sum]
  let U := (band k).filter (fun a => a < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a)
  have e : (U.card : ℝ) = ∑ _a ∈ U, (1:ℝ) := by simp
  refine e.le.trans ?_
  apply sum_le_sum
  intro a ha
  have h := mem_Ico.mp (mem_filter.mp ha).1
  have hpos : (0:ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by positivity) h.1)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hpos, one_mul, mul_comm, ← pow_succ]
  exact_mod_cast h.2.le

/-- No analytic inputs. The missing fraction pays its exact price. -/
theorem bias_lower {n k : ℕ} (hn : 2^(k+1) ≤ n)
    (hs : 0 < (survivors n k).card) :
    1 - (cover n k).card / (2:ℝ)^k -
      2 * (2:ℝ)^k * weight n k / (survivors n k).card ≤ bias n k := by
  have hp : (0:ℝ) < (survivors n k).card := by exact_mod_cast hs
  have he : ((survivors n k \ cover n k).card : ℝ) +
      (survivors n k ∩ cover n k).card = (survivors n k).card := by
    exact_mod_cast card_sdiff_add_card_inter (survivors n k) (cover n k)
  unfold bias
  have h : 1 ≤ ((survivors n k ∩ cover n k).card : ℝ) / (survivors n k).card +
      2 * (2:ℝ)^k * weight n k / (survivors n k).card := by
    rw [← add_div, le_div_iff₀ hp, one_mul]
    linarith [cost hn]
  linarith

theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k :=
  sum_nonneg fun _ _ => by positivity

/-- Numerical specialization with both sieve inputs explicit. -/
theorem numerical {n k : ℕ} (hn : 2^(k+1) ≤ n)
    (hs : 2 * (2:ℝ)^k ≤ 3.455 * k * (survivors n k).card)
    (hb : (cover n k).card / (2:ℝ)^k ≤ 0.79851) :
    0.20149 - 3.455 * k * weight n k ≤ bias n k := by
  have hp : 0 < (survivors n k).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hs
    exact (not_lt_of_ge hs) (by positivity)
  have hd : 2 * (2:ℝ)^k * weight n k / (survivors n k).card ≤
      3.455 * k * weight n k := by
    apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < (survivors n k).card)).2
    rw [mul_right_comm (3.455 * (k:ℝ))]
    exact mul_le_mul_of_nonneg_right hs (weight_nonneg n k)
  linarith [bias_lower hn hp]

/-- Scales K through floor(21K/20). -/
def block (K : ℕ) := Icc K (21*K/20)

/-- All possible large prime witnesses across this block. -/
def pool (K p : ℕ) : Prop :=
  p.Prime ∧ 2^(9*K) < p^20 ∧ p < 2^(21*K/20+1)

theorem hit_pool {K k n a : ℕ} (hk : k ∈ block K) (ha : a ∈ cover n k) :
    ∃ p, pool K p ∧ p ≤ a ∧ p ∣ n-a := by
  obtain ⟨ha',p,hp,hcut,hpa,hd⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  refine ⟨p,⟨hp,?_,?_⟩,hpa,hd⟩
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hcut
  · exact lt_of_lt_of_le (hpa.trans_lt (mem_Ico.mp ha').2)
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem pools_disjoint {K L p : ℕ} (hK : 4 ≤ K) (hL : 3*K ≤ L)
    (hp : pool K p) (hq : pool L p) : False := by
  have h : p^20 ≤ (2^(21*K/20+1))^20 := Nat.pow_le_pow_left hp.2.2.le _
  rw [← pow_mul] at h
  exact (not_lt_of_ge (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hq.2.1

/-- Usable even without any sieve inputs. -/
theorem harmonic_budget {n : ℕ} {T : Finset ℕ} {ε : ℝ}
    (h : ∀ k ∈ T, ε ≤ (k:ℝ) * weight n k) :
    ε * (∑ k ∈ T, (1:ℝ)/k) ≤ ∑ k ∈ T, weight n k := by
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [← mul_div_assoc, mul_one]
  by_cases he : k = 0
  · subst k
    simpa using weight_nonneg n 0
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < k), mul_comm]
    exact h k hk

/-- At one endpoint, find an entire dilated pattern of dry bands.
No distribution estimates are used. D can be the first r powers of three. -/
theorem simultaneous {n : ℕ} {T D U : Finset ℕ} {ε : ℝ}
    (hd : ∀ d ∈ D, 0 < d)
    (hu : ∀ d ∈ D, ∀ k ∈ T, d*k ∈ U)
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ U, weight n j) <
      ε * ∑ k ∈ T, (1:ℝ)/k) :
    ∃ k ∈ T, ∀ d ∈ D, ((d*k:ℕ):ℝ) * weight n (d*k) < ε := by
  by_contra! bad
  apply (not_le_of_gt hbudget)
  calc
    _ ≤ ∑ k ∈ T, ∑ d ∈ D, (d:ℝ) * weight n (d*k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      obtain ⟨d,hD,h⟩ := bad k hk
      refine le_trans ?_ (single_le_sum
        (f := fun i : ℕ => (i:ℝ) * weight n (i*k))
        (fun i _ => mul_nonneg (Nat.cast_nonneg i) (weight_nonneg n _)) hD)
      by_cases hzero : k = 0
      · rw [hzero, Nat.cast_zero, div_zero, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg n _)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0:ℝ) < k)]
      rw [Nat.cast_mul] at h
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro d hD
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      have hi : Set.InjOn (fun k : ℕ => d*k) ↑T := by
        intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left (hd d hD) hab
      have hsub : T.image (fun k => d*k) ⊆ U := by
        intro x hx
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
        exact hu d hD k hk
      have he := sum_le_sum_of_subset_of_nonneg (f := weight n) hsub
        (fun i _ _ => weight_nonneg n i)
      rw [sum_image hi] at he
      exact he

/-- Conditional bias consequence on the same pattern, with all sieve inputs
separate from the unconditional simultaneous-drought theorem. -/
theorem simultaneous_bias {n : ℕ} {T D U : Finset ℕ} {ε : ℝ}
    (hd : ∀ d ∈ D, 0 < d)
    (hu : ∀ d ∈ D, ∀ k ∈ T, d*k ∈ U)
    (hn : ∀ j ∈ U, 2^(j+1) ≤ n)
    (hs : ∀ j ∈ U, 2 * (2:ℝ)^j ≤ 3.455 * j * (survivors n j).card)
    (hb : ∀ j ∈ U, (cover n j).card / (2:ℝ)^j ≤ 0.79851)
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ U, weight n j) <
      ε * ∑ k ∈ T, (1:ℝ)/k) :
    ∃ k ∈ T, ∀ d ∈ D, 0.20149 - 3.455 * ε < bias n (d*k) := by
  obtain ⟨k,hk,h⟩ := simultaneous hd hu hbudget
  refine ⟨k,hk,fun d hD => ?_⟩
  have hj := hu d hD k hk
  have hl := numerical (hn _ hj) (hs _ hj) (hb _ hj)
  linarith only [hl, h d hD]

#print axioms simultaneous
#print axioms simultaneous_bias

/-- The geometric pattern has pairwise incompatible prime witnesses. -/
theorem chain_separation {k i j p : ℕ} (hk : 4 ≤ k) (hij : i < j)
    (hi : pool (3^i*k) p) (hj : pool (3^j*k) p) : False := by
  apply pools_disjoint _ _ hi hj
  · exact hk.trans (Nat.le_mul_of_pos_left k (by positivity))
  · rw [← mul_assoc, mul_comm 3 (3^i), ← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)

#print axioms chain_separation

#print axioms uncovered
#print axioms bias_lower
#print axioms numerical
#print axioms hit_pool
#print axioms pools_disjoint
#print axioms harmonic_budget

end Erdos460.CoverBias
