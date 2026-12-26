/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Factorization.Basic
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

/-- Standalone version of the bandWeight of RoughLevBridge. -/
def weight (n k : ℕ) : ℝ :=
  ∑ a ∈ (band k).filter (fun a => a < n ∧
    ¬ ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a), (1:ℝ) / a


/-- Transport to the exact filter used in RoughLevBridge, independently of
which decision procedure elaboration chose. Instantiate R with Rough n. -/
theorem weight_eq_filter (n k : ℕ) (R : ℕ → Prop)
    (hR : ∀ a, R a ↔ ¬ ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n-a)
    [DecidablePred fun a => a < n ∧ R a] :
    weight n k =
      ∑ a ∈ (Ico (2^k) (2^(k+1))).filter (fun a => a < n ∧ R a), (1:ℝ)/a := by
  unfold weight
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter, band, hR]

#print axioms weight_eq_filter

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

-- From tail/RoughLevBridge.lean, kept local to avoid analytic dependencies.
private theorem harmonic_block (a M : ℕ) (ha : 1 ≤ a) :
    (M : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hB : 1 ≤ 2 ^ M * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : (∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k) +
        (∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k) =
        ∑ k ∈ Finset.Ico a (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      apply Finset.sum_Ico_consecutive
      · exact Nat.le_mul_of_pos_left a (pow_pos (by norm_num) M)
      · apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
    have hblock : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      have hcard : (Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a)).card = 2 ^ M * a := by
        rw [Nat.card_Ico]
        have : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
        omega
      have hterm : ∀ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a),
          (1 : ℝ) / (2 * (2 ^ M * a)) ≤ 1 / k := by
        intro k hk
        rw [mem_Ico] at hk
        apply one_div_le_one_div_of_le (by exact_mod_cast (hB.trans hk.1))
        have h : k ≤ 2 * (2 ^ M * a) := by
          have heq : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
          omega
        exact_mod_cast h
      calc (1 : ℝ) / 2 = (2 ^ M * a : ℕ) • ((1 : ℝ) / (2 * (2 ^ M * a))) := by
            rw [nsmul_eq_mul]
            have hpos : ((2 ^ M * a : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show 2 ^ M * a ≠ 0 by omega)
            field_simp
            push_cast
            ring
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
            nth_rewrite 1 [← hcard]
            exact Finset.card_nsmul_le_sum _ _ _ hterm
    have hcast : ((M + 1 : ℕ) : ℝ) / 2 = (M : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    rw [hcast, ← hsplit]
    linarith


/-- A bounded budget forces the entire pattern at polynomial scales.
Take L = floor(log₂(n)/4). Then Ico 1 L is the complete low-band range.
F = b * 2^m, b bounds every multiplier. Thus n^(1/(8F)) < 2^k. -/
theorem polynomial_window {n L b m : ℕ} {D : Finset ℕ} {ε : ℝ}
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ b) (hb : 0 < b) (he : 0 < ε)
    (hl : b * 2^m ≤ L) (hn : n < 2^(4*(L+1)))
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ Ico 1 L, weight n j) <
      ε * ((m:ℝ)/2)) :
    ∃ k : ℕ, n < (2^k)^(8*(b*2^m)) ∧ ∀ d ∈ D,
      d*k ∈ Ico 1 L ∧ ((d*k:ℕ):ℝ) * weight n (d*k) < ε := by
  let F := b * 2^m
  let a := L / F
  have hf : 0 < F := by unfold F; positivity
  have ha : 1 ≤ a := Nat.div_pos hl hf
  have hu : ∀ d ∈ D, ∀ k ∈ Ico a (2^m*a), d*k ∈ Ico 1 L := by
    intro d hD k hk
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    obtain ⟨hd1,hd2⟩ := hd d hD
    refine mem_Ico.mpr ⟨Nat.mul_pos hd1 (ha.trans hk1), ?_⟩
    calc
      d*k ≤ b*k := Nat.mul_le_mul_right k hd2
      _ < b*(2^m*a) := Nat.mul_lt_mul_of_pos_left hk2 hb
      _ = a*F := by unfold F; ring
      _ ≤ L := Nat.div_mul_le_self L F
  obtain ⟨k,hk,hw⟩ := simultaneous (fun d h => (hd d h).1) hu
    (hbudget.trans_le (mul_le_mul_of_nonneg_left (harmonic_block a m ha) he.le))
  refine ⟨k,hn.trans_le ?_,fun d hD => ⟨hu d hD k hk,hw d hD⟩⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hk1 := (mem_Ico.mp hk).1
  have hr : L < (a+1)*F := (Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self a)
  calc
    4*(L+1) ≤ 4*((a+1)*F) := Nat.mul_le_mul_left 4 hr
    _ ≤ 4*((2*k)*F) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right F (by omega))
    _ = k*(8*(b*2^m)) := by unfold F; ring

#print axioms polynomial_window

#print axioms uncovered
#print axioms bias_lower
#print axioms numerical
#print axioms hit_pool
#print axioms pools_disjoint
#print axioms harmonic_budget

/-! ## The cost of reusing factors of translates at one endpoint -/

/-- Power of two immediately below or equal to the cutoff. -/
def width (j : ℕ) : ℕ := 2^(9*j/20)
def cells (j : ℕ) : ℕ := 2^(j-9*j/20)

theorem cells_width (j : ℕ) : cells j * width j = 2^j := by
  unfold cells width
  rw [← pow_add, Nat.sub_add_cancel (by omega)]

def strikes (n j p : ℕ) := (band j).filter fun a => p ≤ a ∧ p ∣ n-a

/-- A prime can hit at most one offset per cell, including the last cell. -/
theorem strike_cap {n j p : ℕ} (hn : 2^(j+1) ≤ n) (hp : 2^(9*j) < p^20) :
    (strikes n j p).card ≤ cells j := by
  have hw : 0 < width j := by unfold width; positivity
  have hwp : width j < p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp
    unfold width
    rw [← pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp
  let f := fun a : ℕ => (a-2^j) / width j
  have same : ∀ a ∈ strikes n j p, ∀ b ∈ strikes n j p,
      f a = f b → a ≤ b := by
    intro a ha b hb he
    obtain ⟨ha',_,hda⟩ := mem_filter.mp ha
    obtain ⟨hb',_,hdb⟩ := mem_filter.mp hb
    obtain ⟨al,au⟩ := mem_Ico.mp ha'
    obtain ⟨bl,bu⟩ := mem_Ico.mp hb'
    by_contra! h
    have hd : p ∣ a-b := by
      rw [show a-b = (n-b)-(n-a) by omega]
      exact Nat.dvd_sub hdb hda
    have hle := Nat.le_of_dvd (by omega : 0 < a-b) hd
    have hx := Nat.div_add_mod (a-2^j) (width j)
    have hy := Nat.div_add_mod (b-2^j) (width j)
    unfold f at he
    rw [he] at hx
    have hm := Nat.mod_lt (a-2^j) hw
    omega
  rw [← card_range (cells j)]
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨al,au⟩ := mem_Ico.mp (mem_filter.mp ha).1
    rw [pow_succ] at au
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [cells_width]
    omega
  · intro a ha b hb he
    exact le_antisymm (same a ha b hb he) (same b hb a ha he.symm)

/-- A palette need only supply one witness per covered survivor. -/
def supplies (n j : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ 2^(9*j) < p^20 ∧ p < 2^(j+1)) ∧
  survivors n j ∩ cover n j ⊆ P.biUnion (strikes n j)

theorem supply_cap {n j : ℕ} {P : Finset ℕ} (hn : 2^(j+1) ≤ n)
    (hP : supplies n j P) :
    (survivors n j ∩ cover n j).card ≤ P.card * cells j := by
  refine (card_le_card hP.2).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _p ∈ P, cells j :=
      sum_le_sum fun p hp => strike_cap hn (hP.1 p hp).2.1
    _ = _ := by simp

/-- Supply is always possible. The bounds apply to every subcover. -/
theorem supply_exists (n j : ℕ) : ∃ P, supplies n j P := by
  refine ⟨(range (2^(j+1))).filter (fun p => p.Prime ∧ 2^(9*j) < p^20), ?_, ?_⟩
  · intro p hp
    obtain ⟨hr,hp',hc⟩ := mem_filter.mp hp
    exact ⟨hp',hc,mem_range.mp hr⟩
  · intro a ha
    obtain ⟨ha',p,hp,hc,hpa,hd⟩ := mem_filter.mp (mem_inter.mp ha).2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨mem_range.mpr (hpa.trans_lt (mem_Ico.mp ha').2),hp,hc⟩,
      mem_filter.mpr ⟨ha',hpa,hd⟩⟩

/-- One common integer M can fund arbitrary separated prime sets. Each
distinct prime is charged at its own scale. -/
theorem factor_budget {D : Finset ℕ} {P : ℕ → Finset ℕ} {k M B : ℕ}
    (hdis : (↑D : Set ℕ).PairwiseDisjoint P)
    (hp : ∀ d ∈ D, ∀ p ∈ P d, p.Prime ∧ 2^(9*(d*k)) < p^20 ∧ p ∣ M)
    (hm : 0 < M) (hB : M ≤ 2^B) :
    ∑ d ∈ D, 9*(d*k)*(P d).card ≤ 20*B := by
  have hsub : D.biUnion P ⊆ M.primeFactors := by
    intro p h
    obtain ⟨d,hd,hpd⟩ := mem_biUnion.mp h
    obtain ⟨hpr,_,hdv⟩ := hp d hd p hpd
    exact Nat.mem_primeFactors.mpr ⟨hpr,hdv,hm.ne'⟩
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
    (Nat.prod_primeFactors_dvd M)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ d ∈ D, ∏ _p ∈ P d, (2:ℕ)^(9*(d*k)) := by
      rw [← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro d _
      rw [prod_const, pow_mul]
    _ ≤ ∏ d ∈ D, ∏ p ∈ P d, p^20 := by
      apply prod_le_prod
      intro d hd
      exact prod_le_prod fun p hpd => (hp d hd p hpd).2.1.le
    _ = (∏ p ∈ D.biUnion P, p)^20 := by rw [← prod_biUnion hdis, prod_pow]
    _ ≤ (2^B)^20 := Nat.pow_le_pow_left ((Nat.le_of_dvd hm hdiv).trans hB) _
    _ = _ := by rw [← pow_mul, mul_comm B]

/-- The cost of a short list of translated integers. Zero is excluded. -/
theorem translate_budget {D H : Finset ℕ} {P : ℕ → Finset ℕ} {n k B : ℕ}
    (hdis : (↑D : Set ℕ).PairwiseDisjoint P)
    (hp : ∀ d ∈ D, ∀ p ∈ P d, p.Prime ∧ 2^(9*(d*k)) < p^20 ∧
      ∃ h ∈ H, p ∣ n-h)
    (hh : ∀ h ∈ H, h < n) (hn : n ≤ 2^B) :
    ∑ d ∈ D, 9*(d*k)*(P d).card ≤ 20*(B*H.card) := by
  apply factor_budget (M := ∏ h ∈ H, (n-h)) hdis
  · intro d hd p hpd
    obtain ⟨hpr,hcut,h,hh',hdiv⟩ := hp d hd p hpd
    exact ⟨hpr,hcut,hdiv.trans (dvd_prod_of_mem (fun h => n-h) hh')⟩
  · have hpos : (∏ _h ∈ H, (1:ℕ)) ≤ ∏ h ∈ H, (n-h) :=
      prod_le_prod fun h hH => Nat.sub_pos_of_lt (hh h hH)
    simp only [prod_const_one] at hpos
    exact hpos
  · rw [pow_mul, ← prod_const]
    exact prod_le_prod fun h _ => (Nat.sub_le n h).trans hn

/-- The same prime cannot participate at two scales separated by a factor
of three, including arbitrary nonconsecutive subpatterns. -/
theorem supply_disjoint {k : ℕ} {D : Finset ℕ} {P : ℕ → Finset ℕ}
    (hk : 4 ≤ k) (hd : ∀ d ∈ D, 0 < d)
    (hsep : ∀ d ∈ D, ∀ e ∈ D, d < e → 3*d ≤ e)
    (hs : ∀ d ∈ D, ∀ p ∈ P d, p.Prime ∧ 2^(9*(d*k)) < p^20 ∧ p < 2^(d*k+1)) :
    (↑D : Set ℕ).PairwiseDisjoint P := by
  have mem : ∀ d ∈ D, ∀ p ∈ P d, pool (d*k) p := by
    intro d hd' p hpd
    obtain ⟨hpr,hc,hu⟩ := hs d hd' p hpd
    exact ⟨hpr,hc,hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have aux : ∀ d ∈ D, ∀ e ∈ D, d < e → Disjoint (P d) (P e) := by
    intro d hd' e he h
    apply disjoint_left.mpr
    intro p hpd hpe
    exact pools_disjoint (hk.trans (Nat.le_mul_of_pos_left k (hd d hd')))
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right k (hsep d hd' e he h))
      (mem d hd' p hpd) (mem e he p hpe)
  intro d hd' e he hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux d hd' e he h
  · exact (aux e he d hd' h).symm

/-- All eligible primes available from H, even if H was chosen after n. -/
def available (n j : ℕ) (H : Finset ℕ) :=
  (range (2^(j+1))).filter fun p => p.Prime ∧ 2^(9*j) < p^20 ∧ ∃ h ∈ H, p ∣ n-h

/-- Covered survivors with no possible covering witness supplied by H. -/
def outside (n j : ℕ) (H : Finset ℕ) :=
  (survivors n j ∩ cover n j) \ (available n j H).biUnion (strikes n j)

theorem outside_witness {n j a : ℕ} {H : Finset ℕ} (ha : a ∈ outside n j H) :
    a ∈ survivors n j ∧ hit n j a ∧
    ∀ p : ℕ, p.Prime → 2^(9*j) < p^20 → p ≤ a → p ∣ n-a → ∀ h ∈ H, ¬ p ∣ n-h := by
  obtain ⟨hac,hout⟩ := mem_sdiff.mp ha
  obtain ⟨has,hac'⟩ := mem_inter.mp hac
  obtain ⟨hab,hh⟩ := mem_filter.mp hac'
  refine ⟨has,hh,?_⟩
  intro p hp hc hpa hd h hh' hdiv
  exact hout (mem_biUnion.mpr ⟨p,mem_filter.mpr
    ⟨mem_range.mpr (hpa.trans_lt (mem_Ico.mp hab).2),hp,hc,h,hh',hdiv⟩,
    mem_filter.mpr ⟨hab,hpa,hd⟩⟩)

/-- One dry band needs many covered survivors if its small sieve is healthy.
The survivor bound is the only analytic input. -/
theorem dry_count {n j : ℕ} (hn : 2^(j+1) ≤ n)
    (hs : 2^j ≤ 2*j*(survivors n j).card)
    (hw : (j:ℝ)*weight n j < 1/20) :
    2*2^j < 5*j*(survivors n j ∩ cover n j).card := by
  have he := card_sdiff_add_card_inter (survivors n j) (cover n j)
  rw [← he] at hs
  have hr : 10*j*(survivors n j \ cover n j).card < 2^j := by
    have hl := mul_le_mul_of_nonneg_left (cost hn) (Nat.cast_nonneg j (α := ℝ))
    have hu := mul_lt_mul_of_pos_left hw (by positivity : (0:ℝ) < 2^j)
    have h : 10*(j:ℝ)*(survivors n j \ cover n j).card < (2:ℝ)^j := by
      linarith only [hl,hu]
    exact_mod_cast h
  linarith only [hs,hr]

theorem dry_prime_spread {n j : ℕ} {P : Finset ℕ} (hn : 2^(j+1) ≤ n)
    (hs : 2^j ≤ 2*j*(survivors n j).card)
    (hw : (j:ℝ)*weight n j < 1/20) (hp : supplies n j P) :
    2 * width j < 5*j*P.card := by
  have h := (dry_count hn hs hw).trans_le (Nat.mul_le_mul_left _ (supply_cap hn hp))
  rw [← cells_width, mul_comm (cells j), ← mul_assoc, ← mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- If few covered survivors escape H, many primes of H are needed. -/
theorem available_lower {n j : ℕ} {H : Finset ℕ} (hn : 2^(j+1) ≤ n)
    (hs : 2^j ≤ 2*j*(survivors n j).card)
    (hw : (j:ℝ)*weight n j < 1/20) (ho : 5*j*(outside n j H).card ≤ 2^j) :
    width j < 5*j*(available n j H).card := by
  let T := survivors n j ∩ cover n j
  let U := (available n j H).biUnion (strikes n j)
  have hc : (T ∩ U).card ≤ (available n j H).card * cells j := by
    refine (card_le_card inter_subset_right).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _p ∈ available n j H, cells j :=
        sum_le_sum fun p hp => strike_cap hn (mem_filter.mp hp).2.2.1
      _ = _ := by simp
  have he : (outside n j H).card + (T ∩ U).card = T.card :=
    card_sdiff_add_card_inter T U
  have ht : 2*2^j < 5*j*T.card := dry_count hn hs hw
  rw [← he,mul_add] at ht
  have hx : 2^j < 5*j*(T ∩ U).card := by omega
  have h := hx.trans_le (Nat.mul_le_mul_left _ hc)
  rw [← cells_width, mul_comm (cells j), ← mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

/-- Simultaneous obstruction. If H leaves at most one fifth of X/j
covered survivors unexplained at each scale, its total size must pay
for the sum of the widths, with no multiplicity discount. -/
theorem joint_spread {D H : Finset ℕ} {k n B : ℕ}
    (hk : 4 ≤ k) (hd : ∀ d ∈ D, 0 < d)
    (hsep : ∀ d ∈ D, ∀ e ∈ D, d < e → 3*d ≤ e)
    (hh : ∀ h ∈ H, h < n) (hn : n ≤ 2^B)
    (hband : ∀ d ∈ D, 2^(d*k+1) ≤ n)
    (hs : ∀ d ∈ D, 2^(d*k) ≤ 2*(d*k)*(survivors n (d*k)).card)
    (hw : ∀ d ∈ D, ((d*k:ℕ):ℝ)*weight n (d*k) < 1/20)
    (ho : ∀ d ∈ D, 5*(d*k)*(outside n (d*k) H).card ≤ 2^(d*k)) :
    9 * (∑ d ∈ D, width (d*k)) ≤ 100*(B*H.card) := by
  let P := fun d => available n (d*k) H
  have hdis : (↑D : Set ℕ).PairwiseDisjoint P := by
    apply supply_disjoint hk hd hsep
    intro d _ p hpd
    obtain ⟨hr,hpr,hc,_⟩ := mem_filter.mp hpd
    exact ⟨hpr,hc,mem_range.mp hr⟩
  have hcost := translate_budget (k := k) hdis
    (fun _ _ _ hp => (mem_filter.mp hp).2) hh hn
  calc
    _ ≤ 5 * ∑ d ∈ D, 9*(d*k)*(P d).card := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro d hD
      have h : width (d*k) < 5*(d*k)*(P d).card :=
        available_lower (hband d hD) (hs d hD) (hw d hD) (ho d hD)
      linarith only [h]
    _ ≤ _ := by linarith only [hcost]

/-- Same-endpoint polynomial droughts persist after excluding any short
list of translated factors. The order of quantifiers is k, then H, then d.
No upper estimate for the ambient covering set is needed. -/
theorem polynomial_escape {n L b m : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ b) (hb : 0 < b)
    (hsep : ∀ d ∈ D, ∀ e ∈ D, d < e → 3*d ≤ e)
    (hl : 8*(b * 2^m) ≤ L) (hlo : 2^(4*L) ≤ n) (hn : n < 2^(4*(L+1)))
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ Ico 1 L, weight n j) <
      1/20 * ((m:ℝ)/2)) :
    ∃ k : ℕ, 4 ≤ k ∧ n < (2^k)^(8*(b*2^m)) ∧
      (∀ d ∈ D, d*k ∈ Ico 1 L ∧ ((d*k:ℕ):ℝ)*weight n (d*k) < 1/20) ∧
      ∀ H : Finset ℕ, (∀ h ∈ H, h < n) →
        100*(k*(8*(b*2^m))*H.card) < 9 * (∑ d ∈ D, width (d*k)) →
        ∃ d ∈ D, 2*(d*k)*(survivors n (d*k)).card < 2^(d*k) ∨
          2^(d*k) < 5*(d*k)*(outside n (d*k) H).card := by
  obtain ⟨k,hpow,hw⟩ := polynomial_window hd hb (by norm_num : (0:ℝ) < 1/20)
    (by omega) hn hbudget
  have hn' := hpow
  rw [← pow_mul] at hn'
  have hk : 4 ≤ k := by
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hlo.trans_lt hn')
    by_contra! hsmall
    exact h.not_ge ((Nat.mul_le_mul_right _ hsmall.le).trans (Nat.mul_le_mul_left 4 hl))
  refine ⟨k,hk,hpow,hw,?_⟩
  intro H hh hsize
  by_contra! hfail
  apply hsize.not_ge
  apply joint_spread hk (fun d h => (hd d h).1) hsep hh hn'.le
  · intro d hD
    have h := (mem_Ico.mp (hw d hD).1).2
    exact (Nat.pow_le_pow_right (by decide) (by omega : d*k+1 ≤ 4*L)).trans hlo
  · exact fun d hD => (hfail d hD).1
  · exact fun d hD => (hw d hD).2
  · exact fun d hD => (hfail d hD).2

#print axioms strike_cap
#print axioms supply_cap
#print axioms supply_exists
#print axioms factor_budget
#print axioms translate_budget
#print axioms supply_disjoint
#print axioms outside_witness
#print axioms dry_count
#print axioms dry_prime_spread
#print axioms available_lower
#print axioms joint_spread
#print axioms polynomial_escape

/-- A scan on any candidate set, with a designated earlier or equal
noncoprime representative for each candidate. The equal case only needs
the translated value to exceed one. -/
theorem scan_packing (n : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Nat.Coprime (n-a) (n-b)) ∧
      ∀ a ∈ S, a ∈ T ∨ ∃ h ∈ T, h < a ∧ ¬ Nat.Coprime (n-a) (n-h) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | insert a S hmax ih =>
    obtain ⟨T,hsub,ht,hrep⟩ := ih
    by_cases h : ∀ b ∈ T, Nat.Coprime (n-a) (n-b)
    · refine ⟨insert a T,insert_subset_insert a hsub,?_,?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl|hxT <;> rcases mem_insert.mp hy with rfl|hy
        · exact (hxy rfl).elim
        · exact h _ hy
        · exact (h _ hxT).symm
        · exact ht x hxT y hy hxy
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact Or.inl (mem_insert_self _ _)
        rcases hrep x hx with hxt|⟨b,hb,hlt,hc⟩
        · exact Or.inl (mem_insert_of_mem hxt)
        · exact Or.inr ⟨b,mem_insert_of_mem hb,hlt,hc⟩
    · push Not at h
      obtain ⟨b,hb,hc⟩ := h
      refine ⟨T,hsub.trans (subset_insert _ _),ht,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact Or.inr ⟨b,hb,hmax _ (hsub hb),hc⟩
      · exact hrep x hx

/-- Any scan covering the candidates, including a full greedy scan with
additional earlier offsets, must explain every covered survivor. -/
theorem scan_outside_empty {n j : ℕ} {T : Finset ℕ} (hn : 2^(j+1) ≤ n)
    (hrep : ∀ a ∈ survivors n j ∩ cover n j,
      a ∈ T ∨ ∃ h ∈ T, h < a ∧ ¬ Nat.Coprime (n-a) (n-h)) :
    outside n j (T.filter (· < 2^(j+1))) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hs,⟨p,hp,hc,hpa,hdiv⟩,havoid⟩ := outside_witness ha
  obtain ⟨hab,hs'⟩ := mem_filter.mp hs
  have hu := (mem_Ico.mp hab).2
  rcases hrep a (mem_sdiff.mp ha).1 with ht|⟨h,hT,hlt,hbad⟩
  · exact havoid p hp hc hpa hdiv a (mem_filter.mpr ⟨ht,hu⟩) hdiv
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hbad
  have hqa := hd.trans (Nat.gcd_dvd_left _ _)
  have hqh := hd.trans (Nat.gcd_dvd_right _ _)
  have hdiff : q ∣ a-h := by
    rw [show a-h = (n-h)-(n-a) by omega]
    exact Nat.dvd_sub hqh hqa
  have hcut : 2^(9*j) < q^20 := lt_of_not_ge fun he => hs' ⟨q,hq,he,hqa⟩
  have hle := (Nat.le_of_dvd (by omega : 0 < a-h) hdiff).trans (Nat.sub_le a h)
  exact havoid q hq hcut hle hqa h (mem_filter.mpr ⟨hT,hlt.trans hu⟩) hqh

/-- A lower bound on every scan prefix, paid only by offsets below
the band endpoint. The candidates may be a small part of the scan. -/
theorem scan_prefix {n j B : ℕ} {T : Finset ℕ} (hn : 2^(j+1) ≤ n) (hb : n ≤ 2^B)
    (hs : 2^j ≤ 2*j*(survivors n j).card) (hw : (j:ℝ)*weight n j < 1/20)
    (hrep : ∀ a ∈ survivors n j ∩ cover n j,
      a ∈ T ∨ ∃ h ∈ T, h < a ∧ ¬ Nat.Coprime (n-a) (n-h)) :
    18 * width j < 100 * (B * (T.filter (· < 2^(j+1))).card) := by
  let H := T.filter (· < 2^(j+1))
  have he : outside n j H = ∅ := scan_outside_empty hn hrep
  have hp : supplies n j (available n j H) := by
    constructor
    · intro p h
      obtain ⟨hr,hpr,hc,_⟩ := mem_filter.mp h
      exact ⟨hpr,hc,mem_range.mp hr⟩
    · exact sdiff_eq_empty_iff_subset.mp he
  have hh : ∀ h ∈ H, h < n := fun _ h => (mem_filter.mp h).2.trans_le hn
  have hcost := translate_budget (k := j) (D := {1}) (P := fun _ => available n j H)
    (by intro d hd e hE hne; simp only [mem_coe, mem_singleton] at hd hE; omega)
    (by
      intro d hd p hpd
      rw [mem_singleton] at hd
      rw [hd,one_mul]
      exact (mem_filter.mp hpd).2) hh hb
  simp only [sum_singleton,one_mul] at hcost
  change 18 * width j < 100 * (B * H.card)
  linarith only [dry_prime_spread hn hs hw hp,hcost]

/-- One mutually coprime family at the same endpoint, with simultaneous
prefix bounds. Its members are all covered survivors, so none is rough.
No separation hypothesis on D is needed for this conclusion. -/
theorem polynomial_packing {n L b m : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ b) (hb : 0 < b)
    (hl : b * 2^m ≤ L) (hlo : 2^(4*L) ≤ n) (hn : n < 2^(4*(L+1)))
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ Ico 1 L, weight n j) <
      1/20 * ((m:ℝ)/2)) :
    ∃ k : ℕ, n < (2^k)^(8*(b*2^m)) ∧
      ∃ T ⊆ D.biUnion (fun d => survivors n (d*k) ∩ cover n (d*k)),
      (∀ a ∈ T, ∀ c ∈ T, a ≠ c → Nat.Coprime (n-a) (n-c)) ∧
      ∀ d ∈ D, d*k ∈ Ico 1 L ∧ ((d*k:ℕ):ℝ)*weight n (d*k) < 1/20 ∧
        (2^(d*k) ≤ 2*(d*k)*(survivors n (d*k)).card →
          18 * width (d*k) < 100 * (4*(L+1) * (T.filter (· < 2^(d*k+1))).card)) := by
  obtain ⟨k,hpow,hw⟩ := polynomial_window hd hb (by norm_num : (0:ℝ) < 1/20) hl hn hbudget
  obtain ⟨T,hsub,hcop,hrep⟩ :=
    scan_packing n (D.biUnion (fun d => survivors n (d*k) ∩ cover n (d*k)))
  refine ⟨k,hpow,T,hsub,hcop,?_⟩
  intro d hD
  obtain ⟨hj,hwt⟩ := hw d hD
  refine ⟨hj,hwt,?_⟩
  intro hs
  have h := (mem_Ico.mp hj).2
  have hu : 2^(d*k+1) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : d*k+1 ≤ 4*L)).trans hlo
  exact scan_prefix hu hn.le hs hwt (fun a ha => hrep a (mem_biUnion.mpr ⟨d,hD,ha⟩))

#print axioms scan_packing
#print axioms scan_outside_empty
#print axioms scan_prefix
#print axioms polynomial_packing

/-- At separated scales, earlier bands can contribute at most 2^(j/3+1)
offsets to the prefix at j. -/
theorem earlier_cap {n k d : ℕ} {D T : Finset ℕ} (hd : d ∈ D)
    (hsep : ∀ i ∈ D, ∀ e ∈ D, i < e → 3*i ≤ e)
    (hsub : T ⊆ D.biUnion (fun i => survivors n (i*k) ∩ cover n (i*k))) :
    (T.filter (· < 2^(d*k+1))).card ≤ (T ∩ band (d*k)).card + 2^(d*k/3+1) := by
  have h : T.filter (· < 2^(d*k+1)) ⊆ (T ∩ band (d*k)) ∪ range (2^(d*k/3+1)) := by
    intro a ha
    obtain ⟨hat,hu⟩ := mem_filter.mp ha
    by_cases hl : 2^(d*k) ≤ a
    · exact mem_union_left _ (mem_inter.mpr ⟨hat,mem_Ico.mpr ⟨hl,hu⟩⟩)
    obtain ⟨i,hi,hmem⟩ := mem_biUnion.mp (hsub hat)
    obtain ⟨hal,hau⟩ := mem_Ico.mp (mem_filter.mp (mem_inter.mp hmem).1).1
    have hid : i < d := by
      by_contra! he
      exact hl ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k he)).trans hal)
    have hle := Nat.mul_le_mul_right k (hsep i hi d hd hid)
    rw [mul_assoc] at hle
    exact mem_union_right _ (mem_range.mpr
      (hau.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  exact (card_le_card h).trans ((card_union_le _ _).trans (by rw [card_range]))

/-- The same pairwise coprime family meets every separated dry band with
enough small-sieve survivors, once the main term exceeds the earlier cap. -/
theorem polynomial_band_packing {n L b m : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ b) (hb : 0 < b)
    (hsep : ∀ i ∈ D, ∀ e ∈ D, i < e → 3*i ≤ e)
    (hl : b * 2^m ≤ L) (hlo : 2^(4*L) ≤ n) (hn : n < 2^(4*(L+1)))
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ Ico 1 L, weight n j) <
      1/20 * ((m:ℝ)/2)) :
    ∃ k : ℕ, n < (2^k)^(8*(b*2^m)) ∧
      ∃ T ⊆ D.biUnion (fun d => survivors n (d*k) ∩ cover n (d*k)),
      (∀ a ∈ T, ∀ c ∈ T, a ≠ c → Nat.Coprime (n-a) (n-c)) ∧
      ∀ d ∈ D, d*k ∈ Ico 1 L ∧ ((d*k:ℕ):ℝ)*weight n (d*k) < 1/20 ∧
        (2^(d*k) ≤ 2*(d*k)*(survivors n (d*k)).card →
          18 * width (d*k) <
            100 * (4*(L+1) * ((T ∩ band (d*k)).card + 2^(d*k/3+1)))) := by
  obtain ⟨k,hpow,T,hsub,hcop,hpat⟩ := polynomial_packing hd hb hl hlo hn hbudget
  refine ⟨k,hpow,T,hsub,hcop,?_⟩
  intro d hD
  obtain ⟨hj,hw,hp⟩ := hpat d hD
  exact ⟨hj,hw,fun hs => (hp hs).trans_le (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (earlier_cap hD hsep hsub)))⟩

#print axioms earlier_cap
#print axioms polynomial_band_packing

/-! ## Anchored greedy scan and earlier blockers -/

/-- The invariants needed below. G includes the anchor. -/
structure Anchored (n : ℕ) (G : Finset ℕ) : Prop where
  zero : 0 ∈ G
  bound : ∀ a ∈ G, a < n
  pair : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Nat.Coprime (n-a) (n-b)
  reject : ∀ a < n, a ∉ G → ∃ b ∈ G, b < a ∧ ¬ Nat.Coprime (n-a) (n-b)

/-- Instantiated by FCReference.Erdos460.greedyPrefix true n, including
its special case for offset one. -/
theorem anchored_of_scan {n : ℕ} (hn : 0 < n) (g : ℕ → Finset ℕ)
    (hz : g 0 = {0})
    (hstep : ∀ t, g (t+1) =
      if t+1 = 1 ∨ ∀ b ∈ g t, Nat.Coprime (n-(t+1)) (n-b)
      then insert (t+1) (g t) else g t) :
    Anchored n (g (n-1)) := by
  have aux : ∀ t < n, 0 ∈ g t ∧ (∀ a ∈ g t, a ≤ t) ∧
      (∀ a ∈ g t, ∀ b ∈ g t, a ≠ b → Nat.Coprime (n-a) (n-b)) ∧
      ∀ a ≤ t, a ∉ g t → ∃ b ∈ g t, b < a ∧ ¬ Nat.Coprime (n-a) (n-b) := by
    intro t
    induction t with
    | zero => simp [hz]
    | succ t ih =>
      intro ht
      obtain ⟨h0,hle,hpair,hr⟩ := ih (by omega)
      rw [hstep]
      split
      · rename_i h
        have hnew : ∀ b ∈ g t, Nat.Coprime (n-(t+1)) (n-b) := by
          rcases h with he|hc
          · intro b hb
            have := hle b hb
            rw [he,show b = 0 by omega,Nat.sub_zero]
            have hn1 : n-1+1 = n := by omega
            exact hn1 ▸ (show Nat.Coprime (n-1) (n-1+1) by simp)
          · exact hc
        refine ⟨mem_insert_of_mem h0,?_,?_,?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl|ha'
          · exact le_rfl
          · exact (hle a ha').trans (by omega)
        · intro a ha b hb hab
          rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
          · exact (hab rfl).elim
          · exact hnew _ hb'
          · exact (hnew _ ha').symm
          · exact hpair _ ha' _ hb' hab
        · intro a ha hna
          rw [mem_insert,not_or] at hna
          obtain ⟨b,hb,hab,hc⟩ := hr a (by omega) hna.2
          exact ⟨b,mem_insert_of_mem hb,hab,hc⟩
      · rename_i h
        refine ⟨h0,fun a ha => (hle a ha).trans (by omega),hpair,?_⟩
        intro a ha hn'
        by_cases he : a = t+1
        · subst a
          push Not at h
          obtain ⟨_,b,hb,hc⟩ := h
          exact ⟨b,hb,Nat.lt_succ_of_le (hle b hb),hc⟩
        exact hr a (by omega) hn'
  obtain ⟨h0,hle,hpair,hr⟩ := aux (n-1) (by omega)
  exact ⟨h0,fun a ha => (hle a ha).trans_lt (by omega),hpair,
    fun a ha => hr a (by omega)⟩

/-- Small-sieve survivors that share a factor with the anchor. -/
def anchoredHits (n j : ℕ) :=
  (survivors n j).filter fun a => ¬ Nat.Coprime (n-a) n

theorem anchor_cost {n j B : ℕ} (hn : 2^(j+1) ≤ n) (hb : n ≤ 2^B) :
    9*j*(anchoredHits n j).card ≤ 20*B*cells j := by
  let P := available n j {0}
  have hsub : anchoredHits n j ⊆ P.biUnion (strikes n j) := by
    intro a ha
    obtain ⟨hs,hbad⟩ := mem_filter.mp ha
    obtain ⟨hab,hfree⟩ := mem_filter.mp hs
    have hu := (mem_Ico.mp hab).2
    have hl := (mem_Ico.mp hab).1
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hbad
    have hpa := hdiv.trans (Nat.gcd_dvd_left _ _)
    have hpn := hdiv.trans (Nat.gcd_dvd_right _ _)
    have hd : p ∣ a := by
      rw [show a = n-(n-a) by omega]
      exact Nat.dvd_sub hpn hpa
    have hle := Nat.le_of_dvd (lt_of_lt_of_le (by positivity) hl) hd
    have hc : 2^(9*j) < p^20 := lt_of_not_ge fun h => hfree ⟨p,hp,h,hpa⟩
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hu),
      hp,hc,0,mem_singleton_self _,by simpa using hpn⟩,mem_filter.mpr ⟨hab,hle,hpa⟩⟩
  have hc : (anchoredHits n j).card ≤ P.card * cells j := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _p ∈ P, cells j :=
        sum_le_sum fun p hp => strike_cap hn (mem_filter.mp hp).2.2.1
      _ = _ := by simp
  have hcost := factor_budget (D := {1}) (k := j) (P := fun _ => P)
    (by simp [Set.PairwiseDisjoint, Set.Pairwise])
    (by
      intro d hd p hp
      obtain ⟨_,hpr,hcut,h,hh,hdiv⟩ := mem_filter.mp hp
      simp only [mem_singleton] at hd hh
      subst h
      exact ⟨hpr,by simpa [hd] using hcut,by simpa using hdiv⟩)
    (lt_of_lt_of_le (by positivity) hn) hb
  simp only [sum_singleton,one_mul] at hcost
  exact (Nat.mul_le_mul_left _ hc).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hcost)

theorem width_quadratic {j : ℕ} (hj : 100 ≤ j) : j*j ≤ 9*width j := by
  have hsq : ∀ x : ℕ, 4 ≤ x → x*x ≤ 2^x := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      rw [pow_succ]
      nlinarith
  have hle : j ≤ 3*(9*j/20) := by omega
  have h := hsq (9*j/20) (by omega)
  unfold width
  nlinarith [Nat.mul_le_mul hle hle]

/-- Quantitative elimination of concentrated anchor hits. At a polynomial
scale the fraction of the X/j benchmark is at most 20*C/j. -/
theorem polynomial_anchor {n j C : ℕ} (hj : 100 ≤ j) (hn : 2^(j+1) ≤ n)
    (hC : n ≤ 2^(j*C)) :
    j*j*(anchoredHits n j).card ≤ 20*C*2^j := by
  have h := anchor_cost hn hC
  have hu : 9*(anchoredHits n j).card ≤ 20*C*cells j := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < j)
    linarith only [h]
  calc
    _ ≤ 9 * width j * (anchoredHits n j).card :=
      Nat.mul_le_mul_right _ (width_quadratic hj)
    _ = 9 * (anchoredHits n j).card * width j := by ring
    _ ≤ 20*C*cells j*width j := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [mul_assoc, cells_width]

/-- Actual positive selected offsets responsible for rejected covered
survivors. The anchor and directly selected candidates are excluded as
witnesses for their own rejection. -/
def blockers (n j : ℕ) (G : Finset ℕ) :=
  G.filter fun b => 0 < b ∧ ∃ a ∈ survivors n j ∩ cover n j,
    a ∉ G ∧ b < a ∧ ¬ Nat.Coprime (n-a) (n-b)

def direct (n j : ℕ) (G : Finset ℕ) := (survivors n j ∩ cover n j) ∩ G

theorem blockers_lt {n j b : ℕ} {G : Finset ℕ} (hb : b ∈ blockers n j G) :
    b < 2^(j+1) := by
  obtain ⟨_,_,a,ha,_,hlt,_⟩ := mem_filter.mp hb
  exact hlt.trans (mem_Ico.mp (mem_filter.mp (mem_inter.mp ha).1).1).2

theorem outside_direct {n j : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hn : 2^(j+1) ≤ n) :
    outside n j (insert 0 (blockers n j G)) ⊆ direct n j G := by
  intro a ha
  have hac := (mem_sdiff.mp ha).1
  refine mem_inter.mpr ⟨hac,?_⟩
  by_contra hna
  obtain ⟨hs,_,havoid⟩ := outside_witness ha
  obtain ⟨hab,hfree⟩ := mem_filter.mp hs
  have han := (mem_Ico.mp hab).2.trans_le hn
  obtain ⟨b,hb,hlt,hbad⟩ := hg.reject a han hna
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hbad
  have hpa := hd.trans (Nat.gcd_dvd_left _ _)
  have hpb := hd.trans (Nat.gcd_dvd_right _ _)
  have hdiff : p ∣ a-b := by
    rw [show a-b = (n-b)-(n-a) by omega]
    exact Nat.dvd_sub hpb hpa
  have hcut : 2^(9*j) < p^20 := lt_of_not_ge fun he => hfree ⟨p,hp,he,hpa⟩
  have hle := (Nat.le_of_dvd (by omega : 0 < a-b) hdiff).trans (Nat.sub_le a b)
  apply havoid p hp hcut hle hpa b _ hpb
  rcases Nat.eq_zero_or_pos b with he|hpos
  · exact mem_insert.mpr (Or.inl he)
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hb,hpos,a,hac,hna,hlt,hbad⟩)

/-- A band pays directly or through distinct positive earlier blockers.
The additive one is the full cost allowance for the anchor. -/
theorem blocker_cost {n j B : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hj : 4 ≤ j) (hn : 2^(j+1) ≤ n) (hb : n ≤ 2^B)
    (hs : 2^j ≤ 2*j*(survivors n j).card) (hw : (j:ℝ)*weight n j < 1/20)
    (hd : 5*j*(direct n j G).card ≤ 2^j) :
    9 * width j ≤ 100 * (B*((blockers n j G).card+1)) := by
  let H := insert 0 (blockers n j G)
  have hh : ∀ h ∈ H, h < n := by
    intro h hH
    rcases mem_insert.mp hH with rfl|hmem
    · exact hg.bound _ hg.zero
    · exact (blockers_lt hmem).trans_le hn
  have ho : 5*j*(outside n j H).card ≤ 2^j :=
    (Nat.mul_le_mul_left _ (card_le_card (outside_direct hg hn))).trans hd
  have h := joint_spread (D := {1}) hj (by simp) (by simp) hh hb
    (by simpa using hn) (by simpa using hs) (by simpa using hw) (by simpa using ho)
  have he : H.card = (blockers n j G).card+1 := by
    apply card_insert_of_notMem
    simp [blockers]
  simpa [he] using h

/-- First occurrence of the least prime of the translated integer. -/
def least (n b : ℕ) := (n-b).minFac
def first (n b : ℕ) := b % least n b
def properAt (n b : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ p ∣ n-b

theorem least_spec {n b : ℕ} (hp : properAt n b) :
    (least n b).Prime ∧ least n b ≤ b ∧ least n b ∣ n-b := by
  obtain ⟨p,hp,hb,hd⟩ := hp
  have hne : n-b ≠ 1 := by
    intro he
    rw [he] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
  exact ⟨Nat.minFac_prime hne,(Nat.minFac_le_of_dvd hp.two_le hd).trans hb,
    Nat.minFac_dvd _⟩

theorem first_spec {n b : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hb : b ∈ G) (hp : properAt n b) :
    first n b < least n b ∧ first n b + least n b ≤ b ∧
    least n b ∣ n-first n b ∧ first n b ∉ G := by
  obtain ⟨hpr,hle,hd⟩ := least_spec hp
  have hlt : first n b < least n b := Nat.mod_lt _ hpr.pos
  have hgap : first n b + least n b ≤ b := by
    have h := Nat.mul_le_mul_left (least n b) ((Nat.one_le_div_iff hpr.pos).mpr hle)
    rw [mul_one] at h
    exact (Nat.add_le_add_left h _).trans_eq (Nat.mod_add_div b (least n b))
  have hd' : least n b ∣ n-first n b := by
    have := hg.bound b hb
    rw [show n-first n b = (n-b)+(b-first n b) by omega]
    exact dvd_add hd (Nat.dvd_sub_mod b)
  refine ⟨hlt,hgap,hd',?_⟩
  intro hf
  have h := Nat.dvd_gcd hd hd'
  rw [(hg.pair b hb _ hf (by omega)).gcd_eq_one] at h
  exact hpr.one_lt.ne' (Nat.dvd_one.mp h)

/-- A recursive step pays for a second, strictly smaller prime at the
rejected offset. Both the selected offset and its least prime decrease. -/
theorem earlier_step {n b : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hb : b ∈ G) (hp : properAt n b) :
    ∃ c ∈ G, c < first n b ∧ 2*(c+1) < b ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ n-c ∧ q ∣ n-first n b ∧
        q+c ≤ first n b ∧ least n c ≤ q ∧ q < least n b := by
  obtain ⟨hlt,hgap,_,hf⟩ := first_spec hg hb hp
  have hbn := hg.bound b hb
  obtain ⟨c,hc,hl,hbad⟩ := hg.reject (first n b) (by omega) hf
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hbad
  have hqf := hd.trans (Nat.gcd_dvd_left _ _)
  have hqc := hd.trans (Nat.gcd_dvd_right _ _)
  have hdif : q ∣ first n b-c := by
    rw [show first n b-c = (n-c)-(n-first n b) by omega]
    exact Nat.dvd_sub hqc hqf
  have hle := Nat.le_of_dvd (by omega : 0 < first n b-c) hdif
  have := hq.two_le
  exact ⟨c,hc,hl,by omega,q,hq,hqc,hqf,by omega,
    Nat.minFac_le_of_dvd hq.two_le hqc,by omega⟩

/-- A path follows genuine conflicts from first occurrences. -/
inductive Descent (n : ℕ) (G : Finset ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop {a} : a ∈ G → ¬ properAt n a → Descent n G a a 0
  | step {b c a l} : b ∈ G → properAt n b → c < first n b →
      (∃ q : ℕ, q.Prime ∧ q ∣ n-c ∧ q ∣ n-first n b) →
      Descent n G c a l → Descent n G b a (l+1)

/-- Terminal offsets are rough or zero. Each step more than halves the
shifted offset and the least prime drops by at least one. -/
theorem descent_cost {n : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (b : ℕ) (hb : b ∈ G) :
    ∃ a ∈ G, ¬ properAt n a ∧ ∃ l, Descent n G b a l ∧
      2^l*(a+1) ≤ b+1 ∧ least n a + l ≤ least n b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hp : properAt n b
    · obtain ⟨c,hc,hl,hhalf,q,hq,hd,hf,_,hmin,hlt⟩ := earlier_step hg hb hp
      obtain ⟨a,ha,hr,l,ht,hg',hm⟩ := ih c (by omega) hc
      refine ⟨a,ha,hr,l+1,.step hb hp hl ⟨q,hq,hd,hf⟩ ht,?_,by omega⟩
      rw [pow_succ,mul_comm (2^l),mul_assoc]
      omega
    · exact ⟨b,hb,hp,0,.stop hb hp,by simp,by simp⟩

/-- In a common first-rejection fiber the children use distinct primes
larger than r. The earlier blocker consumes a separate prime of n-r. -/
theorem least_injective {n : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b) : Set.InjOn (least n) ↑U := by
  intro b hb c hc he
  obtain ⟨hbg,hbp⟩ := hu b hb
  obtain ⟨hcg,hcp⟩ := hu c hc
  by_contra hne
  obtain ⟨hp,_,hd⟩ := least_spec hbp
  have hd' := (least_spec hcp).2.2
  rw [← he] at hd'
  have h := Nat.dvd_gcd hd hd'
  rw [(hg.pair b hbg c hcg hne).gcd_eq_one] at h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h)

theorem fiber_cost {n : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b) {r : ℕ} (hr : r ∈ U.image (first n)) :
    2 * (∏ b ∈ U.filter (fun b => first n b = r), least n b) ≤ n-r := by
  let F := U.filter (fun b => first n b = r)
  obtain ⟨x,hx,hxr⟩ := mem_image.mp hr
  obtain ⟨hxg,hxp⟩ := hu x hx
  obtain ⟨c,_,_,_,q,hq,_,hd,hqr,_,_⟩ := earlier_step hg hxg hxp
  rw [hxr] at hd hqr
  have hrn : r < n := by
    have h := first_spec hg hxg hxp
    have := hg.bound x hxg
    omega
  have hqout : q ∉ F.image (least n) := by
    intro h
    obtain ⟨b,hb,he⟩ := mem_image.mp h
    obtain ⟨hbu,hbr⟩ := mem_filter.mp hb
    have h := (first_spec hg (hu b hbu).1 (hu b hbu).2).1
    omega
  have sub : insert q (F.image (least n)) ⊆ (n-r).primeFactors := by
    intro p hp
    apply Nat.mem_primeFactors.mpr
    rcases mem_insert.mp hp with rfl|hmem
    · exact ⟨hq,hd,by omega⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hmem
    obtain ⟨hbu,hbr⟩ := mem_filter.mp hb
    obtain ⟨hbg,hbp⟩ := hu b hbu
    exact ⟨(least_spec hbp).1,hbr ▸ (first_spec hg hbg hbp).2.2.1,by omega⟩
  have hprod := Nat.le_of_dvd (by omega : 0 < n-r)
    ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _))
  have hi : Set.InjOn (least n) ↑F :=
    least_injective hg (U := F) (fun b hb => hu b (mem_filter.mp hb).1)
  rw [prod_insert hqout,prod_image hi] at hprod
  exact (Nat.mul_le_mul_right _ hq.two_le).trans hprod

/-- A multiplicative cost at one endpoint. Each r is charged only once,
regardless of how many selected offsets first appeared there. -/
theorem recursive_product {n : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b) :
    2^(U.image (first n)).card * (∏ b ∈ U, least n b) ≤
      ∏ r ∈ U.image (first n), (n-r) := by
  have h := prod_le_prod (fun r hr => fiber_cost hg hu (r := r) hr)
  rw [prod_mul_distrib,prod_const,prod_fiberwise_of_maps_to
    (fun b hb => mem_image_of_mem (first n) (show b ∈ U from hb))] at h
  exact h


private theorem distinct_product (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) :
    (S.card+1).factorial ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (mem_insert_self _ _)
    have hsub : S ⊆ Ico 2 a := by
      intro p hp
      exact mem_Ico.mpr ⟨hs p (mem_insert_of_mem hp), hmax p hp⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hn : a ∉ S := fun h => (hmax a h).false
    rw [card_insert_of_notMem hn,prod_insert hn,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (fun p hp => hs p (mem_insert_of_mem hp)))

/-- Fan-in obstruction for any generation of proper selected offsets. -/
theorem recursive_factorial {n : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b) :
    2^(U.image (first n)).card * (U.card+1).factorial ≤ n^(U.image (first n)).card := by
  have hi := least_injective hg hu
  have hl : ∀ p ∈ U.image (least n), 2 ≤ p := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact (least_spec (hu b hb).2).1.two_le
  have h := distinct_product _ hl
  rw [card_image_iff.mpr hi,prod_image hi] at h
  refine (Nat.mul_le_mul_left _ h).trans ((recursive_product hg hu).trans ?_)
  rw [← prod_const]
  exact prod_le_prod fun r _ => Nat.sub_le n r

/-- The first rejection of a proper owner is itself a smaller blocked
candidate. This next generation may include the anchor or a rough root. -/
def parents (n : ℕ) (G U : Finset ℕ) :=
  G.filter fun c => ∃ b ∈ U, c < first n b ∧ ¬ Nat.Coprime (n-first n b) (n-c)

theorem parent_generation {n X : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b) (hx : ∀ b ∈ U, b < X) :
    (∀ r ∈ U.image (first n), r ∉ G ∧ 2*r < X ∧
      ∃ c ∈ parents n G U, c < r ∧ ¬ Nat.Coprime (n-r) (n-c)) ∧
    (∀ c ∈ parents n G U, c ∈ G ∧ 2*(c+1) < X) := by
  constructor
  · intro r hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    obtain ⟨hbg,hbp⟩ := hu b hb
    obtain ⟨hlt,hgap,_,hf⟩ := first_spec hg hbg hbp
    have := hx b hb
    have hbn := hg.bound b hbg
    obtain ⟨c,hc,hl,hbad⟩ := hg.reject (first n b) (by omega) hf
    exact ⟨hf,by omega,c,mem_filter.mpr ⟨hc,b,hb,hl,hbad⟩,hl,hbad⟩
  · intro c hc
    obtain ⟨hcg,b,hb,hl,_⟩ := mem_filter.mp hc
    obtain ⟨hlt,hgap,_,_⟩ := first_spec hg (hu b hb).1 (hu b hb).2
    have := hx b hb
    exact ⟨hcg,by omega⟩

/-- At every scale the same scan either selects substantial direct mass
or uses many distinct positive earlier blockers. For the proper part of
that set the factorial bound forces a second generation of rejections. -/
def bill (n j C : ℕ) (G : Finset ℕ) : Prop :=
  j*j*(anchoredHits n j).card ≤ 20*C*2^j ∧
  (2^j ≤ 2*j*(survivors n j).card →
    2^j < 5*j*(direct n j G).card ∨
    9 * width j ≤ 200 * (j*C*(blockers n j G).card)) ∧
  (let U := (blockers n j G).filter (properAt n)
   let R := U.image (first n)
   2^R.card * (U.card+1).factorial ≤ n^R.card ∧
   (∀ r ∈ R, r ∉ G ∧ r < 2^j ∧ ∃ c ∈ parents n G U,
     c < r ∧ ¬ Nat.Coprime (n-r) (n-c)) ∧
   ∀ c ∈ parents n G U, c ∈ G ∧ c+1 < 2^j)

theorem bill_of_dry {n j C : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hc : 0 < C) (hj : 200*C ≤ j) (hn : 2^(j+1) ≤ n)
    (hC : n ≤ 2^(j*C)) (hw : (j:ℝ)*weight n j < 1/20) : bill n j C G := by
  refine ⟨polynomial_anchor (by omega) hn hC,?_,?_⟩
  · intro hs
    rcases lt_or_ge (2^j) (5*j*(direct n j G).card) with h|h
    · exact Or.inl h
    right
    have hl := blocker_cost hg (by omega) hn hC hs hw h
    have ht := width_quadratic (by omega : 100 ≤ j)
    have he := Nat.mul_le_mul_left j hj
    linarith only [hl,ht,he]
  · let U := (blockers n j G).filter (properAt n)
    have hu : ∀ b ∈ U, b ∈ G ∧ properAt n b := by
      intro b hb
      obtain ⟨hbl,hp⟩ := mem_filter.mp hb
      exact ⟨(mem_filter.mp hbl).1,hp⟩
    obtain ⟨hr,ht⟩ := parent_generation (X := 2^(j+1)) hg hu
      (fun _ h => blockers_lt (mem_filter.mp h).1)
    refine ⟨recursive_factorial hg hu,?_,?_⟩
    · intro r h
      obtain ⟨hf,hl,he⟩ := hr r h
      rw [pow_succ] at hl
      exact ⟨hf,by omega,he⟩
    · intro c h
      obtain ⟨hg',hl⟩ := ht c h
      rw [pow_succ] at hl
      exact ⟨hg',by omega⟩

/-- The same polynomial window works for every multiplier in D with the
same endpoint, greedy set, and polynomial exponent. No survivor lower
bound is needed for the anchor estimate or the recursive product. -/
theorem simultaneous_blocker_cost {n L b m : ℕ} {D G : Finset ℕ}
    (hg : Anchored n G) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ b) (hb : 0 < b)
    (hl : b*2^m ≤ L) (hlarge : 200*(8*(b*2^m))*(8*(b*2^m)) ≤ 4*L)
    (hlo : 2^(4*L) ≤ n) (hn : n < 2^(4*(L+1)))
    (hbudget : (∑ d ∈ D, (d:ℝ)) * (∑ j ∈ Ico 1 L, weight n j) <
      1/20 * ((m:ℝ)/2)) :
    ∃ k : ℕ, 200*(8*(b*2^m)) ≤ k ∧ n < (2^k)^(8*(b*2^m)) ∧
      ∀ d ∈ D, d*k ∈ Ico 1 L ∧ ((d*k:ℕ):ℝ)*weight n (d*k) < 1/20 ∧
        bill n (d*k) (8*(b*2^m)) G := by
  obtain ⟨k,hpow,hw⟩ := polynomial_window hd hb (by norm_num : (0:ℝ) < 1/20) hl hn hbudget
  let C := 8*(b*2^m)
  have hC : n < 2^(k*C) := by rw [pow_mul]; exact hpow
  have hk : 200*C ≤ k := by
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hlo.trans_lt hC)
    exact (Nat.lt_of_mul_lt_mul_right (hlarge.trans_lt h)).le
  refine ⟨k,hk,hpow,?_⟩
  intro d hD
  obtain ⟨hj,ht⟩ := hw d hD
  have hu := (mem_Ico.mp hj).2
  have hd' := Nat.le_mul_of_pos_left k (hd d hD).1
  exact ⟨hj,ht,bill_of_dry hg (by positivity) (hk.trans hd')
    ((Nat.pow_le_pow_right (by decide) (by omega : d*k+1 ≤ 4*L)).trans hlo)
    (hC.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right C hd'))) ht⟩

#print axioms anchored_of_scan
#print axioms anchor_cost
#print axioms width_quadratic
#print axioms polynomial_anchor
#print axioms outside_direct
#print axioms blocker_cost
#print axioms first_spec
#print axioms earlier_step
#print axioms descent_cost
#print axioms fiber_cost
#print axioms recursive_product
#print axioms recursive_factorial
#print axioms parent_generation
#print axioms bill_of_dry
#print axioms simultaneous_blocker_cost

/-- Exponential form of the anchor bound, keeping the full cell width. -/
theorem anchor_width {n j C : ℕ} (hj : 0 < j) (hn : 2^(j+1) ≤ n)
    (hC : n ≤ 2^(j*C)) :
    9*width j*(anchoredHits n j).card ≤ 20*C*2^j := by
  have h := anchor_cost hn hC
  have hu : 9*(anchoredHits n j).card ≤ 20*C*cells j := by
    apply Nat.le_of_mul_le_mul_left _ hj
    linarith only [h]
  rw [mul_right_comm 9,← cells_width,← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

/-- These ranges are disjoint for scales differing by a factor of three. -/
def fresh (n j : ℕ) (G : Finset ℕ) :=
  (blockers n j G).filter (fun b => 2^(j/3+1) ≤ b)

theorem fresh_disjoint {n i j : ℕ} {G : Finset ℕ} (h : 3*i ≤ j) :
    Disjoint (fresh n i G) (fresh n j G) := by
  apply disjoint_left.mpr
  intro b hi hj
  have hu := blockers_lt (mem_filter.mp hi).1
  have hl := (mem_filter.mp hj).2
  exact hu.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : i+1 ≤ j/3+1)).trans hl)

theorem fresh_cost {n j C : ℕ} {G : Finset ℕ} (h : bill n j C G)
    (hs : 2^j ≤ 2*j*(survivors n j).card) (hd : 5*j*(direct n j G).card ≤ 2^j) :
    9*width j ≤ 200 * (j*C*((fresh n j G).card + 2^(j/3+1))) := by
  have hsub : blockers n j G ⊆ fresh n j G ∪ range (2^(j/3+1)) := by
    intro b hb
    rcases le_or_gt (2^(j/3+1)) b with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hl⟩)
    · exact mem_union_right _ (mem_range.mpr hl)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hc
  exact ((h.2.1 hs).resolve_left hd.not_gt).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))

/-- One reciprocal budget pays for all the separated groups, counting
each actual selected offset at most once. -/
theorem fresh_mass {n k : ℕ} {D G : Finset ℕ}
    (hsep : ∀ d ∈ D, ∀ e ∈ D, d < e → 3*d ≤ e) :
    (∑ d ∈ D, ((fresh n (d*k) G).card : ℝ) / (2:ℝ)^(d*k+1)) ≤
      ∑ b ∈ G, (1:ℝ)/b := by
  have hp : (↑D : Set ℕ).PairwiseDisjoint (fun d => fresh n (d*k) G) := by
    intro d hd e he hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact fresh_disjoint (by rw [← mul_assoc]; exact Nat.mul_le_mul_right k (hsep d hd e he hl))
    · exact (fresh_disjoint (by rw [← mul_assoc]; exact Nat.mul_le_mul_right k (hsep e he d hd hl))).symm
  have hsub : D.biUnion (fun d => fresh n (d*k) G) ⊆ G := by
    intro b hb
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp (mem_filter.mp h).1).1
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun b : ℕ => (1:ℝ)/b) hsub
    (fun _ _ _ => by positivity)
  rw [sum_biUnion hp] at hu
  refine le_trans ?_ hu
  apply sum_le_sum
  intro d _
  calc
    _ = ∑ _b ∈ fresh n (d*k) G, (1:ℝ)/2^(d*k+1) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      have h := (mem_filter.mp hb).1
      have hpos := (mem_filter.mp h).2.1
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos)
        (by exact_mod_cast (blockers_lt h).le)

#print axioms anchor_width
#print axioms fresh_disjoint
#print axioms fresh_cost
#print axioms fresh_mass
/-! ## Prescribed first-rejection trees in the anchored scan -/

private def smallPrimes (M : ℕ) := (range (M+1)).filter Nat.Prime

private theorem primeCRT (S : Finset ℕ) (hs : ∀ t ∈ S, Nat.Prime t) (f : ℕ → ℕ) :
    ∃ x < ∏ t ∈ S, t, ∀ t ∈ S, x ≡ f t [MOD t] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a S ha ih =>
    have hp := hs a (mem_insert_self _ _)
    have ht : ∀ t ∈ S, Nat.Prime t := fun t h => hs t (mem_insert_of_mem h)
    obtain ⟨x,hx,hres⟩ := ih ht
    have co : Nat.Coprime a (∏ t ∈ S, t) := by
      apply Nat.Coprime.prod_right
      intro t h
      exact (Nat.coprime_primes hp (ht t h)).mpr (by rintro rfl; contradiction)
    let y := Nat.chineseRemainder co (f a) x
    refine ⟨y.val,?_,?_⟩
    · rw [prod_insert ha]
      exact Nat.chineseRemainder_lt_mul co _ _ hp.ne_zero (by omega)
    intro t h
    rcases mem_insert.mp h with rfl|ht'
    · exact y.property.1
    exact (y.property.2.of_dvd (dvd_prod_of_mem (fun i => i) ht')).trans (hres t ht')

private theorem largeCRT (M : ℕ) (f : ℕ → ℕ) :
    ∃ x, M < x ∧ x ≤ (M+2)*(∏ t ∈ smallPrimes M, t) ∧
      ∀ t : ℕ, t.Prime → t ≤ M → x ≡ f t [MOD t] := by
  let P := ∏ t ∈ smallPrimes M, t
  obtain ⟨x,hx,hr⟩ := primeCRT (smallPrimes M) (fun _ h => (mem_filter.mp h).2) f
  have hp : 1 ≤ P := Nat.succ_le_of_lt (Nat.zero_le x |>.trans_lt hx)
  refine ⟨x+(M+1)*P,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left (M+1) hp
    rw [mul_one] at h
    omega
  · change x+(M+1)*P ≤ (M+2)*P
    rw [Nat.succ_mul (M+1)]
    change x < P at hx
    omega
  intro t ht hle
  have h : t ∈ smallPrimes M := mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩
  have hmod : x+(M+1)*P ≡ x [MOD P] := Nat.add_mul_mod_self_right _ _ _
  exact (hmod.of_dvd (dvd_prod_of_mem (fun i => i) h)).trans (hr t h)

private def agrees (M n N : ℕ) := ∀ t : ℕ, t.Prime → t ≤ M → N ≡ n [MOD t]

private theorem avoid_shift {n r t s : ℕ} (h : r ≡ n+s [MOD t]) (hs : ¬ t ∣ s) :
    ¬ r ≡ n [MOD t] := by
  intro he
  exact hs (by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right n s)).mp (he.symm.trans h))

/-- A first rejection with exactly one possible earlier selected blocker. -/
def uniqueParent (n : ℕ) (G : Finset ℕ) (b a : ℕ) : Prop :=
  b ∈ G ∧ properAt n b ∧ a ∈ G ∧
    ∀ c ∈ G, (c < first n b ∧ ¬ Nat.Coprime (n-first n b) (n-c)) ↔ c = a

private theorem conflict {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : ¬ Nat.Coprime (n-a) (n-b)) :
    ∃ t : ℕ, t.Prime ∧ a ≡ n [MOD t] ∧ b ≡ n [MOD t] := by
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd h
  exact ⟨t,ht,(Nat.modEq_iff_dvd' ha).mpr (hd.trans (Nat.gcd_dvd_left _ _)),
    (Nat.modEq_iff_dvd' hb).mpr (hd.trans (Nat.gcd_dvd_right _ _))⟩

private theorem same_prime {n a b t : ℕ} (ht : t.Prime) (ha : a ≤ n) (hb : b ≤ n)
    (h : a ≡ n [MOD t]) (h' : b ≡ n [MOD t]) :
    ¬ Nat.Coprime (n-a) (n-b) := by
  intro hc
  have hd := Nat.dvd_gcd ((Nat.modEq_iff_dvd' ha).mp h) ((Nat.modEq_iff_dvd' hb).mp h')
  rw [hc.gcd_eq_one] at hd
  exact ht.one_lt.ne' (Nat.dvd_one.mp hd)

private theorem edge_of_mask {n a q p r : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (heven : 0 ≡ n [MOD 2]) (ha : a ∈ G) (haq : a ≡ n [MOD q]) (hq : q.Prime)
    (hp : p.Prime) (har : a < r) (hrp : r < p) (hbn : r+2*p < n)
    (hrq : r ≡ n [MOD q]) (hm : r+p ≡ n [MOD 2]) (hbp : r+2*p ≡ n [MOD p])
    (hr : ∀ t : ℕ, t.Prime → t ≤ r → r ≡ n [MOD t] → t = q)
    (hb : ∀ t : ℕ, t.Prime → t ≤ r+2*p → r+2*p ≡ n [MOD t] → t = p) :
    uniqueParent n G (r+2*p) a ∧ least n (r+2*p) = p ∧ first n (r+2*p) = r := by
  have hpd := (Nat.modEq_iff_dvd' hbn.le).mp hbp
  have hprop : properAt n (r+2*p) := ⟨p,hp,by omega,hpd⟩
  obtain ⟨hl,hll,hld⟩ := least_spec hprop
  have hlp := hb _ hl hll ((Nat.modEq_iff_dvd' hbn.le).mpr hld)
  have hf : first n (r+2*p) = r := by
    unfold first
    rw [hlp,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hrp]
  have hbad := same_prime hq (by omega : r ≤ n) (by omega : a ≤ n) hrq haq
  have hrg : r ∉ G := fun h => hbad (hg.pair r h a ha (by omega))
  have hmg : r+p ∉ G := by
    intro h
    exact same_prime Nat.prime_two (by omega : r+p ≤ n) (Nat.zero_le _) hm heven
      (hg.pair _ h _ hg.zero (by omega))
  have hbg : r+2*p ∈ G := by
    by_contra h
    obtain ⟨c,hc,hlt,hno⟩ := hg.reject _ hbn h
    obtain ⟨t,ht,hbt,hct⟩ := conflict hbn.le (hg.bound c hc).le hno
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp (hct.trans hbt.symm)
    have he := hb t ht ((Nat.le_of_dvd (by omega : 0 < r+2*p-c) hd).trans (Nat.sub_le _ _)) hbt
    subst t
    have hcr : c % p = r := by
      calc c % p = (r+2*p) % p := hct.trans hbt.symm
           _ = r := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hrp]
    have hx := Nat.mod_add_div c p
    rw [hcr] at hx
    rcases le_or_gt 2 (c/p) with hv|hv
    · have := Nat.mul_le_mul_left p hv
      omega
    have : c/p = 0 ∨ c/p = 1 := (show ∀ x : ℕ, x < 2 → x = 0 ∨ x = 1 by omega) _ hv
    rcases this with he|he <;> rw [he] at hx <;> simp only [mul_one,mul_zero] at hx
    · exact hrg (by rwa [show r = c by omega])
    · exact hmg (by rwa [show r+p = c by omega])
  refine ⟨⟨hbg,hprop,ha,?_⟩,hlp,hf⟩
  intro c hc
  rw [hf]
  constructor
  · rintro ⟨hlt,hno⟩
    obtain ⟨t,ht,hrt,hct⟩ := conflict (by omega : r ≤ n) (hg.bound c hc).le hno
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp (hct.trans hrt.symm)
    have he := hr t ht ((Nat.le_of_dvd (by omega : 0 < r-c) hd).trans (Nat.sub_le _ _)) hrt
    subst t
    by_contra hne
    exact same_prime hq (hg.bound c hc).le (hg.bound a ha).le hct haq
      (hg.pair c hc a ha hne)
  · rintro rfl
    exact ⟨har,hbad⟩

private theorem odd_shift {t p u : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hp : p.Prime) (htp : t < p) (hu : u = 2 ∨ u = 4) : ¬ t ∣ u*p := by
  intro hd
  have ha : ¬ t ∣ 2 := fun h => ht2.not_ge (Nat.le_of_dvd (by decide) h)
  rcases ht.dvd_mul.mp hd with h|h
  · rcases hu with rfl|rfl
    · exact ha h
    · exact (ht.dvd_mul.mp (show t ∣ 2*2 from h)).elim ha ha
  · exact ((Nat.dvd_prime hp).mp h).elim ht.one_lt.ne' htp.ne

/-- Append one vertex. Only primes up to the new offset are frozen. -/
private theorem extend_mask {M n q : ℕ} (hM : 3 ≤ M)
    (hq : q.Prime) (hq2 : 2 < q) (hqm : q ≤ M) :
    ∃ r p N : ℕ, M < r ∧ r < p ∧ p.Prime ∧ agrees M n N ∧
      r ≡ N [MOD q] ∧ r+p ≡ N [MOD 2] ∧ r+2*p ≡ N [MOD p] ∧
      (∀ t : ℕ, t.Prime → t ≤ r → r ≡ N [MOD t] → t = q) ∧
      (∀ t : ℕ, t.Prime → t ≤ r+2*p → r+2*p ≡ N [MOD t] → t = p) := by
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes
    ((M+2)*(∏ t ∈ smallPrimes M, t)+1)
  let f := fun t : ℕ => if t = q then n else if t = 2 then n+p else n+2*p
  obtain ⟨r,hr,hrB,hrf⟩ := largeCRT M f
  have hrp : r < p := by omega
  obtain ⟨N,_,_,hN⟩ := largeCRT (r+2*p) (fun t => if t ≤ M then n else r+p)
  have old : agrees M n N := by
    intro t ht h
    simpa only [ite_eq_left h] using hN t ht (by omega)
  have new : ∀ t : ℕ, t.Prime → M < t → t ≤ r+2*p → N ≡ r+p [MOD t] := by
    intro t ht h hu
    simpa only [ite_eq_right h.not_ge] using hN t ht hu
  have hrq : r ≡ n [MOD q] := by simpa [f] using hrf q hq hqm
  have hr2 : r ≡ n+p [MOD 2] := by
    simpa [f,show 2 ≠ q by omega] using hrf 2 Nat.prime_two (by omega)
  have hpn : ¬ 2 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) (by omega)
  have hm : r+p ≡ n [MOD 2] := by
    apply (hr2.add_right p).trans
    apply Nat.ModEq.symm
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show n+p+p-n = 2*p by omega]; simp)
  have hbr : r+2*p ≡ r [MOD 2] := Nat.add_mul_mod_self_left _ _ _
  refine ⟨r,p,N,hr,hrp,hp,old,hrq.trans (old q hq hqm).symm,
    hm.trans (old 2 Nat.prime_two (by omega)).symm,?_,?_,?_⟩
  · apply Nat.ModEq.symm
    apply (new p hp (by omega) (by omega)).trans
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show r+2*p-(r+p) = p by omega])
  · intro t ht hu he
    by_cases htM : t ≤ M
    · have h := he.trans (old t ht htM)
      by_contra hne
      rcases eq_or_ne t 2 with rfl|ht2
      · exact avoid_shift hr2 hpn h
      have hs : r ≡ n+2*p [MOD t] := by simpa [f,hne,ht2] using hrf t ht htM
      exact avoid_shift hs (odd_shift ht (lt_of_le_of_ne ht.two_le (Ne.symm ht2))
        hp (by omega) (Or.inl rfl)) h
    have hh := he.trans (new t ht (by omega) (by omega))
    have hd := (Nat.modEq_iff_dvd' (by omega)).mp hh
    rw [Nat.add_sub_cancel_left] at hd
    exact False.elim (((Nat.dvd_prime hp).mp hd).elim ht.one_lt.ne' (by omega))
  · intro t ht hu he
    by_cases htM : t ≤ M
    · have h := he.trans (old t ht htM)
      rcases eq_or_ne t 2 with rfl|ht2
      · exact False.elim (avoid_shift hr2 hpn (hbr.symm.trans h))
      have hl := lt_of_le_of_ne ht.two_le (Ne.symm ht2)
      rcases eq_or_ne t q with rfl|hne
      · exact False.elim (avoid_shift (hrq.add_right (2*p))
          (odd_shift ht hl hp (by omega) (Or.inl rfl)) h)
      have hs : r ≡ n+2*p [MOD t] := by simpa [f,hne,ht2] using hrf t ht htM
      have hh := hs.add_right (2*p)
      rw [show n+2*p+2*p = n+4*p by omega] at hh
      exact False.elim (avoid_shift hh (odd_shift ht hl hp (by omega) (Or.inr rfl)) h)
    have hh := (new t ht (by omega) hu).symm.trans he.symm
    have hd := (Nat.modEq_iff_dvd' (by omega)).mp hh
    rw [show r+2*p-(r+p) = p by omega] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left ht.one_lt.ne'

private theorem one_selected {n : ℕ} {G : Finset ℕ} (hg : Anchored n G) (hn : 1 < n) :
    1 ∈ G := by
  by_contra h
  obtain ⟨b,_,hb,hbad⟩ := hg.reject 1 hn h
  obtain ⟨t,ht,h1,h0⟩ := conflict hn.le (by omega : b ≤ n) hbad
  have := (h0.trans h1.symm).eq_of_lt_of_lt (hb.trans ht.one_lt) ht.one_lt
  omega

private def treeData (f : ℕ → ℕ) (K l M n : ℕ) (a q : ℕ → ℕ) : Prop :=
  3 ≤ M ∧ K ≤ M ∧ 0 ≡ n [MOD 2] ∧ a 0 = 1 ∧
  (∀ i ≤ l, a i ≤ M ∧ (q i).Prime ∧ 2 < q i ∧ q i ≤ M ∧ a i ≡ n [MOD q i]) ∧
  ∀ N > M, agrees M n N → ∀ G, Anchored N G →
    ∀ i ≤ l, a i ∈ G ∧ (0 < i → K < a i ∧
      (∀ u < i, a u < first N (a i)) ∧ first N (a i) < a i ∧
      uniqueParent N G (a i) (a (f i)))

private theorem build_tree (f : ℕ → ℕ) (hf : ∀ i, 0 < i → f i < i) (K l : ℕ) :
    ∃ M n a q, treeData f K l M n a q := by
  induction l with
  | zero =>
    refine ⟨K+3,4,fun _ => 1,fun _ => 3,by omega,by omega,by decide,rfl,?_,?_⟩
    · intro i _
      dsimp
      exact ⟨by omega,Nat.prime_three,by decide,by omega,by decide⟩
    intro N hN _ G hg i hi
    exact ⟨one_selected hg (by omega),by omega⟩
  | succ l ih =>
    obtain ⟨M,n,a,q,hM,hK,he,h1,hinfo,hprev⟩ := ih
    have hpar := hf (l+1) (by omega)
    obtain ⟨ha,hq,hq2,hqm,haq⟩ := hinfo (f (l+1)) (by omega)
    obtain ⟨r,p,N,hr,hrp,hp,hold,hrq,hm,hbp,hrr,hbb⟩ :=
      extend_mask (n := n) hM hq hq2 hqm
    let A := fun i => if i ≤ l then a i else r+2*p
    let Q := fun i => if i ≤ l then q i else p
    have he' := he.trans (hold 2 Nat.prime_two (by omega)).symm
    refine ⟨r+2*p,N,A,Q,by omega,by omega,he',by simp [A,h1],?_,?_⟩
    · intro i hi
      by_cases hil : i ≤ l
      · obtain ⟨hai,hqi,h2,hu,hres⟩ := hinfo i hil
        simp only [A,Q,hil,↓reduceIte]
        exact ⟨by omega,hqi,h2,by omega,hres.trans (hold _ hqi hu).symm⟩
      simp only [A,Q,hil,↓reduceIte]
      exact ⟨le_rfl,hp,by omega,by omega,hbp⟩
    intro W hW hmask G hg i hi
    have ht : agrees M n W := fun t h ht =>
      (hmask t h (by omega)).trans (hold t h ht)
    have ih' := hprev W (by omega) ht G hg
    by_cases hil : i ≤ l
    · rw [show A i = a i by simp [A,hil]]
      obtain ⟨hsel,hedata⟩ := ih' i hil
      refine ⟨hsel,fun hpos => ?_⟩
      obtain ⟨hlarge,hbelow,hlt,hu⟩ := hedata hpos
      have hfi := hf i hpos
      rw [show A (f i) = a (f i) by simp [A,show f i ≤ l by omega]]
      refine ⟨hlarge,?_,hlt,hu⟩
      intro u hui
      simpa [A,show u ≤ l by omega] using hbelow u hui
    have hi' : i = l+1 := by omega
    subst i
    obtain ⟨hup,_,hfirst⟩ := edge_of_mask hg
      (he.trans (ht 2 Nat.prime_two (by omega)).symm)
      (ih' (f (l+1)) (by omega)).1 (haq.trans (ht _ hq hqm).symm) hq hp
      (ha.trans_lt hr) hrp hW (hrq.trans (hmask _ hq (by omega)).symm)
      (hm.trans (hmask _ Nat.prime_two (by omega)).symm)
      (hbp.trans (hmask _ hp (by omega)).symm)
      (fun t h ht' hres => hrr t h ht' (hres.trans (hmask t h (by omega))))
      (fun t h ht' hres => hbb t h ht' (hres.trans (hmask t h ht')))
    rw [show A (l+1) = r+2*p by simp [A],
      show A (f (l+1)) = a (f (l+1)) by simp [A,show f (l+1) ≤ l by omega], hfirst]
    refine ⟨hup.1,fun _ => ⟨by omega,?_,by omega,hup⟩⟩
    intro u hu
    have hul : u ≤ l := by omega
    simpa [A,hul] using (hinfo u hul).1.trans_lt hr

/-- Arbitrary finite rooted trees in topological order. All nonroot
vertices can be forced beyond K at a common endpoint exceeding K. -/
theorem prescribed_tree (f : ℕ → ℕ) (hf : ∀ i, 0 < i → f i < i) (K l : ℕ) :
    ∃ n > K, ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ G, Anchored n G →
      ∀ i ∈ Icc 1 l, K < a i ∧
        (∀ u < i, a u < first n (a i)) ∧ first n (a i) < a i ∧
        uniqueParent n G (a i) (a (f i)) := by
  obtain ⟨M,n,a,q,_,hK,_,h1,_,h⟩ := build_tree f hf K l
  obtain ⟨N,hN,_,hres⟩ := largeCRT M (fun _ => n)
  refine ⟨N,hK.trans_lt hN,a,h1,fun G hg i hi => ?_⟩
  obtain ⟨hi1,hil⟩ := mem_Icc.mp hi
  exact (h N hN hres G hg i hil).2 hi1

/-- Concrete existence, to avoid vacuous universal quantification over scans. -/
private def actual (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 =>
      let s := actual n t
      if t+1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n-(t+1)) (n-b)
      then insert (t+1) s else s

theorem tree_small_mass (f : ℕ → ℕ) (hf : ∀ i, 0 < i → f i < i)
    (K l B : ℕ) (hB : 0 < B) :
    ∃ n > K, ∃ G, Anchored n G ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i ∈ Icc 1 l, K < a i ∧ uniqueParent n G (a i) (a (f i))) ∧
      Set.InjOn (fun i => first n (a i)) ↑(Icc 1 l) ∧
      Set.InjOn a ↑(Icc 1 l) ∧
      (∑ i ∈ Icc 1 l, (1:ℝ)/a i) ≤ 1/(B:ℝ) := by
  obtain ⟨n,hn,a,h1,h⟩ := prescribed_tree f hf (K+l*B) l
  have hg := anchored_of_scan (n := n) (by omega) (actual n) rfl (fun t => by rw [actual])
  have ht := h _ hg
  have hi : Set.InjOn (fun i => first n (a i)) ↑(Icc 1 l) := by
    intro i hI j hJ he
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact ((lt_trans (ht i hI).2.2.1 ((ht j hJ).2.1 i hlt)).ne he).elim
    · exact heq
    · exact ((lt_trans (ht j hJ).2.2.1 ((ht i hI).2.1 j hgt)).ne he.symm).elim
  refine ⟨n,by omega,_,hg,a,h1,fun i hI =>
    ⟨lt_of_le_of_lt (Nat.le_add_right _ _) (ht i hI).1,(ht i hI).2.2.2⟩,hi,
    fun i hI j hJ he => hi hI hJ (congrArg (first n) he),?_⟩
  by_cases hl : l = 0
  · subst l
    simp
  calc
    _ ≤ ∑ _i ∈ Icc 1 l, (1:ℝ)/((l:ℝ)*B) := by
      apply sum_le_sum
      intro i hI
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.le_trans (Nat.le_add_left _ _) (ht i hI).1.le)
    _ = _ := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp

#print axioms prescribed_tree
#print axioms tree_small_mass

/-! ## Iterating the factorial bound without charging an ancestor twice -/

/-- Start with any proper selected family. Keep all proper selected
parents, including those shared by several distinct first rejections. -/
def generation (n : ℕ) (G U : Finset ℕ) : ℕ → Finset ℕ
  | 0 => U
  | i+1 => (parents n G (generation n G U i)).filter (properAt n)

/-- Number of distinct first rejections in excess of distinct continuing
parents. This counts losses to roots as well as mergers. -/
def attrition (n : ℕ) (G U : Finset ℕ) (i : ℕ) : ℕ :=
  ((generation n G U i).image (first n)).card - (generation n G U (i+1)).card

theorem generation_spec {n X : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b ∧ b < X) (i : ℕ) :
    ∀ b ∈ generation n G U i, b ∈ G ∧ properAt n b ∧ 0 < b ∧ 2^i*b < X := by
  induction i with
  | zero =>
    intro b hb
    obtain ⟨h,hp,hx⟩ := hu b hb
    exact ⟨h,hp,(least_spec hp).1.pos.trans_le (least_spec hp).2.1,by simpa using hx⟩
  | succ i ih =>
    intro b hb
    rw [generation] at hb
    obtain ⟨hc,hp⟩ := mem_filter.mp hb
    obtain ⟨hbg,a,ha,hlt,_⟩ := mem_filter.mp hc
    obtain ⟨hag,hap,_,hx⟩ := ih a ha
    obtain ⟨h1,h2,_,_⟩ := first_spec hg hag hap
    refine ⟨hbg,hp,(least_spec hp).1.pos.trans_le (least_spec hp).2.1,?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : 2*b ≤ a)).trans_lt hx

/-- An update is justified by the factorial bound alone if it holds for
every rejection count consistent with that inequality. e is an upper
bound on attrition, and can be set to zero to study the ideal case. -/
def factorialStep (n u e v : ℕ) : Prop :=
  ∀ r : ℕ, 2^r*(u+1).factorial ≤ n^r → v ≤ r-e

theorem generation_lower {n X h : ℕ} {G U : Finset ℕ} {v e : ℕ → ℕ}
    (hg : Anchored n G) (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b ∧ b < X)
    (h0 : v 0 ≤ U.card)
    (ha : ∀ i < h, attrition n G U i ≤ e i)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    ∀ i ≤ h, v i ≤ (generation n G U i).card := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have hle := ih (by omega)
    have hfac := recursive_factorial hg (U := generation n G U i)
      (fun b hb => ⟨(generation_spec hg hu i b hb).1,(generation_spec hg hu i b hb).2.1⟩)
    have hh := hs i hi _ ((Nat.mul_le_mul_left _
      (Nat.factorial_le (Nat.succ_le_succ hle))).trans hfac)
    have he := ha i hi
    unfold attrition at he
    omega

/-- An offset may occur at several depths. The geometric sum through
its last appearance is less than twice its largest charge. -/
private theorem repeat_cap (F : ℕ → Finset ℕ) (b X h : ℕ)
    (hx : ∀ i, b ∈ F i → 2^i*b < X) :
    (∑ i ∈ range h, if b ∈ F i then 2^i else 0) * b ≤ 2*X := by
  have geom : ∀ m : ℕ, (∑ i ∈ range m, (2:ℕ)^i) + 1 = 2^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,pow_succ]; omega
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases hb : b ∈ F h
    · have hsum : (∑ i ∈ range (h+1), if b ∈ F i then 2^i else 0) ≤ 2^(h+1) := by
        rw [← geom]
        apply Nat.le_succ_of_le
        exact sum_le_sum fun i _ => by split <;> simp
      refine (Nat.mul_le_mul_right b hsum).trans ?_
      rw [pow_succ,mul_comm (2^h),mul_assoc]
      exact Nat.mul_le_mul_left _ (hx h hb).le
    · simpa [sum_range_succ,hb] using ih

theorem generation_mass {n X : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b ∧ b < X) (h : ℕ) :
    ((∑ i ∈ range h, 2^i*(generation n G U i).card : ℕ) : ℝ) ≤
      2*(X:ℝ)*∑ b ∈ G, (1:ℝ)/b := by
  let F := generation n G U
  have he : (∑ i ∈ range h, 2^i*(F i).card) =
      ∑ b ∈ G, ∑ i ∈ range h, if b ∈ F i then (2:ℕ)^i else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hfi : G.filter (· ∈ F i) = F i := by
      ext b
      rw [mem_filter]
      exact and_iff_right_of_imp (fun hb => (generation_spec hg hu i b hb).1)
    rw [← sum_filter,hfi,sum_const,smul_eq_mul,mul_comm]
  rw [he,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro b _
  by_cases hb : b = 0
  · have hz : ∀ i, 0 ∉ F i := fun i hi =>
      (Nat.lt_irrefl 0) (generation_spec hg hu i _ hi).2.2.1
    simp [hb,hz]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < b)]
  exact_mod_cast repeat_cap F b X h (fun i hi => (generation_spec hg hu i b hi).2.2.2)

/-- Amplification valid at a single endpoint, for arbitrary depth. -/
theorem amplified_mass {n X h : ℕ} {G U : Finset ℕ} {v e : ℕ → ℕ}
    (hg : Anchored n G) (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b ∧ b < X)
    (h0 : v 0 ≤ U.card)
    (ha : ∀ i < h, attrition n G U i ≤ e i)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    ((∑ i ∈ range (h+1), 2^i*v i : ℕ) : ℝ) ≤ 2*(X:ℝ)*∑ b ∈ G, (1:ℝ)/b := by
  refine le_trans ?_ (generation_mass hg hu (h+1))
  apply Nat.cast_le.mpr
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _
    (generation_lower hg hu h0 ha hs i (Nat.le_of_lt_succ (mem_range.mp hi)))

/-! ## Limitation inside the quarter-power window -/

private theorem factorial_upper (u : ℕ) : (u+1).factorial ≤ (u+1)^u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.factorial_succ,pow_succ,mul_comm ((u+1+1)^u)]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

/-- Even granting zero attrition, the factorial inequality admits a
rejection count of ceil(u/3) in the entire low window. This is a statement
about the numerical inequality, not existence of such an arithmetic scan. -/
theorem factorial_admits_third {n X u : ℕ} (hx : 2 ≤ X) (hn : X^4 ≤ n)
    (hu : u < X) :
    2^((u+2)/3)*(u+1).factorial ≤ n^((u+2)/3) := by
  let r := (u+2)/3
  have h : (u+1).factorial ≤ X^(3*r) := by
    refine (factorial_upper u).trans ((Nat.pow_le_pow_left hu u).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (by unfold r; omega)
  calc
    _ ≤ X^r * X^(3*r) := Nat.mul_le_mul (Nat.pow_le_pow_left hx r) h
    _ = (X^4)^r := by rw [← pow_add,← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left hn _

theorem step_ceiling {n X u e v : ℕ} (hx : 2 ≤ X) (hn : X^4 ≤ n)
    (hu : u < X) (hs : factorialStep n u e v) :
    3*v ≤ u+2 ∧ v ≤ u := by
  have h := hs _ (factorial_admits_third hx hn hu)
  omega

/-- The weighted sum stays bounded after dividing by the initial scale.
This holds for every choice of nonnegative attrition allowances. -/
theorem amplification_ceiling {n X h : ℕ} {v e : ℕ → ℕ}
    (hx : 2 ≤ X) (hn : X^4 ≤ n) (h0 : v 0 < X)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    (∑ i ∈ range (h+1), 2^i*v i) + 2^(h+1)*v h + 4 ≤
      3*v 0 + 4*2^h := by
  have hv : ∀ i ≤ h, v i < X := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      exact (step_ceiling hx hn hprev (hs i hi)).2.trans_lt hprev
  induction h with
  | zero => simp; omega
  | succ h ih =>
    have ht := ih (fun i hi => hs i (by omega)) (fun i hi => hv i (by omega))
    have hu := (step_ceiling hx hn (hv h (by omega)) (hs h (by omega))).1
    have hm := Nat.mul_le_mul_left (2^(h+1)) hu
    rw [sum_range_succ]
    rw [pow_succ (2:ℕ) (h+1)]
    rw [pow_succ (2:ℕ) h] at hm ht ⊢
    linarith only [hm,ht]

theorem bounded_certificate {n X h : ℕ} {v e : ℕ → ℕ}
    (hx : 2 ≤ X) (hn : X^4 ≤ n) (h0 : v 0 < X)
    (hh : 2^h ≤ X)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    ((∑ i ∈ range (h+1), 2^i*v i : ℕ) : ℝ) / (2*(X:ℝ)) < 7/2 := by
  have hl := amplification_ceiling hx hn h0 hs
  have hlt : (∑ i ∈ range (h+1), 2^i*v i) < 7*X := by omega
  have hs' : ((∑ i ∈ range (h+1), 2^i*v i : ℕ) : ℝ) < 7*(X:ℝ) := by exact_mod_cast hlt
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*X)]
  linarith only [hs']

#print axioms generation_spec
#print axioms generation_lower
#print axioms generation_mass
#print axioms amplified_mass
#print axioms factorial_admits_third
#print axioms step_ceiling
#print axioms amplification_ceiling
#print axioms bounded_certificate

/-- No depth restriction is needed for a certificate tied to a real
scan, since every layer above the available depth is empty. -/
theorem scan_certificate_ceiling {n X h : ℕ} {G U : Finset ℕ} {v e : ℕ → ℕ}
    (hg : Anchored n G) (hu : ∀ b ∈ U, b ∈ G ∧ properAt n b ∧ b < X)
    (hx : 2 ≤ X) (hn : X^4 ≤ n) (h0 : v 0 ≤ U.card)
    (ha : ∀ i < h, attrition n G U i ≤ e i)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    ((∑ i ∈ range (h+1), 2^i*v i : ℕ) : ℝ) / (2*(X:ℝ)) < 7/2 := by
  have hsub : U ⊆ Ico 1 X := by
    intro b hb
    exact mem_Ico.mpr ⟨(least_spec (hu b hb).2.1).1.pos.trans_le
      (least_spec (hu b hb).2.1).2.1,(hu b hb).2.2⟩
  have hv : v 0 < X := by
    have := h0.trans (card_le_card hsub)
    rw [Nat.card_Ico] at this
    omega
  induction h with
  | zero => exact bounded_certificate hx hn hv (by simp; omega) hs
  | succ h ih =>
    by_cases hh : 2^(h+1) ≤ X
    · exact bounded_certificate hx hn hv hh hs
    have hem : generation n G U (h+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨_,_,hp,hl⟩ := generation_spec hg hu _ b hb
      exact hh ((Nat.le_mul_of_pos_right _ hp).trans hl.le)
    have ht := generation_lower hg hu h0 ha hs (h+1) le_rfl
    rw [hem,card_empty] at ht
    rw [sum_range_succ,Nat.eq_zero_of_le_zero ht,mul_zero,add_zero]
    exact ih (fun i hi => ha i (by omega)) (fun i hi => hs i (by omega))

/-- Remove just one count per nonempty generation. The rest contracts
geometrically even with the most favorable attrition allowance. -/
theorem excess_bound {n X h : ℕ} {v e : ℕ → ℕ}
    (hx : 2 ≤ X) (hn : X^4 ≤ n) (h0 : v 0 < X)
    (hs : ∀ i < h, factorialStep n (v i) (e i) (v (i+1))) :
    (∑ i ∈ range (h+1), 2^i*(v i-1)) + 2^(h+1)*(v h-1) ≤ 3*(v 0-1) ∧
      v h < X := by
  induction h with
  | zero => simp; omega
  | succ h ih =>
    obtain ⟨ht,hv⟩ := ih (fun i hi => hs i (by omega))
    obtain ⟨hl,hu⟩ := step_ceiling hx hn hv (hs h (by omega))
    refine ⟨?_,hu.trans_lt hv⟩
    have hcon : 3*(v (h+1)-1) ≤ v h-1 := by omega
    have hm := Nat.mul_le_mul_left (2^(h+1)) hcon
    rw [sum_range_succ,pow_succ (2:ℕ) (h+1)]
    linarith only [ht,hm]

/-- Arbitrarily many disjoint starting families, with different cutoffs,
attrition estimates and depths. Beyond the first unit in each generation,
all certified mass is paid for by three times the starting mass. -/
theorem disjoint_excess {n : ℕ} {D : Finset ℕ} {U : ℕ → Finset ℕ}
    {X h : ℕ → ℕ} {v e : ℕ → ℕ → ℕ}
    (hd : (↑D : Set ℕ).PairwiseDisjoint U)
    (hu : ∀ d ∈ D, ∀ b ∈ U d, 0 < b ∧ b < X d)
    (hx : ∀ d ∈ D, 2 ≤ X d) (hn : ∀ d ∈ D, X d ^ 4 ≤ n)
    (h0 : ∀ d ∈ D, v d 0 ≤ (U d).card)
    (hs : ∀ d ∈ D, ∀ i < h d, factorialStep n (v d i) (e d i) (v d (i+1))) :
    (∑ d ∈ D, ((∑ i ∈ range (h d+1), 2^i*(v d i-1) : ℕ) : ℝ) / X d) ≤
      3 * ∑ b ∈ D.biUnion U, (1:ℝ)/b := by
  rw [sum_biUnion hd,mul_sum]
  apply sum_le_sum
  intro d hD
  have hsub : U d ⊆ Ico 1 (X d) := fun b hb => mem_Ico.mpr (hu d hD b hb)
  have hv := (h0 d hD).trans (card_le_card hsub)
  rw [Nat.card_Ico] at hv
  have hx' := hx d hD
  have hle := (excess_bound hx' (hn d hD) (by omega : v d 0 < X d) (hs d hD)).1
  have hcard := h0 d hD
  have hcap : (∑ i ∈ range (h d+1), 2^i*(v d i-1)) ≤ 3*(U d).card := by omega
  calc
    _ ≤ 3*((U d).card:ℝ) / X d := div_le_div_of_nonneg_right
      (by exact_mod_cast hcap) (Nat.cast_nonneg _)
    _ = 3 * ∑ _b ∈ U d, (1:ℝ)/X d := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun b hb => one_div_le_one_div_of_le
        (by exact_mod_cast (hu d hD b hb).1) (by exact_mod_cast (hu d hD b hb).2.le)

#print axioms scan_certificate_ceiling
#print axioms excess_bound
#print axioms disjoint_excess

end Erdos460.CoverBias
