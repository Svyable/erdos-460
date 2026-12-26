/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module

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
end Erdos460.CoverBias
