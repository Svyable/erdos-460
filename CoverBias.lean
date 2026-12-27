/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log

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

/-! ## All earlier occurrences and the limits of harmonic demand -/

private theorem prime_factorial {p k : ℕ} (hp : p.Prime) (hd : p ∣ k.factorial) : p ≤ k := by
  induction k with
  | zero => exact (hp.one_lt.ne' (Nat.dvd_one.mp hd)).elim
  | succ k ih =>
    rw [Nat.factorial_succ] at hd
    exact (hp.dvd_mul.mp hd).elim (Nat.le_of_dvd (by omega)) (fun h => Nat.le_succ_of_le (ih h))


/-- Each earlier occurrence needs an earlier owner of a different prime.
That prime cannot divide the backward step index. -/
theorem occurrence {n b p t : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hb : b ∈ G) (hp : p.Prime) (hd : p ∣ n-b) (ht : 0 < t) (hle : t*p ≤ b) :
    b-t*p ∉ G ∧ ∃ c ∈ G, c < b-t*p ∧ ∃ q : ℕ, q.Prime ∧
      q ∣ n-c ∧ q ∣ (n-b)+t*p ∧ ¬ q ∣ n-b ∧ ¬ q ∣ t ∧ q ≠ p := by
  have hbn := hg.bound b hb
  have hlt : b-t*p < b := by have := Nat.mul_pos ht hp.pos; omega
  have he : n-(b-t*p) = n-b+t*p := by omega
  have hr : b-t*p ∉ G := by
    intro ha
    have h := hg.pair b hb _ ha hlt.ne'
    rw [he] at h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hd,dvd_add hd (dvd_mul_left _ _)⟩) h
  obtain ⟨c,hc,hca,hbad⟩ := hg.reject _ (by omega : b-t*p < n) hr
  rw [he] at hbad
  obtain ⟨q,hq,hqa,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hno : ¬ q ∣ n-b := fun h => Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hq,h,hqc⟩ (hg.pair b hb c hc (by omega))
  exact ⟨hr,c,hc,hca,q,hq,hqc,hqa,hno,
    fun h => hno ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h p)).mpr hqa),
    fun h => hno (h.symm ▸ hd)⟩

/-- A row sampled at positive multiples of K! has distinct witnesses.
The shift s permits any window of K consecutive multiples. -/
theorem row_witnesses {n b p K s : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hb : b ∈ G) (hp : p.Prime) (hd : p ∣ n-b)
    (hlen : (s+K)*K.factorial*p ≤ b) :
    ∃ Q : Finset ℕ, Q.card = K ∧ ∀ q ∈ Q, q.Prime ∧ K < q ∧
      ∃ c ∈ G, c < b-s*K.factorial*p ∧ q ∣ n-c := by
  let T := Ico s (s+K)
  have aux : ∀ i ∈ T, ∃ q : ℕ, q.Prime ∧ K < q ∧ q ≠ p ∧
      q ∣ n-b+(i+1)*K.factorial*p ∧ ∃ c ∈ G, c < b-s*K.factorial*p ∧ q ∣ n-c := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hle := (Nat.mul_le_mul_right p (Nat.mul_le_mul_right K.factorial
      (show i+1 ≤ s+K from hu))).trans hlen
    obtain ⟨_,c,hc,hlt,q,hq,hqc,hqa,_,hnt,hne⟩ :=
      occurrence hg hb hp hd (by positivity) hle
    have hbig : K < q := lt_of_not_ge fun h =>
      hnt (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos h) _)
    have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_right K.factorial
      (show s ≤ i+1 by omega))
    exact ⟨q,hq,hbig,hne,hqa,c,hc,by omega,hqc⟩
  choose! f hf using aux
  have neq : ∀ i ∈ T, ∀ j ∈ T, i < j → f i ≠ f j := by
    intro i hi j hj hlt he
    obtain ⟨hq,hbig,hne,hdi,_⟩ := hf i hi
    have hdj := (hf j hj).2.2.2.1
    rw [← he] at hdj
    have h := Nat.dvd_sub hdj hdi
    rw [Nat.add_sub_add_left,← Nat.sub_mul,← Nat.sub_mul,Nat.add_sub_add_right] at h
    have hnp : ¬ f i ∣ p := fun hh => ((Nat.dvd_prime hp).mp hh).elim hq.one_lt.ne' hne
    have hnf : ¬ f i ∣ K.factorial := fun hh =>
      hbig.not_ge (prime_factorial hq hh)
    have hdiff := (hq.dvd_mul.mp ((hq.dvd_mul.mp h).resolve_right hnp)).resolve_right hnf
    have hu := Nat.le_of_dvd (by omega : 0 < j-i) hdiff
    have := mem_Ico.mp hi
    have := mem_Ico.mp hj
    omega
  refine ⟨T.image f,?_,?_⟩
  · have hinj : Set.InjOn f ↑T := by
      intro i hi j hj h
      rcases lt_trichotomy i j with hl|hl|hl
      · exact (neq i hi j hj hl h).elim
      · exact hl
      · exact (neq j hj i hi hl h.symm).elim
    rw [card_image_iff.mpr hinj, Nat.card_Ico]
    omega
  intro q h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨(hf i hi).1,(hf i hi).2.1,(hf i hi).2.2.2.2⟩

/-- Count earlier owners, retaining the anchor as one explicit exception. -/
theorem row_mass {n b p K s L : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hb : b ∈ G) (hp : p.Prime) (hd : p ∣ n-b)
    (hlen : (s+K)*K.factorial*p ≤ b) (hK : 0 < K) (hn : n ≤ 2^L) :
    let X := b-s*K.factorial*p
    ((K+1:ℕ)^K ≤ n^((G.filter (· < X)).card)) ∧
    ∀ m : ℕ, 2^m ≤ K+1 →
      (m:ℝ)*K ≤ L * (1+(X:ℝ)*∑ c ∈ G.filter (· < X), (1:ℝ)/c) := by
  intro X
  let H := G.filter (· < X)
  obtain ⟨Q,hcard,ht⟩ := row_witnesses hg hb hp hd hlen
  let M := ∏ c ∈ H, (n-c)
  have hpos : 0 < M := by
    have h : (∏ _c ∈ H, (1:ℕ)) ≤ M :=
      prod_le_prod fun c hc => Nat.sub_pos_of_lt (hg.bound c (mem_filter.mp hc).1)
    simp only [prod_const_one] at h
    exact h
  have hsub : Q ⊆ M.primeFactors := by
    intro q hq
    obtain ⟨hpr,_,c,hc,hl,hdv⟩ := ht q hq
    exact Nat.mem_primeFactors.mpr ⟨hpr,hdv.trans
      (dvd_prod_of_mem (fun c => n-c) (show c ∈ H from mem_filter.mpr ⟨hc,hl⟩)),hpos.ne'⟩
  have hcost : (K+1)^K ≤ n^H.card := by
    calc
      _ = ∏ _q ∈ Q, (K+1) := by rw [prod_const,hcard]
      _ ≤ ∏ q ∈ Q, q := prod_le_prod fun q hq => (ht q hq).2.1
      _ ≤ M := Nat.le_of_dvd hpos ((prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
        (Nat.prod_primeFactors_dvd M))
      _ ≤ _ := by rw [← prod_const]; exact prod_le_prod fun c _ => Nat.sub_le n c
  refine ⟨hcost,?_⟩
  intro m hm
  have hmk : m*K ≤ L*H.card := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left hm _).trans (hcost.trans (Nat.pow_le_pow_left hn _))
  have hx : 0 < X := by
    have h := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (show s < s+K by omega) (Nat.factorial_pos K)) hp.pos
    exact Nat.sub_pos_of_lt (h.trans_le hlen)
  have hz : 0 ∈ H := mem_filter.mpr ⟨hg.zero,hx⟩
  have hsum : (H.card : ℝ) ≤ 1+(X:ℝ)*∑ c ∈ H, (1:ℝ)/c := by
    have he : (H.card : ℝ) = 1+∑ _c ∈ H.erase 0, (1:ℝ) := by
      have hc : H.card = (H.erase 0).card + 1 := (card_erase_add_one hz).symm
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (by omega : H.card = 1+(H.erase 0).card)
    rw [he,mul_sum,← add_sum_erase _ (fun c : ℕ => (X:ℝ)*((1:ℝ)/c)) hz]
    simp only [Nat.cast_zero,div_zero,mul_zero,zero_add]
    apply add_le_add_right
    apply sum_le_sum
    intro c hc
    have hcp := Nat.pos_of_ne_zero (mem_erase.mp hc).1
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hcp : (0:ℝ) < c),one_mul]
    exact_mod_cast (mem_filter.mp (mem_erase.mp hc).2).2.le
  exact le_trans (by exact_mod_cast hmk : (m:ℝ)*K ≤ L*(H.card:ℝ))
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

private theorem factor_two_mod_three (m : ℕ) (hm : m%3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%3 = 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨d,rfl⟩ := hpm
    by_cases he : p%3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,he⟩
    rw [Nat.mul_mod] at hm
    have hd : d%3 = 2 := by
      have h : p%3 = 0 ∨ p%3 = 1 := by omega
      rcases h with h|h <;> rw [h] at hm <;> simp at hm
      exact hm
    have hlt : d < p*d := by
      have := Nat.mul_le_mul_right d hp.two_le
      omega
    obtain ⟨q,hq,hqd,hmod⟩ := ih d hlt hd
    exact ⟨q,hq,dvd_mul_of_dvd_right hqd _,hmod⟩

private theorem far_prime (M : ℕ) : ∃ b : ℕ, b.Prime ∧ M < b ∧ b%3 = 2 := by
  have h := Nat.factorial_pos M
  obtain ⟨b,hb,hd,he⟩ := factor_two_mod_three (3*M.factorial-1) (by omega)
  refine ⟨b,hb,?_,he⟩
  by_contra! hle
  have hd' := dvd_mul_of_dvd_right (Nat.dvd_factorial hb.pos hle) 3
  exact hb.ne_one (Nat.dvd_one.mp ((Nat.dvd_sub_iff_right (by omega) hd').mp hd))

private theorem power_three (a : ℕ) (ha : 0 < a)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q = 3) : ∃ i, a = 3^i := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases he : a = 1
    · exact ⟨0,he⟩
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    have := h q hq hd
    subst q
    obtain ⟨d,rfl⟩ := hd
    obtain ⟨i,hi⟩ := ih d (by omega) (by omega)
      (fun p hp hpd => h p hp (dvd_mul_of_dvd_right hpd _))
    exact ⟨i+1,by rw [hi,pow_succ,mul_comm]⟩

private theorem powers_mass {S : Finset ℕ} {b : ℕ}
    (h : ∀ a ∈ S, a < b ∧ ∃ i, a = 3^i) :
    ∑ a ∈ S, (1:ℝ)/a ≤ 3/2 := by
  have hsub : S ⊆ (range b).image (fun i => (3:ℕ)^i) := by
    intro a ha
    obtain ⟨hl,i,rfl⟩ := h a ha
    exact mem_image.mpr ⟨i,mem_range.mpr
      ((Nat.lt_pow_self (by decide : 1 < (3:ℕ))).trans hl),rfl⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (1:ℝ)/a)
    hsub (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  push_cast
  have hg : ∀ l : ℕ, (∑ i ∈ range l, (1:ℝ)/3^i) + 3/(2*3^l) = 3/2 := by
    intro l
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [sum_range_succ,pow_succ]
      have he : (1:ℝ)/3^l + 3/(2*(3^l*3)) = 3/(2*3^l) := by field_simp; ring
      linarith
  exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 3/(2*3^b))).trans_eq (hg b)
/-- An arbitrarily long complete row, entirely paid by the anchor.
Only the prefix through b is bounded. -/
theorem anchor_row (M : ℕ) :
    ∃ n b : ℕ, ∃ G : Finset ℕ, Anchored n G ∧ b^4 < n ∧ M < b/3 ∧
      b ∈ G ∧ least n b = 3 ∧ (∀ q : ℕ, q.Prime → q ≤ b → q ∣ n-b → q = 3) ∧
      (∀ t ∈ Icc 1 (b/3), b-t*3 ∉ G ∧ ¬ Nat.Coprime (n-(b-t*3)) n) ∧
      (∑ a ∈ G.filter (fun a => 0 < a ∧ a ≤ b), (1:ℝ)/a) ≤ 3/2 + 1/(b:ℝ) := by
  obtain ⟨b,hb,hlarge,hmod⟩ := far_prime (3*M+3)
  have hb4 : b ≤ b^4 := Nat.le_self_pow (by decide) _
  let f := fun t : ℕ => if t = 3 then 2 else if t = b then 1 else 0
  obtain ⟨n,hn,_,hres⟩ := largeCRT (b^4) f
  have hbn := hb4.trans_lt hn
  have hn3 : n%3 = 2 := by
    have h := hres 3 Nat.prime_three (by omega)
    simpa [Nat.ModEq,f] using h
  have hnb : n%b = 1 := by
    have h := hres b hb hb4
    simpa [Nat.ModEq,f,show b ≠ 3 by omega,Nat.mod_eq_of_lt hb.one_lt] using h
  have hzero : ∀ q : ℕ, q.Prime → q < b → q ≠ 3 → q ∣ n := by
    intro q hq hlt hne
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [f,hne,hlt.ne] using hres q hq (by omega)
  let G := actual n (n-1)
  have hg : Anchored n G := anchored_of_scan (by omega) (actual n) rfl (fun t => by rw [actual])
  have only : ∀ a ∈ G, 0 < a → a < b → ∃ i, a = 3^i := by
    intro a ha hpos hlt
    apply power_three a hpos
    intro q hq hd
    by_contra hne
    have hqn := hzero q hq ((Nat.le_of_dvd hpos hd).trans_lt hlt) hne
    have hc := hg.pair a ha 0 hg.zero hpos.ne'
    rw [Nat.sub_zero] at hc
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,Nat.dvd_sub hqn hd,hqn⟩ hc
  have hno : ∀ a ∈ G, a < b → a%3 ≠ 2 := by
    intro a ha hlt
    rcases Nat.eq_zero_or_pos a with he|hpos
    · simp [he]
    obtain ⟨i,rfl⟩ := only a ha hpos hlt
    cases i with
    | zero => decide
    | succ i => rw [pow_succ,Nat.mul_mod_left]; decide
  have hunique : ∀ q : ℕ, q.Prime → q ≤ b → q ∣ n-b → q = 3 := by
    intro q hq hle hd
    have hcon : b%q = n%q := (Nat.modEq_iff_dvd' hbn.le).mpr hd
    rcases hle.eq_or_lt with he|hlt
    · subst q
      rw [Nat.mod_self,hnb] at hcon
      contradiction
    by_contra hne
    have hqb := (Nat.dvd_sub_iff_right hbn.le (hzero q hq hlt hne)).mp hd
    exact hlt.ne (((Nat.dvd_prime hb).mp hqb).resolve_left hq.ne_one)
  have hd3 : 3 ∣ n-b := (Nat.modEq_iff_dvd' hbn.le).mp (hmod.trans hn3.symm)
  have hprop : properAt n b := ⟨3,Nat.prime_three,by omega,hd3⟩
  obtain ⟨hl,hu,hd⟩ := least_spec hprop
  have hsel : b ∈ G := by
    by_contra h
    obtain ⟨c,hc,hlt,hbad⟩ := hg.reject b hbn h
    obtain ⟨q,hq,hqb,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hdiff : q ∣ b-c := by
      rw [show b-c = (n-c)-(n-b) by omega]
      exact Nat.dvd_sub hqc hqb
    have he := hunique q hq ((Nat.le_of_dvd (by omega : 0 < b-c) hdiff).trans
      (Nat.sub_le _ _)) hqb
    subst q
    exact hno c hc hlt (by omega)
  refine ⟨n,b,G,hg,hn,by omega,hsel,hunique _ hl hu hd,hunique,?_,?_⟩
  · intro t ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    have hlt : b-t*3 < b := by omega
    have hpos : 1 < b-t*3 := by omega
    have hr : b-t*3 ∉ G := fun h => hno _ h hlt (by omega)
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hpos.ne'
    have hne : q ≠ 3 := by rintro rfl; omega
    have hqn := hzero q hq ((Nat.le_of_dvd (by omega : 0 < b-t*3) hqd).trans_lt hlt) hne
    exact ⟨hr,Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,Nat.dvd_sub hqn hqd,hqn⟩⟩
  · have hm : b ∈ G.filter (fun a => 0 < a ∧ a ≤ b) :=
      mem_filter.mpr ⟨hsel,by omega,le_rfl⟩
    rw [← sum_erase_add _ (fun a : ℕ => (1:ℝ)/a) hm]
    apply add_le_add_left
    apply powers_mass (b := b)
    intro a ha
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    obtain ⟨hag,hpos,hle⟩ := mem_filter.mp ha'
    exact ⟨by omega,only a hag hpos (by omega)⟩

#print axioms occurrence
#print axioms row_witnesses
#print axioms row_mass
#print axioms anchor_row

/-- Earlier offsets on the row owned by b at prime p. -/
def earlierRow (b p : ℕ) :=
  (Icc 1 (b/p)).image (fun t => b-t*p)

theorem earlierRow_card (b : ℕ) {p : ℕ} (hp : p.Prime) :
    (earlierRow b p).card = b/p := by
  have hi : Set.InjOn (fun t => b-t*p) ↑(Icc 1 (b/p)) := by
    intro i hi j hj he
    have h1 := (Nat.le_div_iff_mul_le hp.pos).mp (mem_Icc.mp hi).2
    have h2 := (Nat.le_div_iff_mul_le hp.pos).mp (mem_Icc.mp hj).2
    change b-i*p = b-j*p at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
  unfold earlierRow
  rw [card_image_iff.mpr hi,Nat.card_Icc,Nat.add_sub_cancel]

/-- All rows at once, including multiple primes owned by one selected
offset. A blocker prime is different from every incoming prime. -/
theorem row_collision {n : ℕ} {G P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    {a : ℕ} (ha : a ∈ P.biUnion (fun p => earlierRow (b p) p)) :
    a ∉ G ∧ ∃ c ∈ G, c < a ∧ ∃ q : ℕ, q.Prime ∧ q ∣ n-c ∧
      q * (∏ p ∈ P.filter (fun p => a ∈ earlierRow (b p) p), p) ∣ n-a := by
  let F := P.filter (fun p => a ∈ earlierRow (b p) p)
  have aux : ∀ p ∈ F, a < b p ∧ p ∣ n-a ∧ a ∉ G := by
    intro p h
    obtain ⟨hp,ha'⟩ := mem_filter.mp h
    obtain ⟨hpr,hsel,hd⟩ := hb p hp
    obtain ⟨t,ht,ht'⟩ := mem_image.mp ha'
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    have hle := (Nat.le_div_iff_mul_le hpr.pos).mp ht2
    have := hg.bound _ hsel
    have := Nat.mul_pos ht1 hpr.pos
    change b p-t*p = a at ht'
    refine ⟨by omega,?_,ht' ▸ (occurrence hg hsel hpr hd ht1 hle).1⟩
    rw [show n-a = n-b p+t*p by omega]
    exact dvd_add hd (dvd_mul_left _ _)
  obtain ⟨p,hp,hpa⟩ := mem_biUnion.mp ha
  obtain ⟨hlt,_,hr⟩ := aux p (mem_filter.mpr ⟨hp,hpa⟩)
  have han := hlt.trans (hg.bound _ (hb p hp).2.1)
  obtain ⟨c,hc,hca,hbad⟩ := hg.reject _ han hr
  obtain ⟨q,hq,hqa,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hout : q ∉ F := by
    intro hf
    obtain ⟨_,hsel,hd⟩ := hb q (mem_filter.mp hf).1
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqc,hd⟩
      (hg.pair c hc _ hsel (hca.trans (aux q hf).1).ne)
  have hsub : insert q F ⊆ (n-a).primeFactors := by
    intro t ht
    apply Nat.mem_primeFactors.mpr
    rcases mem_insert.mp ht with rfl|h
    · exact ⟨hq,hqa,by omega⟩
    exact ⟨(hb t (mem_filter.mp h).1).1,(aux t h).2.1,by omega⟩
  have h := (prod_dvd_prod_of_subset _ _ (fun t => t) hsub).trans
    (Nat.prod_primeFactors_dvd _)
  rw [prod_insert hout] at h
  exact ⟨hr,c,hc,hca,q,hq,hqc,h⟩

theorem all_rows_product {n : ℕ} {G P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p) :
    let R := P.biUnion (fun p => earlierRow (b p) p)
    2^R.card * (∏ p ∈ P, p^(b p/p)) ≤ ∏ a ∈ R, (n-a) := by
  intro R
  have h : ∀ a ∈ R, 2 * (∏ p ∈ P.filter (fun p => a ∈ earlierRow (b p) p), p) ≤ n-a := by
    intro a ha
    obtain ⟨_,c,hc,hl,q,hq,_,hd⟩ := row_collision hg hb ha
    obtain ⟨p,hp,hpa⟩ := mem_biUnion.mp ha
    obtain ⟨t,_,he⟩ := mem_image.mp hpa
    have := hg.bound _ (hb p hp).2.1
    change b p-t*p = a at he
    exact (Nat.mul_le_mul_right _ hq.two_le).trans (Nat.le_of_dvd (by omega) hd)
  have hu := prod_le_prod h
  simp only [prod_mul_distrib,prod_const,prod_filter] at hu
  rw [prod_comm (s := R) (t := P)] at hu
  refine le_trans (le_of_eq ?_) hu
  congr 1
  apply prod_congr rfl
  intro p hp
  have he : R.filter (fun a => a ∈ earlierRow (b p) p) = earlierRow (b p) p := by
    ext a
    rw [mem_filter]
    exact and_iff_right_of_imp (fun ha => mem_biUnion.mpr ⟨p,hp,ha⟩)
  rw [← prod_filter,he,prod_const,earlierRow_card _ (hb p hp).1]

#print axioms earlierRow_card
#print axioms row_collision
#print axioms all_rows_product

/-- Union all earlier occurrences, deleting the ones the anchor can cover. -/
def demand (n : ℕ) (P : Finset ℕ) (b : ℕ → ℕ) :=
  (P.biUnion (fun p => earlierRow (b p) p)).filter fun a => Nat.Coprime (n-a) n

def serves (n c a : ℕ) : Prop := c < a ∧ ¬ Nat.Coprime (n-a) (n-c)

/-- Nonnegative prices on the distinct demands give a lower bound on
positive selected mass. Each earlier owner pays its reciprocal only once. -/
theorem demand_mass {n : ℕ} {G P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (w : ℕ → ℝ) (hw : ∀ a ∈ demand n P b, 0 ≤ w a)
    (hpay : ∀ c ∈ G, 0 < c →
      ∑ a ∈ (demand n P b).filter (serves n c), w a ≤ (1:ℝ)/c) :
    ∑ a ∈ demand n P b, w a ≤ ∑ c ∈ G, (1:ℝ)/c := by
  let D := demand n P b
  calc
    _ ≤ ∑ a ∈ D, ∑ c ∈ G, if serves n c a then w a else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hr,_⟩ := mem_filter.mp ha
      have hnot := (row_collision hg hb hr).1
      obtain ⟨p,hp,hpa⟩ := mem_biUnion.mp hr
      obtain ⟨t,_,rfl⟩ := mem_image.mp hpa
      have hlt := (Nat.sub_le (b p) (t*p)).trans_lt (hg.bound _ (hb p hp).2.1)
      obtain ⟨c,hc,hl,hbad⟩ := hg.reject _ hlt hnot
      have h := single_le_sum (f := fun x => if serves n x (b p-t*p) then w (b p-t*p) else 0)
        (fun x _ => by split; exact hw _ ha; exact le_rfl) hc
      rwa [ite_eq_left (show serves n c (b p-t*p) from ⟨hl,hbad⟩)] at h
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro c hc
      rw [← sum_filter]
      rcases Nat.eq_zero_or_pos c with rfl|hpos
      · have h : D.filter (serves n 0) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨had,_,hnc⟩ := mem_filter.mp ha
          exact hnc (by simpa using (mem_filter.mp had).2)
        rw [h]
        simp
      exact hpay c hc hpos

/-- If at most F distinct demands can use any one positive owner,
their harmonic mass transfers with loss F. -/
theorem demand_transfer {n F : ℕ} {G P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p) (hf : 0 < F)
    (hload : ∀ c ∈ G, 0 < c → ((demand n P b).filter (serves n c)).card ≤ F) :
    ∑ a ∈ demand n P b, (1:ℝ)/a ≤ F * ∑ c ∈ G, (1:ℝ)/c := by
  rw [← div_le_iff₀' (by positivity : (0:ℝ) < F), Finset.sum_div]
  apply demand_mass hg hb (fun a => (1:ℝ)/a/F) (fun _ _ => by positivity)
  intro c hc hpos
  let S := (demand n P b).filter (serves n c)
  calc
    _ ≤ ∑ _a ∈ S, (1:ℝ)/c/F := by
      apply sum_le_sum
      intro a ha
      exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le
        (by exact_mod_cast hpos) (by exact_mod_cast (mem_filter.mp ha).2.1.le)) (by positivity)
    _ ≤ (F:ℝ)*((1:ℝ)/c/F) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hload c hc hpos) (by positivity)
    _ = _ := by field_simp

#print axioms demand_mass
#print axioms demand_transfer

private theorem factor_five (m : ℕ) (hm : m%5 = 2 ∨ m%5 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p%5 = 2 ∨ p%5 = 3) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨d,rfl⟩ := hpm
    by_cases he : p%5 = 2 ∨ p%5 = 3
    · exact ⟨p,hp,dvd_mul_right _ _,he⟩
    rw [Nat.mul_mod] at hm
    have hd : d%5 = 2 ∨ d%5 = 3 := by
      have h : p%5 = 0 ∨ p%5 = 1 ∨ p%5 = 4 := by omega
      rcases h with h|h|h <;> rw [h] at hm <;> omega
    have hlt : d < p*d := by
      have := Nat.mul_le_mul_right d hp.two_le
      omega
    obtain ⟨q,hq,hqd,hmod⟩ := ih d hlt hd
    exact ⟨q,hq,dvd_mul_of_dvd_right hqd _,hmod⟩

private theorem far_five (M : ℕ) :
    ∃ b : ℕ, b.Prime ∧ M < b ∧ (b%5 = 2 ∨ b%5 = 3) := by
  obtain ⟨m,_,_,hr⟩ := largeCRT (M+5) (fun t => if t = 5 then 2 else 1)
  have he : m%5 = 2 := by simpa [Nat.ModEq] using hr 5 (by decide) (by omega)
  obtain ⟨p,hp,hd,hmod⟩ := factor_five m (Or.inl he)
  refine ⟨p,hp,?_,hmod⟩
  by_contra! hle
  have hne : p ≠ 5 := by omega
  have h1 : m ≡ 1 [MOD p] := by simpa [hne] using hr p hp (by omega)
  exact hp.ne_one (Nat.dvd_one.mp ((h1.dvd_iff (dvd_refl p)).mp hd))
private theorem power_five (a : ℕ) (ha : 0 < a)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q = 5) : ∃ i, a = 5^i := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases he : a = 1
    · exact ⟨0,he⟩
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    have := h q hq hd
    subst q
    obtain ⟨d,rfl⟩ := hd
    obtain ⟨i,hi⟩ := ih d (by omega) (by omega)
      (fun p hp hpd => h p hp (dvd_mul_of_dvd_right hpd _))
    exact ⟨i+1,by rw [hi,pow_succ,mul_comm]⟩

private theorem shift_mass {S : Finset ℕ} {b : ℕ}
    (h : ∀ a ∈ S, a < b ∧ ∃ i, a = 1+5^i) :
    ∑ a ∈ S, (1:ℝ)/a ≤ 5/4 := by
  have hsub : S ⊆ (range b).image (fun i => 1+(5:ℕ)^i) := by
    intro a ha
    obtain ⟨hl,i,rfl⟩ := h a ha
    have := Nat.lt_pow_self (a := 5) (n := i) (by decide)
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (1:ℝ)/a)
    hsub (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  push_cast
  have hg : ∀ l : ℕ, (∑ i ∈ range l, (1:ℝ)/5^i) + 5/(4*5^l) = 5/4 := by
    intro l
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [sum_range_succ,pow_succ]
      have he : (1:ℝ)/5^l + 5/(4*(5^l*5)) = 5/(4*5^l) := by field_simp; ring
      linarith
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 5/(4*5^b))).trans_eq (hg b))
  exact sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) (by linarith)

/-- An entire row is anchor-free, but offset one alone blocks every entry. -/
theorem one_row (M : ℕ) :
    ∃ n b : ℕ, ∃ G : Finset ℕ, Anchored n G ∧ b^4 < n ∧ M < b/5 ∧
      b ∈ G ∧ least n b = 5 ∧ (∀ q : ℕ, q.Prime → q ≤ b → q ∣ n-b → q = 5) ∧
      (∀ a ∈ G, a < b → ¬ properAt n a) ∧
      1 ∈ G ∧ (∀ a ∈ earlierRow b 5, a ∉ G ∧ Nat.Coprime (n-a) n ∧ serves n 1 a) ∧
      (∑ a ∈ G.filter (fun a => 0 < a ∧ a ≤ b), (1:ℝ)/a) ≤ 9/4 + 1/(b:ℝ) := by
  obtain ⟨B,hB,hl,hmod⟩ := far_five (5*M+5)
  let b := B+1
  have hb4 : b ≤ b^4 := Nat.le_self_pow (by decide) _
  let f := fun t : ℕ => if t = 5 then b else if t = B then 2 else 1
  obtain ⟨n,hn,_,hres⟩ := largeCRT (b^4) f
  have hbn := hb4.trans_lt hn
  have h5 : Nat.Prime 5 := by decide
  have hn5 : n%5 = b%5 := by simpa [f,Nat.ModEq] using hres 5 h5 (by omega)
  have hnB : n%B = 2 := by
    simpa [f,Nat.ModEq,show B ≠ 5 by omega,Nat.mod_eq_of_lt (show 2 < B by omega)]
      using hres B hB (by omega)
  have hsmall : ∀ q : ℕ, q.Prime → q < B → q ≠ 5 → n%q = 1 := by
    intro q hq hlt hne
    simpa [Nat.ModEq,f,hne,hlt.ne,Nat.mod_eq_of_lt hq.one_lt] using hres q hq (by omega)
  have hcop : ∀ a : ℕ, 0 < a → a < b → Nat.Coprime (n-a) n := by
    intro a hpos hlt
    by_contra hbad
    obtain ⟨q,hq,hd,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hqa := (Nat.dvd_sub_iff_right (by omega) hqn).mp hd
    have hu := Nat.le_of_dvd hpos hqa
    have he := Nat.mod_eq_zero_of_dvd hqn
    by_cases e : q = 5
    · subst q; omega
    by_cases e' : q = B
    · subst q; omega
    have := hsmall q hq (by omega) e
    omega
  let G := actual n (n-1)
  have hg : Anchored n G := anchored_of_scan (by omega) (actual n) rfl (fun t => by rw [actual])
  have h1 : 1 ∈ G := by
    by_contra h
    obtain ⟨c,_,hc,hbad⟩ := hg.reject 1 (by omega) h
    rw [show c = 0 by omega,Nat.sub_zero] at hbad
    exact hbad (hcop 1 (by omega) (by omega))
  have hshift : ∀ a : ℕ, 1 < a → a < b → Nat.Coprime (n-a) (n-1) →
      ∃ i, a = 1+5^i := by
    intro a hpos hlt hca
    have hp : ∀ q : ℕ, q.Prime → q ∣ a-1 → q = 5 := by
      intro q hq hd
      by_contra hne
      have hu := Nat.le_of_dvd (by omega : 0 < a-1) hd
      have he : 1 ≡ n [MOD q] := by
        change 1%q = n%q
        rw [Nat.mod_eq_of_lt hq.one_lt,hsmall q hq (by omega) hne]
      have hd1 := (Nat.modEq_iff_dvd' (by omega)).mp he
      have hd2 : q ∣ n-a := by
        rw [show n-a = (n-1)-(a-1) by omega]
        exact Nat.dvd_sub hd1 hd
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd2,hd1⟩ hca
    obtain ⟨i,hi⟩ := power_five (a-1) (by omega) hp
    exact ⟨i,by omega⟩
  have hbad : ∀ a : ℕ, a < b → a%5 = b%5 → serves n 1 a := by
    intro a hlt he
    have hpos : 1 < a := by omega
    refine ⟨hpos,fun h => ?_⟩
    obtain ⟨i,hi⟩ := hshift a hpos hlt h
    cases i with
    | zero => simp at hi; omega
    | succ i => rw [pow_succ] at hi; omega
  have hunique : ∀ q : ℕ, q.Prime → q ≤ b → q ∣ n-b → q = 5 := by
    intro q hq hle hd
    have hcon : b%q = n%q := (Nat.modEq_iff_dvd' hbn.le).mpr hd
    have hlt : q < b := by
      by_contra! he
      have := hq.two_le
      have hodd : ¬ 2 ∣ B := fun h => ((Nat.dvd_prime hB).mp h).elim (by decide) (by omega)
      have eq : q = 2*(b/2) := by omega
      have h2 := (Nat.dvd_prime hq).mp (show 2 ∣ q from ⟨b/2,eq⟩)
      omega
    by_contra hne
    by_cases e : q = B
    · subst q; rw [hnB, show b%B = 1 by unfold b; rw [Nat.add_mod_left,Nat.mod_eq_of_lt hB.one_lt]] at hcon; contradiction
    have h1q : 1 ≡ b [MOD q] := by
      change 1%q = b%q
      rw [Nat.mod_eq_of_lt hq.one_lt,hcon,hsmall q hq (by omega) hne]
    have ht : q ∣ B := by simpa [b] using (Nat.modEq_iff_dvd' (by omega)).mp h1q
    exact e (((Nat.dvd_prime hB).mp ht).resolve_left hq.ne_one)
  have hd5 : 5 ∣ n-b := (Nat.modEq_iff_dvd' hbn.le).mp hn5.symm
  have hprop : properAt n b := ⟨5,h5,by omega,hd5⟩
  obtain ⟨hpr,hu,hd⟩ := least_spec hprop
  have hsel : b ∈ G := by
    by_contra h
    obtain ⟨c,hc,hlt,hno⟩ := hg.reject _ hbn h
    obtain ⟨q,hq,hqb,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
    have hdiff : q ∣ b-c := by
      rw [show b-c = (n-c)-(n-b) by omega]
      exact Nat.dvd_sub hqc hqb
    have he := hunique q hq ((Nat.le_of_dvd (by omega : 0 < b-c) hdiff).trans
      (Nat.sub_le _ _)) hqb
    subst q
    obtain ⟨hl1,hnc⟩ := hbad c hlt (by omega)
    exact hnc (hg.pair c hc 1 h1 hl1.ne')
  refine ⟨n,b,G,hg,hn,by omega,hsel,hunique _ hpr hu hd,hunique,?_,h1,?_,?_⟩
  · intro a ha hlt hprop'
    obtain ⟨q,hq,hqa,hqd⟩ := hprop'
    have he : a%q = n%q := (Nat.modEq_iff_dvd' (by omega : a ≤ n)).mpr hqd
    have hpos := hq.two_le
    have hc := hg.pair a ha 1 h1 (by omega)
    by_cases hqB : q = B
    · subst q
      rw [show a = B by omega,Nat.mod_self,hnB] at he
      contradiction
    by_cases hq5 : q = 5
    · subst q
      exact (hbad a hlt (he.trans hn5)).2 hc
    have hm : 1 ≡ n [MOD q] := by
      change 1%q = n%q
      rw [Nat.mod_eq_of_lt hq.one_lt,hsmall q hq (by omega) hq5]
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hqd,(Nat.modEq_iff_dvd' (by omega)).mp hm⟩ hc
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    obtain ⟨hl1,hnc⟩ := hbad (b-t*5) (by omega) (by omega)
    exact ⟨fun h => hnc (hg.pair _ h _ h1 hl1.ne'),hcop _ (by omega) (by omega),hl1,hnc⟩
  · let S := G.filter (fun a => 0 < a ∧ a ≤ b)
    have hm : b ∈ S := mem_filter.mpr ⟨hsel,by omega,le_rfl⟩
    have hm1 : 1 ∈ S.erase b := mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨h1,by omega,by omega⟩⟩
    rw [← sum_erase_add _ (fun a : ℕ => (1:ℝ)/a) hm,
        ← sum_erase_add _ (fun a : ℕ => (1:ℝ)/a) hm1]
    have hs : ∑ a ∈ (S.erase b).erase 1, (1:ℝ)/a ≤ 5/4 := by
      apply shift_mass (b := b)
      intro a ha
      obtain ⟨hne,he⟩ := mem_erase.mp ha
      obtain ⟨hnb,ha'⟩ := mem_erase.mp he
      obtain ⟨hag,hpos,hle⟩ := mem_filter.mp ha'
      exact ⟨by omega,hshift a (by omega) (by omega) (hg.pair a hag 1 h1 hne)⟩
    norm_num at hs ⊢
    linarith
/-- Unbounded harmonic demand on complete rows can coexist with bounded
selected prefix mass, even after discarding every anchor hit. The cutoff
b is inside the low window but may be much smaller than its upper end. -/
theorem unbounded_rejected_mass (M : ℕ) :
    ∃ n b : ℕ, ∃ G : Finset ℕ, Anchored n G ∧ b^4 < n ∧ b ∈ G ∧
      least n b = 5 ∧ (∀ q : ℕ, q.Prime → q ≤ b → q ∣ n-b → q = 5) ∧
      (∀ a ∈ G, a < b → ¬ properAt n a) ∧ 1 ∈ G ∧
      (∀ a ∈ earlierRow b 5, a ∉ G ∧ Nat.Coprime (n-a) n ∧ serves n 1 a) ∧
      (M:ℝ) ≤ (∑ a ∈ earlierRow b 5, (1:ℝ)/a) ∧
      (∑ a ∈ G.filter (fun a => 0 < a ∧ a ≤ b), (1:ℝ)/a) ≤ 9/4 + 1/(b:ℝ) := by
  obtain ⟨n,b,G,hg,hn,hl,hb,hp,hu,hr,h1,hrow,hm⟩ := one_row (2^(10*M))
  refine ⟨n,b,G,hg,hn,hb,hp,hu,hr,h1,hrow,?_,hm⟩
  let T := Ico 1 (2^(10*M)*1)
  let f := fun i : ℕ => b-(b/5+1-i)*5
  have hf : ∀ i ∈ T, f i ∈ earlierRow b 5 := by
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    exact mem_image.mpr ⟨b/5+1-i,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
  have hinj : Set.InjOn f ↑T := by
    intro i hi j hj he
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
    unfold f at he
    omega
  have hsub : T.image f ⊆ earlierRow b 5 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hf i hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  have hlow : ((10*M:ℕ):ℝ)/2 ≤ ∑ i ∈ T, (1:ℝ)/i := harmonic_block 1 (10*M) le_rfl
  have hle : (∑ i ∈ T, (1:ℝ)/i) ≤ 5*∑ i ∈ T, (1:ℝ)/f i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    have hfi := (hrow _ (hf i hi)).2.2.1
    have hpos : (0:ℝ) < f i := by exact_mod_cast (by omega : 0 < f i)
    have hip : (0:ℝ) < i := by exact_mod_cast hi1
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hip hpos,one_mul]
    exact_mod_cast (show f i ≤ 5*i by unfold f; omega)
  push_cast at hlow
  linarith only [hlow,hle]

#print axioms one_row
#print axioms unbounded_rejected_mass



/-! ## Congestion from large divisors of consecutive translates -/

private theorem slice_bound {N H : ℕ} (hn : 2*H ≤ N) (hp : 0 < N)
    {S : Finset ℕ} (hs : S ⊆ range H) :
    N^S.card ≤ (2*H)^H * N^(∏ i ∈ S, (N-i)).primeFactors.card := by
  let A := ∏ i ∈ S, (N-i)
  have ha : 0 < A := by
    have h : (∏ _i ∈ S, (1:ℕ)) ≤ A := by
      apply prod_le_prod
      intro i hi
      have := mem_range.mp (hs hi)
      omega
    simp only [prod_const_one] at h; exact h
  have hdesc : ∀ m, (∏ i ∈ range m, (N-i)) = N.descFactorial m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ,ih,Nat.descFactorial_succ,mul_comm]
  have hd : A ∣ H.factorial * N.choose H := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose,← hdesc]
    exact prod_dvd_prod_of_subset _ _ _ hs
  have hc := Nat.choose_pos (by omega : H ≤ N)
  have hf := Nat.factorial_pos H
  have hfac := (Nat.factorization_le_iff_dvd ha.ne' (Nat.mul_pos hf hc).ne').mpr hd
  rw [Nat.factorization_mul hf.ne' hc.ne'] at hfac
  have hu : A ≤ H.factorial * N^A.primeFactors.card := by
    let T := A.primeFactors ∪ H.factorial.primeFactors
    have hprod : ∏ p ∈ T, p^H.factorial.factorization p = H.factorial := by
      refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hf.ne').symm
      symm
      apply prod_subset (subset_union_right)
      intro p h ht
      have hpr := Nat.prime_of_mem_primeFactors ((mem_union.mp h).resolve_right ht)
      have hnd : ¬p ∣ H.factorial := fun hh => ht (Nat.mem_primeFactors.mpr ⟨hpr,hh,hf.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd,pow_zero]
    calc
      A = ∏ p ∈ A.primeFactors, p^A.factorization p := Nat.prod_primeFactors_pow_factorization ha.ne'
      _ ≤ ∏ p ∈ A.primeFactors, p^H.factorial.factorization p * N := by
        apply prod_le_prod
        intro p h
        have hle := hfac p
        rw [Finsupp.add_apply] at hle
        exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos hle).trans
          (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_factorization_choose_le hp))
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_const]
        apply Nat.mul_le_mul_right
        refine le_trans ?_ hprod.le
        exact prod_le_prod_of_subset_of_one_le subset_union_left
          (fun p h hnot => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors
            ((mem_union.mp h).resolve_left hnot)).pos)
  have hcard := card_le_card hs
  rw [card_range] at hcard
  calc
    _ = ∏ _i ∈ S, N := (prod_const _).symm
    _ ≤ ∏ i ∈ S, 2*(N-i) := by
      apply prod_le_prod
      intro i hi
      have := mem_range.mp (hs hi)
      omega
    _ = 2^S.card * A := by rw [prod_mul_distrib,prod_const]
    _ ≤ 2^H * (H^H * N^A.primeFactors.card) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcard)
        (hu.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow H)))
    _ = _ := by rw [← mul_assoc,← mul_pow]

private theorem prime_cap {k : ℕ} {P : Finset ℕ}
    (h : ∀ p ∈ P, p.Prime ∧ p ≤ 48*k) : P.card ≤ 16*k+2 := by
  let A := (range (8*k)).image (fun i => 6*i+1)
  let B := (range (8*k)).image (fun i => 6*i+5)
  have hs : P ⊆ (A ∪ B) ∪ {2,3} := by
    intro p hp
    obtain ⟨hpr,hl⟩ := h p hp
    rcases hpr.eq_two_or_odd with he|ho
    · simp [he]
    by_cases he : p = 3
    · simp [he]
    have hd : ¬3 ∣ p := fun hh => ((Nat.dvd_prime hpr).mp hh).elim (by decide) (by omega)
    apply mem_union_left
    have hdiv : p/6 ∈ range (8*k) := mem_range.mpr (by omega)
    rcases (show p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 by omega) with hu|hu
    · exact mem_union_left _ (mem_image.mpr ⟨p/6,hdiv,hu.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p/6,hdiv,hu.symm⟩)
  have ha : A.card ≤ 8*k := card_image_le.trans (card_range _).le
  have hb : B.card ≤ 8*k := card_image_le.trans (card_range _).le
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have he : ({2,3} : Finset ℕ).card = 2 := by decide
  have := card_union_le A B
  omega

/-- At least k odd offsets between 6k and 48k have a large prime in
their half-translate. Uniform in N, with no distribution hypothesis. -/
theorem many_large {N k : ℕ} (hk : 0 < k) (hn : (48*k)^12 ≤ N) :
    k ≤ ((Ico (3*k) (24*k)).filter fun i =>
      ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ p ∣ N-i).card := by
  let W := Ico (3*k) (24*k)
  let big := fun i => ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ p ∣ N-i
  let S := W.filter fun i => ¬ big i
  have hsmall : ∀ p ∈ (∏ i ∈ S, (N-i)).primeFactors, p.Prime ∧ p ≤ 48*k := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have aux : ∀ T : Finset ℕ, T ⊆ S → ¬ p ∣ ∏ i ∈ T, (N-i) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact fun _ h => hpr.ne_one (Nat.dvd_one.mp h)
      | @insert i T hi ih =>
        intro hsub h
        rw [prod_insert hi] at h
        rcases hpr.dvd_mul.mp h with hd'|hd'
        · exact (mem_filter.mp (hsub (mem_insert_self i T))).2 ⟨p,hpr,hlt,hd'⟩
        exact ih (fun _ hu => hsub (mem_insert_of_mem hu)) hd'
    exact aux S Subset.rfl hd
  have hN := (Nat.le_self_pow (by decide : 12 ≠ 0) (48*k)).trans hn
  have hu : N^S.card ≤ N^(2*k) * N^(16*k+2) := by
    have hs : S ⊆ range (24*k) := fun _ h =>
      mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
    refine (slice_bound (by omega : 2*(24*k) ≤ N) (by omega) hs).trans (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_right (by omega) (prime_cap hsmall)))
    rw [show 2*(24*k) = 48*k by omega,show 24*k = 12*(2*k) by omega,pow_mul]
    exact Nat.pow_le_pow_left hn _
  rw [← pow_add] at hu
  have he := (Nat.pow_le_pow_iff_right (by omega : 1 < N)).mp hu
  have hsum : (W.filter big).card + S.card = W.card := card_filter_add_card_filter_not big
  have hw : W.card = 21*k := by unfold W; rw [Nat.card_Ico]; omega
  change k ≤ (W.filter big).card
  omega

/-- No row truncation: the scan through n-1 owns every prime below n. -/
theorem full_ownership {n : ℕ} {G : Finset ℕ} (hg : Anchored n G) :
    ∃ b : ℕ → ℕ, ∀ p : ℕ, p.Prime → p < n → b p ∈ G ∧ p ∣ n-b p := by
  have h : ∀ p : ℕ, p.Prime → p < n → ∃ a ∈ G, p ∣ n-a := by
    intro p hp hpn
    have he : n-(n-p) = p := by omega
    by_cases ha : n-p ∈ G
    · exact ⟨n-p,ha,by rw [he]⟩
    obtain ⟨c,hc,_,hbad⟩ := hg.reject _ (by have := hp.pos; omega : n-p < n) ha
    rw [he] at hbad
    exact ⟨c,hc,by_contra fun hnd => hbad (hp.coprime_iff_not_dvd.mpr hnd)⟩
  choose! b hb using h
  exact ⟨b,hb⟩

/-- A large prime in the half-translate gives a later owner and an
anchor-free demand served by the earliest positive offset. -/
theorem later_owner {N i p c : ℕ} {G : Finset ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1)) (hi : 0 < i) (hu : i < N)
    (hp : p.Prime) (hl : 2*i+1 < p) (hd : p ∣ N-i)
    (hc : c ∈ G) (ho : p ∣ 2*N+1-c) :
    2*i+1 < c ∧ 2*i+1 ∈ earlierRow c p ∧
      Nat.Coprime (2*N+1-(2*i+1)) (2*N+1) ∧ serves (2*N+1) 1 (2*i+1) := by
  have h1 : 1 ∈ G := by
    by_contra h
    obtain ⟨x,_,hx,hbad⟩ := hg.reject 1 (by omega) h
    rw [show x = 0 by omega,Nat.sub_zero] at hbad
    exact hbad (Nat.Coprime.symm (hn.coprime_iff_not_dvd.mpr fun hdiv =>
      (Nat.le_of_dvd (by omega : 0 < 2*N+1-1) hdiv).not_gt (by omega)))
  have he : 2*N+1-(2*i+1) = 2*(N-i) := by omega
  have hbad : serves (2*N+1) 1 (2*i+1) := by
    refine ⟨by omega,Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,?_,?_⟩⟩
    · rw [he]; exact dvd_mul_right _ _
    · simp
  have hpa : p ∣ 2*N+1-(2*i+1) := by rw [he]; exact dvd_mul_of_dvd_right hd _
  have hlt : 2*i+1 < c := by
    have := hg.bound c hc
    rcases lt_trichotomy c (2*i+1) with h|h|h
    · have hdiff := Nat.dvd_sub ho hpa
      rw [show 2*N+1-c-(2*N+1-(2*i+1)) = 2*i+1-c by omega] at hdiff
      have := Nat.le_of_dvd (by omega : 0 < 2*i+1-c) hdiff
      omega
    · subst c
      exact (hbad.2 (hg.pair _ hc _ h1 (by omega))).elim
    · exact h
  have hcN := hg.bound c hc
  have hdif := Nat.dvd_sub hpa ho
  rw [show 2*N+1-(2*i+1)-(2*N+1-c) = c-(2*i+1) by omega] at hdif
  obtain ⟨t,ht⟩ := hdif
  rw [mul_comm p t] at ht
  have htpos : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ht; omega)
  refine ⟨hlt,mem_image.mpr ⟨t,mem_Icc.mpr ⟨htpos,
    (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)⟩,by omega⟩,?_,hbad⟩
  exact Nat.Coprime.symm (hn.coprime_iff_not_dvd.mpr fun hdiv =>
    (Nat.le_of_dvd (by omega : 0 < 2*N+1-(2*i+1)) hdiv).not_gt (by omega))

/-- Distinct demands witnessed by primes larger than the band endpoint. -/
def crowded (n k : ℕ) (b : ℕ → ℕ) :=
  (Ico (6*k) (48*k)).filter fun a =>
    Nat.Coprime (n-a) n ∧ serves n 1 a ∧
      ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ p < n ∧ a ∈ earlierRow (b p) p

theorem crowded_card {N k : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hb : ∀ p : ℕ, p.Prime → p < 2*N+1 → b p ∈ G ∧ p ∣ 2*N+1-b p)
    (hk : 0 < k) (hN : (48*k)^12 ≤ N) :
    k ≤ (crowded (2*N+1) k b).card := by
  refine (many_large hk hN).trans (card_le_card_of_injOn (fun i => 2*i+1) ?_ ?_)
  · intro i h
    obtain ⟨hi,p,hp,hl,hd⟩ := mem_filter.mp h
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    have := (Nat.le_self_pow (by decide : 12 ≠ 0) (48*k)).trans hN
    have hu := Nat.le_of_dvd (by omega : 0 < N-i) hd
    have hpn : p < 2*N+1 := by omega
    obtain ⟨hc,ho⟩ := hb p hp hpn
    obtain ⟨_,hr,hcp,hs⟩ := later_owner (i := i) hg hn (by omega) (by omega) hp (by omega) hd hc ho
    change 2*i+1 ∈ crowded (2*N+1) k b
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hcp,hs,p,hp,hl,hpn,hr⟩
  · intro i _ j _ he
    exact (show i = j by dsimp at he; omega)

/-- Congested offsets with at least one witness owned by A*k. -/
def nearby (n k A : ℕ) (b : ℕ → ℕ) := (crowded n k b).filter fun a =>
  ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ p < n ∧ a ∈ earlierRow (b p) p ∧ b p ≤ A*k

def ownerBand (G : Finset ℕ) (k A : ℕ) := G.filter fun c => 6*k < c ∧ c ≤ A*k

private theorem row_dvd {c a p : ℕ} (hp : p.Prime) (h : a ∈ earlierRow c p) :
    a < c ∧ p ∣ c-a := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  have := (Nat.le_div_iff_mul_le hp.pos).mp ht2
  have := Nat.mul_pos ht1 hp.pos
  exact ⟨by omega,by rw [show c-(c-t*p) = t*p by omega]; exact dvd_mul_left _ _⟩

theorem owner_count {n k A C : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored n G)
    (hb : ∀ p : ℕ, p.Prime → p < n → b p ∈ G ∧ p ∣ n-b p)
    (hk : 1 < k) (hn : n ≤ k^C) :
    (nearby n k A b).card ≤ C * (ownerBand G k A).card := by
  let S := nearby n k A b
  have aux : ∀ a ∈ S, ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ (a < b p ∧ p ∣ b p-a) ∧
      p ∣ n-b p ∧ b p ∈ ownerBand G k A := by
    intro a ha
    obtain ⟨h,p,hp,hl,hu,hr,hle⟩ := mem_filter.mp ha
    obtain ⟨hc,hd⟩ := hb p hp hu
    obtain ⟨hlt,hdif⟩ := row_dvd hp hr
    exact ⟨p,hp,hl,⟨hlt,hdif⟩,hd,mem_filter.mpr ⟨hc,
      ((mem_Ico.mp (mem_filter.mp h).1).1.trans_lt hlt),hle⟩⟩
  choose! f hf using aux
  have hinj : Set.InjOn f ↑S := by
    have uniq : ∀ a ∈ S, ∀ d ∈ S, a < d → f a ≠ f d := by
      intro a ha d hd hlt he
      have h1 := (hf a ha).2.2.1.2
      have h2 := (hf d hd).2.2.1.2
      rw [← he] at h2
      have hdc := (hf d hd).2.2.1.1
      rw [← he] at hdc
      have hdiff := Nat.dvd_sub h1 h2
      rw [show b (f a)-a-(b (f a)-d) = d-a by omega] at hdiff
      have hl := Nat.le_of_dvd (by omega : 0 < d-a) hdiff
      have hu := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
      have := (hf a ha).2.1
      omega
    intro a ha d hd he
    rcases lt_trichotomy a d with h|h|h
    · exact (uniq a ha d hd h he).elim
    · exact h
    · exact (uniq d hd a ha h he.symm).elim
  let H := ownerBand G k A
  let M := ∏ c ∈ H, (n-c)
  have hm : 0 < M := by
    have h : (∏ _c ∈ H, (1:ℕ)) ≤ M :=
      prod_le_prod fun _ hc => Nat.sub_pos_of_lt (hg.bound _ (mem_filter.mp hc).1)
    simp only [prod_const_one] at h
    exact h
  have hsub : S.image f ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨hpr,_,_,hd,hc⟩ := hf a ha
    exact Nat.mem_primeFactors.mpr ⟨hpr,hd.trans
      (dvd_prod_of_mem (fun c => n-c) (show b (f a) ∈ H from hc)),hm.ne'⟩
  apply (Nat.pow_le_pow_iff_right hk).mp
  calc
    _ = ∏ _p ∈ S.image f, k := by rw [prod_const,card_image_iff.mpr hinj]
    _ ≤ ∏ p ∈ S.image f, p := by
      apply prod_le_prod
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      have := (hf a ha).2.1
      omega
    _ ≤ M := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := by
      rw [pow_mul,← prod_const]
      exact prod_le_prod fun c _ => (Nat.sub_le n c).trans hn

def remote (n k A : ℕ) (b : ℕ → ℕ) := crowded n k b \ nearby n k A b

def load (T : Finset ℕ) : ℝ := ∑ a ∈ T, (1:ℝ)/a

private theorem load_lb {T : Finset ℕ} {x : ℕ} (h : ∀ a ∈ T, 0 < a ∧ a ≤ x) :
    (T.card:ℝ) ≤ x * load T := by
  unfold load
  rw [mul_sum]
  calc
    _ = ∑ _a ∈ T, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast (h a ha).1 : (0:ℝ) < a),
        one_mul]
      exact_mod_cast (h a ha).2

theorem crowded_load {N k : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hb : ∀ p : ℕ, p.Prime → p < 2*N+1 → b p ∈ G ∧ p ∣ 2*N+1-b p)
    (hk : 0 < k) (hN : (48*k)^12 ≤ N) :
    1 ≤ 48 * load (crowded (2*N+1) k b) := by
  have hc := crowded_card hg hn hb hk hN
  have h := load_lb (T := crowded (2*N+1) k b) (x := 48*k) (by
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp ha).1
    omega)
  push_cast at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : (0:ℝ) < k)
  linarith only [h,show (k:ℝ) ≤ (crowded (2*N+1) k b).card by exact_mod_cast hc]

theorem remote_or_mass {N k A C : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hb : ∀ p : ℕ, p.Prime → p < 2*N+1 → b p ∈ G ∧ p ∣ 2*N+1-b p)
    (hk : 1 < k) (hN : (48*k)^12 ≤ N) (hc : 2*N+1 ≤ k^C) :
    1 ≤ (C:ℝ)*A * load (ownerBand G k A) + 48 * load (remote (2*N+1) k A b) := by
  have hle := crowded_card hg hn hb (by omega : 0 < k) hN
  have ho := owner_count (A := A) hg hb hk hc
  have he : (remote (2*N+1) k A b).card + (nearby (2*N+1) k A b).card =
      (crowded (2*N+1) k b).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hh : (k:ℝ) ≤ (remote (2*N+1) k A b).card + (C:ℝ)*(ownerBand G k A).card := by
    exact_mod_cast (show k ≤ (remote (2*N+1) k A b).card + C*(ownerBand G k A).card by omega)
  have hr := load_lb (T := remote (2*N+1) k A b) (x := 48*k) (by
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp ha).1).1
    omega)
  have hs := load_lb (T := ownerBand G k A) (x := A*k) (by
    intro c hc'
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hc'
    omega)
  push_cast at hr hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg C (α := ℝ))]

/-- The owner is later than R times the rejected offset. Only a fixed
polynomial window of offsets is counted, independently of R. -/
def farLoadSet (n R : ℕ) (b : ℕ → ℕ) :=
  (range n).filter fun a => n ≤ a^49 ∧ a^12 ≤ n ∧ Nat.Coprime (n-a) n ∧
    serves n 1 a ∧ ∃ p : ℕ, p.Prime ∧ a < p ∧ p < n ∧
      a ∈ earlierRow (b p) p ∧ R*a < b p

def oneLoadSet (n : ℕ) (b : ℕ → ℕ) :=
  (range n).filter fun a => n ≤ a^49 ∧ a^12 ≤ n ∧ Nat.Coprime (n-a) n ∧
    serves n 1 a ∧ ∃ p : ℕ, p.Prime ∧ a < p ∧ p < n ∧ a ∈ earlierRow (b p) p

private theorem sum_load_le {m : ℕ} {S : ℕ → Finset ℕ} {T : Finset ℕ}
    (hs : ∀ i < m, S i ⊆ T) (hd : ∀ i < m, ∀ j < m, i < j →
      ∀ a ∈ S i, ∀ c ∈ S j, a < c) :
    (∑ i ∈ range m, load (S i)) ≤ load T := by
  have hdis : (↑(range m) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro a ha hb
    rcases lt_or_gt_of_ne hne with h|h
    · exact (lt_irrefl a) (hd i (mem_range.mp hi) j (mem_range.mp hj) h a ha a hb)
    · exact (lt_irrefl a) (hd j (mem_range.mp hj) i (mem_range.mp hi) h a hb a ha)
  have hsub : (range m).biUnion S ⊆ T := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact hs i (mem_range.mp hi) h
  unfold load
  rw [← sum_biUnion hdis]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Every occupied band is charged to offset one; distant ownership
is forced unless the actual selected mass pays for nearby owners. -/
theorem simultaneous_congestion {N m R : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hb : ∀ p : ℕ, p.Prime → p < 2*N+1 → b p ∈ G ∧ p ∣ 2*N+1-b p)
    (hm : 0 < m)
    (hlo : (48*(R+1))^(24*m) ≤ N)
    (hhi : N < (48*(R+1))^(24*(m+1))) :
    (m:ℝ) ≤ 48 * load (oneLoadSet (2*N+1) b) ∧
    (m:ℝ) ≤ 49*(48*R:ℕ) * load G + 48 * load (farLoadSet (2*N+1) R b) := by
  let B := 48*(R+1)
  let k := fun i : ℕ => B^(m+i)
  have hB : 48 ≤ B := by unfold B; omega
  have hpow : ∀ i < m, 1 < k i ∧ (48*k i)^12 ≤ N ∧ 2*N+1 ≤ (k i)^49 := by
    intro i hi
    have hki : B ≤ k i := Nat.le_self_pow (by omega) _
    have hu : N < (k i)^48 := by
      refine hhi.trans_le ?_
      unfold k
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨by omega,?_,?_⟩
    · refine le_trans ?_ hlo
      calc
        _ ≤ (B*k i)^12 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hB) _
        _ = B^((m+i+1)*12) := by unfold k; rw [pow_mul B (m+i+1),pow_succ B (m+i), mul_comm B]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    · rw [show 49 = 48+1 by rfl,pow_succ]
      have h := Nat.mul_le_mul_left (k i ^ 48) (by omega : 2 ≤ k i)
      omega
  have hgap : ∀ i j : ℕ, i < j → B*k i ≤ k j := by
    intro i j hij
    unfold k
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let S := fun i => crowded (2*N+1) (k i) b
  have hsep : ∀ i j : ℕ, i < j → ∀ a ∈ S i, ∀ c ∈ S j, a < c := by
    intro i j hij a ha c hc
    have hu := (mem_Ico.mp (mem_filter.mp ha).1).2
    have hl := (mem_Ico.mp (mem_filter.mp hc).1).1
    have := (Nat.mul_le_mul_right _ hB).trans (hgap i j hij)
    omega
  have hsub : ∀ i < m, S i ⊆ oneLoadSet (2*N+1) b := by
    intro i hi a ha
    obtain ⟨hl,hc,hs,p,hp,hlt,hu,hr⟩ := mem_filter.mp ha
    obtain ⟨hal,hau⟩ := mem_Ico.mp hl
    obtain ⟨_,hlo',hhi'⟩ := hpow i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      hhi'.trans (Nat.pow_le_pow_left (by omega) _),
      (Nat.pow_le_pow_left hau.le _).trans (hlo'.trans (by omega)),
      hc,hs,p,hp,by omega,hu,hr⟩
  have hrem : ∀ i < m, remote (2*N+1) (k i) (48*R) b ⊆ farLoadSet (2*N+1) R b := by
    intro i hi a ha
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp ha
    obtain ⟨hm',hl,hu,hc,h1,_⟩ := mem_filter.mp (hsub i hi hs)
    obtain ⟨hw,_,_,p,hp,hlt,hpn,hr⟩ := mem_filter.mp hs
    have hlt' := (mem_Ico.mp hw).2
    have hfar : 48*R*k i < b p := lt_of_not_ge fun he =>
      hnot (mem_filter.mpr ⟨hs,p,hp,hlt,hpn,hr,he⟩)
    have he := Nat.mul_le_mul_left R hlt'.le
    rw [← mul_assoc,mul_comm R 48] at he
    exact mem_filter.mpr ⟨hm',hl,hu,hc,h1,p,hp,by omega,hpn,hr,he.trans_lt hfar⟩
  constructor
  · have hs := sum_load_le hsub (fun i _ j _ hij => hsep i j hij)
    have hh : (∑ _i ∈ range m, (1:ℝ)) ≤ ∑ i ∈ range m, 48 * load (S i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hk,hN,_⟩ := hpow i (mem_range.mp hi)
      exact crowded_load hg hn hb (by omega) hN
    rw [← mul_sum] at hh
    simpa using hh.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 48))
  · have hr := sum_load_le hrem (fun i _ j _ hij a ha c hc =>
      hsep i j hij a (mem_sdiff.mp ha).1 c (mem_sdiff.mp hc).1)
    have ho : (∑ i ∈ range m, load (ownerBand G (k i) (48*R))) ≤ load G := by
      apply sum_load_le (fun _ _ => filter_subset _ _)
      intro i _ j _ hij a ha c hc
      have hu := (mem_filter.mp ha).2.2
      have hl := (mem_filter.mp hc).2.1
      have ht := (Nat.mul_le_mul_right (k i) (by unfold B; omega : 48*R ≤ B)).trans (hgap i j hij)
      omega
    have hh := sum_le_sum (s := range m) (fun i hi =>
      remote_or_mass (A := 48*R) hg hn hb (hpow i (mem_range.mp hi)).1
        (hpow i (mem_range.mp hi)).2.1 (hpow i (mem_range.mp hi)).2.2)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using
      hh.trans (add_le_add (mul_le_mul_of_nonneg_left ho (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity)))
private theorem prime_product (x : ℕ) (P : Finset ℕ)
    (h : ∀ p ∈ P, Nat.Prime p ∧ p ≤ x) : (∏ p ∈ P, p) ≤ 2^(4*x) := by
  induction x using Nat.strong_induction_on generalizing P with
  | ind x ih =>
    by_cases hx : x ≤ 1
    · have : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        (h p hp).1.one_lt.not_ge ((h p hp).2.trans hx)
      rw [this,prod_empty]
      exact Nat.one_le_pow _ _ (by decide)
    let y := (x+1)/2
    have hy : y < x := by unfold y; omega
    have hc := Nat.choose_pos hy.le
    have hs : P.filter (fun p => ¬p ≤ y) ⊆ (x.choose y).primeFactors := by
      intro p hp
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      obtain ⟨hp,hx'⟩ := h p hm
      refine Nat.mem_primeFactors.mpr ⟨hp,?_,hc.ne'⟩
      have hd := Nat.dvd_factorial hp.pos hx'
      rw [← Nat.choose_mul_factorial_mul_factorial hy.le] at hd
      rcases hp.dvd_mul.mp hd with h1|h1
      · exact (hp.dvd_mul.mp h1).resolve_right fun he => hl (prime_factorial hp he)
      · have := prime_factorial hp h1
        unfold y at *
        omega
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ y)]
    refine (Nat.mul_le_mul (ih y hy _ (fun p hp =>
      ⟨(h p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
      ((Nat.le_of_dvd hc ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd _))).trans (Nat.choose_le_two_pow _ _))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold y; omega)


theorem nearby_sparse {n k A : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hb : ∀ p : ℕ, p.Prime → p < n → b p ∈ G ∧ p ∣ n-b p)
    (ha : 0 < A) (hpow : 2^(8*A) ≤ k) :
    2*(nearby n k A b).card ≤ k := by
  let S := nearby n k A b
  have aux : ∀ a ∈ S, ∃ p : ℕ, p.Prime ∧ 48*k < p ∧ (a < b p ∧ p ∣ b p-a) ∧
      p ∣ n-b p ∧ b p ∈ ownerBand G k A := by
    intro a ha
    obtain ⟨h,p,hp,hl,hu,hr,hle⟩ := mem_filter.mp ha
    obtain ⟨hc,hd⟩ := hb p hp hu
    obtain ⟨hlt,hdif⟩ := row_dvd hp hr
    exact ⟨p,hp,hl,⟨hlt,hdif⟩,hd,mem_filter.mpr ⟨hc,
      ((mem_Ico.mp (mem_filter.mp h).1).1.trans_lt hlt),hle⟩⟩
  choose! f hf using aux
  have hinj : Set.InjOn f ↑S := by
    have uniq : ∀ a ∈ S, ∀ d ∈ S, a < d → f a ≠ f d := by
      intro a ha d hd hlt he
      have h1 := (hf a ha).2.2.1.2
      have h2 := (hf d hd).2.2.1.2
      rw [← he] at h2
      have hdc := (hf d hd).2.2.1.1
      rw [← he] at hdc
      have hdiff := Nat.dvd_sub h1 h2
      rw [show b (f a)-a-(b (f a)-d) = d-a by omega] at hdiff
      have hl := Nat.le_of_dvd (by omega : 0 < d-a) hdiff
      have hu := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
      have := (hf a ha).2.1
      omega
    intro a ha d hd he
    rcases lt_trichotomy a d with h|h|h
    · exact (uniq a ha d hd h he).elim
    · exact h
    · exact (uniq d hd a ha h he.symm).elim
  have ht : 2^(8*A*S.card) ≤ 2^(4*(A*k)) := by
    calc
      _ ≤ k^S.card := by rw [pow_mul]; exact Nat.pow_le_pow_left hpow _
      _ = ∏ _p ∈ S.image f, k := by rw [prod_const,card_image_iff.mpr hinj]
      _ ≤ ∏ p ∈ S.image f, p := by
        apply prod_le_prod
        intro p hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        have := (hf a ha).2.1
        omega
      _ ≤ _ := by
        apply prime_product
        intro p hp
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
        obtain ⟨hp,_,⟨hl,hd⟩,_,hc⟩ := hf a ha
        exact ⟨hp,(Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd).trans
          ((Nat.sub_le _ _).trans (mem_filter.mp hc).2.2)⟩
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*A by omega)
  change 4*A*(2*S.card) ≤ 4*A*k
  linarith only [h]

theorem remote_congestion {N m B : ℕ} {G : Finset ℕ} {b : ℕ → ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hb : ∀ p : ℕ, p.Prime → p < 2*N+1 → b p ∈ G ∧ p ∣ 2*N+1-b p)
    (hm : 0 < m) (hbig : 2^384 ≤ B)
    (hlo : B^(24*m) ≤ N)
    (hhi : N < B^(24*(m+1))) :
    (m:ℝ) ≤ 96 * load (farLoadSet (2*N+1) m b) := by
  let R := m
  let k := fun i : ℕ => B^(m+i)
  have hB : 48 ≤ B := le_trans (le_trans (by decide : 48 ≤ 2^6) (Nat.pow_le_pow_right (by decide) (by decide))) hbig
  have hpow : ∀ i < m, 1 < k i ∧ (48*k i)^12 ≤ N ∧ 2*N+1 ≤ (k i)^49 := by
    intro i hi
    have hki : B ≤ k i := Nat.le_self_pow (by omega) _
    have hu : N < (k i)^48 := by
      refine hhi.trans_le ?_
      unfold k
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨by omega,?_,?_⟩
    · refine le_trans ?_ hlo
      calc
        _ ≤ (B*k i)^12 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hB) _
        _ = B^((m+i+1)*12) := by unfold k; rw [pow_mul B (m+i+1),pow_succ B (m+i), mul_comm B]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    · rw [show 49 = 48+1 by rfl,pow_succ]
      have h := Nat.mul_le_mul_left (k i ^ 48) (by omega : 2 ≤ k i)
      omega
  have hgap : ∀ i j : ℕ, i < j → B*k i ≤ k j := by
    intro i j hij
    unfold k
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let S := fun i => crowded (2*N+1) (k i) b
  have hsep : ∀ i j : ℕ, i < j → ∀ a ∈ S i, ∀ c ∈ S j, a < c := by
    intro i j hij a ha c hc
    have hu := (mem_Ico.mp (mem_filter.mp ha).1).2
    have hl := (mem_Ico.mp (mem_filter.mp hc).1).1
    have := (Nat.mul_le_mul_right _ hB).trans (hgap i j hij)
    omega
  have hsub : ∀ i < m, S i ⊆ oneLoadSet (2*N+1) b := by
    intro i hi a ha
    obtain ⟨hl,hc,hs,p,hp,hlt,hu,hr⟩ := mem_filter.mp ha
    obtain ⟨hal,hau⟩ := mem_Ico.mp hl
    obtain ⟨_,hlo',hhi'⟩ := hpow i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      hhi'.trans (Nat.pow_le_pow_left (by omega) _),
      (Nat.pow_le_pow_left hau.le _).trans (hlo'.trans (by omega)),
      hc,hs,p,hp,by omega,hu,hr⟩
  have hrem : ∀ i < m, remote (2*N+1) (k i) (48*R) b ⊆ farLoadSet (2*N+1) R b := by
    intro i hi a ha
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp ha
    obtain ⟨hm',hl,hu,hc,h1,_⟩ := mem_filter.mp (hsub i hi hs)
    obtain ⟨hw,_,_,p,hp,hlt,hpn,hr⟩ := mem_filter.mp hs
    have hlt' := (mem_Ico.mp hw).2
    have hfar : 48*R*k i < b p := lt_of_not_ge fun he =>
      hnot (mem_filter.mpr ⟨hs,p,hp,hlt,hpn,hr,he⟩)
    have he := Nat.mul_le_mul_left R hlt'.le
    rw [← mul_assoc,mul_comm R 48] at he
    exact mem_filter.mpr ⟨hm',hl,hu,hc,h1,p,hp,by omega,hpn,hr,he.trans_lt hfar⟩
  have hr := sum_load_le hrem (fun i _ j _ hij a ha c hc =>
    hsep i j hij a (mem_sdiff.mp ha).1 c (mem_sdiff.mp hc).1)
  have hh : (∑ _i ∈ range m, (1:ℝ)) ≤
      ∑ i ∈ range m, 96 * load (remote (2*N+1) (k i) (48*R) b) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hk,hN,_⟩ := hpow i (mem_range.mp hi)
    have hle := crowded_card hg hn hb (by omega : 0 < k i) hN
    have hpk : 2^(8*(48*R)) ≤ k i := by
      rw [show 8*(48*R) = 384*m by unfold R; ring,pow_mul]
      exact (Nat.pow_le_pow_left hbig _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have ho := nearby_sparse hb (by unfold R; omega : 0 < 48*R) hpk
    let T := remote (2*N+1) (k i) (48*R) b
    have he : T.card + (nearby (2*N+1) (k i) (48*R) b).card =
        (crowded (2*N+1) (k i) b).card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hh : (k i:ℝ) ≤ 2*T.card := by exact_mod_cast (show k i ≤ 2*T.card by omega)
    have hl := load_lb (T := T) (x := 48*k i) (by
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp ha).1).1
      omega)
    push_cast at hl
    change 1 ≤ 96 * load T
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k i)
    linarith only [hh,hl]
  rw [← mul_sum] at hh
  simpa using hh.trans (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 96))
private theorem trim_load (C : ℝ) (hc : 0 ≤ C) (T : Finset ℕ)
    (ht : C ≤ load T) : ∃ S ⊆ T, C ≤ load S ∧ load S ≤ C+1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,ht,by simp [load]; linarith⟩
  | @insert a T ha ih =>
    by_cases h : C ≤ load T
    · obtain ⟨S,hs,hl,hu⟩ := ih h
      exact ⟨S,hs.trans (subset_insert _ _),hl,hu⟩
    refine ⟨_,Subset.rfl,ht,?_⟩
    have hu : (1:ℝ)/a ≤ 1 := by
      by_cases hz : a = 0
      · simp [hz]
      have h1 : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      exact div_le_self (by norm_num) h1
    unfold load at *
    rw [sum_insert ha]
    linarith

/-- A single selected blocker and later owners of total reciprocal cost
at most 1/D can jointly witness arbitrarily large rejected mass.
The cost counts even repeated owners with multiplicity. This does not
bound the full selected sum. -/
theorem cheap_congestion {N C B D : ℕ} {G : Finset ℕ}
    (hg : Anchored (2*N+1) G) (hn : Nat.Prime (2*N+1))
    (hc : 0 < C) (hdpos : 0 < D) (hbig : 2^384 ≤ B) (hlo : (B^24)^(96*C*D) ≤ N) :
    1 ∈ G ∧ ∃ (S : Finset ℕ) (w b : ℕ → ℕ),
      (C:ℝ) ≤ load S ∧ (∑ a ∈ S, (1:ℝ)/b (w a)) ≤ 1 / D ∧
      Set.InjOn w ↑S ∧ ∀ a ∈ S,
        a ∉ G ∧ 2*N+1 ≤ a^49 ∧ a^12 ≤ 2*N+1 ∧ Nat.Coprime (2*N+1-a) (2*N+1) ∧
        serves (2*N+1) 1 a ∧ (w a).Prime ∧ a < w a ∧ w a < 2*N+1 ∧
        b (w a) ∈ G ∧ w a ∣ 2*N+1-b (w a) ∧
        a ∈ earlierRow (b (w a)) (w a) ∧ 96*C*D*a < b (w a) := by
  have h1 := one_selected hg hn.one_lt
  obtain ⟨b,hb⟩ := full_ownership hg
  let m := Nat.log (B^24) N
  have hB : 1 < B := lt_of_lt_of_le (one_lt_pow₀ (by decide) (by decide)) hbig
  have hB' : 1 < B^24 := one_lt_pow₀ hB (by decide)
  have hm : 96*C*D ≤ m := Nat.le_log_of_pow_le hB' hlo
  have hmc0 := (Nat.le_mul_of_pos_right (96*C) hdpos).trans hm
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hlo
  have hl := remote_congestion (m := m) hg hn hb (by omega) hbig
    (by rw [pow_mul]; exact Nat.pow_log_le_self _ hN.ne')
    (by rw [pow_mul]; exact Nat.lt_pow_succ_log_self hB' N)
  have hmc : 96*(C:ℝ) ≤ m := by exact_mod_cast hmc0
  obtain ⟨S,hs,hlow,hu⟩ := trim_load C (by positivity) (farLoadSet (2*N+1) m b)
    (by linarith only [hl,hmc])
  have hwit : ∀ a ∈ S, ∃ p : ℕ, p.Prime ∧ a < p ∧ p < 2*N+1 ∧
      a ∈ earlierRow (b p) p ∧ m*a < b p := fun a ha =>
    (mem_filter.mp (hs ha)).2.2.2.2.2
  choose! w hw using hwit
  refine ⟨h1,S,w,b,hlow,?_,?_,?_⟩
  · have hcost : (m:ℝ)*(∑ a ∈ S, (1:ℝ)/b (w a)) ≤ load S := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      obtain ⟨_,_,_,_,hserve,_⟩ := mem_filter.mp (hs ha)
      have ha' := hserve.1
      have hfar := (hw a ha).2.2.2.2
      have hp : 0 < b (w a) := by omega
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hfar.le
    have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
    have hmd : 96*(C:ℝ)*D ≤ m := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hcost.trans hu) (Nat.cast_nonneg D)).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (C:ℝ)+1 ≤ 96*C)
      (Nat.cast_nonneg D)) hmd
  · intro a ha d hd he
    have heq : ∀ z ∈ S, z ≡ b (w z) [MOD w z] := by
      intro z hz
      obtain ⟨hp,_,_,hr,_⟩ := hw z hz
      obtain ⟨hl',hd'⟩ := row_dvd hp hr
      exact (Nat.modEq_iff_dvd' hl'.le).mpr hd'
    have h := heq a ha
    have hlt := (hw a ha).2.1
    rw [he] at h hlt
    exact (h.trans (heq d hd).symm).eq_of_lt_of_lt hlt (hw d hd).2.1
  · intro a ha
    obtain ⟨_,hl',hu',hcop,hserve,_⟩ := mem_filter.mp (hs ha)
    obtain ⟨hp,hlt,hpn,hr,hfar⟩ := hw a ha
    obtain ⟨hg',hd⟩ := hb _ hp hpn
    exact ⟨fun h => hserve.2 (hg.pair _ h _ h1 hserve.1.ne'),hl',hu',hcop,hserve,
      hp,hlt,hpn,hg',hd,hr,(Nat.mul_le_mul_right _ hm).trans_lt hfar⟩

#print axioms many_large
#print axioms full_ownership
#print axioms later_owner
#print axioms crowded_card
#print axioms owner_count
#print axioms crowded_load
#print axioms remote_or_mass
#print axioms simultaneous_congestion
#print axioms nearby_sparse
#print axioms remote_congestion
#print axioms cheap_congestion



/-! ## Whole rows after excluding a common family of selected blockers -/

def freePrefix (P : Finset ℕ) (x : ℕ) :=
  (Icc 1 x).filter fun u => ∀ q ∈ P, ¬ q ∣ u

def density (P : Finset ℕ) : ℝ := ∏ q ∈ P, (1 - (1:ℝ)/q)

private theorem peel {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ P) (x : ℕ) :
    (freePrefix (insert p P) x).card + (freePrefix P (x/p)).card =
      (freePrefix P x).card := by
  have he : (freePrefix P x).filter (fun u => p ∣ u) =
      (freePrefix P (x/p)).image (fun t => t*p) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,t,rfl⟩ := mem_filter.mp hu
      obtain ⟨hl,ha⟩ := mem_filter.mp hu
      obtain ⟨h1,h2⟩ := mem_Icc.mp hl
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,mul_comm _ _⟩
      · by_contra! he
        simp [show t = 0 by omega] at h1
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      · exact fun q hq hd => ha q hq (dvd_mul_of_dvd_right hd _)
    · intro hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      obtain ⟨hl,ha⟩ := mem_filter.mp ht
      obtain ⟨h1,h2⟩ := mem_Icc.mp hl
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos h1 hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp h2⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq hd
      have he := ((hP q hq).dvd_mul.mp hd).resolve_left (ha q hq)
      exact hn (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp he) ▸ hq)
  have hf : freePrefix (insert p P) x = (freePrefix P x).filter (fun u => ¬ p ∣ u) := by
    ext u
    simp [freePrefix,and_assoc,and_left_comm,and_comm]
  have hi : Set.InjOn (fun t => t*p) ↑(freePrefix P (x/p)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h
  rw [hf,← card_image_iff.mpr hi,← he,add_comm,card_filter_add_card_filter_not]

theorem prefix_error {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) :
    0 ≤ density P ∧ density P ≤ 1 ∧ ∀ x : ℕ,
    |((freePrefix P x).card:ℝ) - x*density P| ≤ 3^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [density,freePrefix,Nat.card_Icc]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hs := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨h0,h1,he⟩ := ih hs
    have hpr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hf : 0 ≤ 1 - (1:ℝ)/p :=
      sub_nonneg.mpr (div_le_self (by norm_num) hpr.le)
    have hd : density (insert p P) = (1 - (1:ℝ)/p)*density P := by
      unfold density
      rw [prod_insert hn]
    rw [hd,card_insert_of_notMem hn]
    refine ⟨mul_nonneg hf h0,(mul_le_of_le_one_left h0 (by simp)).trans h1,?_⟩
    intro x
    have eq : ((freePrefix (insert p P) x).card:ℝ) + (freePrefix P (x/p)).card =
        (freePrefix P x).card := by exact_mod_cast peel hs hp hn x
    have hl : (↑(x/p):ℝ) ≤ x/(p:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self x p
    have hu : (x:ℝ)/p < ↑(x/p)+1 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ x hp.pos
    have hh : 0 ≤ ((x:ℝ)/p-↑(x/p))*density P := mul_nonneg (sub_nonneg.mpr hl) h0
    have hu' := (mul_le_of_le_one_left h0 (by linarith : (x:ℝ)/p-↑(x/p) ≤ 1)).trans h1
    have hpow : (1:ℝ) ≤ 3^P.card := one_le_pow₀ (by norm_num)
    rw [pow_succ,show (x:ℝ)*((1-1/(p:ℝ))*density P) =
      x*density P - x/(p:ℝ)*density P by ring]
    obtain ⟨ha,hb⟩ := abs_le.mp (he x)
    obtain ⟨hc,hd'⟩ := abs_le.mp (he (x/p))
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hc,hd',eq,hh,hu',hpow]

theorem density_floor {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) :
    1 ≤ ((P.card:ℝ)+1)*density P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h|h
    · simp [h,density]
    let p := P.max' h
    have hp : p ∈ P := max'_mem _ _
    have hsub : P ⊆ Icc 2 p := fun q hq =>
      mem_Icc.mpr ⟨(hP q hq).two_le,le_max' _ _ hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hp' := (hP p hp).two_le
    have hl : (P.card:ℝ)+1 ≤ p := by exact_mod_cast (show P.card+1 ≤ p by omega)
    have hi := ih (P.erase p) (erase_ssubset hp) (fun q hq => hP q (mem_erase.mp hq).2)
    have hd : density P = (1-1/(p:ℝ))*density (P.erase p) := by
      unfold density
      exact (mul_prod_erase _ _ hp).symm
    have he : ((P.erase p).card:ℝ)+1 = P.card := by
      exact_mod_cast card_erase_add_one hp
    rw [he] at hi
    rw [hd,← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right ?_
      (prefix_error (P := P.erase p) (fun q hq => hP q (mem_erase.mp hq).2)).1)
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith only [(div_le_one (by positivity : (0:ℝ) < p)).mpr hl]

def freeWindow (P : Finset ℕ) (x y : ℕ) := freePrefix P y \ freePrefix P x

theorem window_sieve {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {x y : ℕ} (hxy : x ≤ y) :
    (↑(y-x):ℝ) ≤ ((P.card:ℝ)+1)*((freeWindow P x y).card + 2*3^P.card : ℝ) := by
  have hs : freePrefix P x ⊆ freePrefix P y := by
    intro u hu
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hxy⟩,h'⟩
  have he : ((freeWindow P x y).card:ℝ)+(freePrefix P x).card = (freePrefix P y).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hs
  have hi := (prefix_error hP).2.2
  calc
    _ ≤ ((P.card:ℝ)+1)*density P*↑(y-x) := le_mul_of_one_le_left (by positivity) (density_floor hP)
    _ ≤ _ := by
      rw [mul_assoc,Nat.cast_sub hxy]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [he,(abs_le.mp (hi x)).2,(abs_le.mp (hi y)).1]

def blockerPrimes (n : ℕ) (H : Finset ℕ) := H.biUnion fun c => (n-c).primeFactors

def escaped (n : ℕ) (H : Finset ℕ) (b p : ℕ) :=
  (earlierRow b p).filter fun a => ∀ c ∈ H, ¬ serves n c a

def strip (n : ℕ) (H : Finset ℕ) (b p k : ℕ) :=
  (escaped n H b p).filter fun a => k*p ≤ a ∧ a < 2*k*p

private theorem strip_source {n b p k : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2*k*p ≤ b) :
    ∃ x y : ℕ, y-x = k ∧ (freeWindow (blockerPrimes n H) x y).card ≤
      (strip n H b p k).card := by
  let P := blockerPrimes n H
  let y := n/p-k
  let x := n/p-2*k

  have hn : 2*k ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have he : y-x = k := by unfold x y; omega
  have hmul := Nat.div_mul_le_self n p
  have hrem := Nat.lt_div_mul_add (a := n) hp
  let S := freeWindow P x y
  have hu : ∀ u ∈ S, x < u ∧ u ≤ y ∧ u*p ≤ n := by
    intro u h
    obtain ⟨hm,hn'⟩ := mem_sdiff.mp h
    obtain ⟨hl,hf⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    exact ⟨lt_of_not_ge fun hle => hn' (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hle⟩,hf⟩),
      h2,(Nat.mul_le_mul_right p (h2.trans (Nat.sub_le _ _))).trans hmul⟩
  have hcard : S.card ≤ (strip n H b p k).card := by
    apply card_le_card_of_injOn (fun u => n-u*p)
    · intro u h
      obtain ⟨h1,h2,h3⟩ := hu u h
      change n-u*p ∈ strip n H b p k
      have h4 := Nat.mul_le_mul_right p (show u+k ≤ n/p by unfold y at h2; omega)
      have h5 := Nat.mul_le_mul_right p (show n/p+1 ≤ u+2*k by unfold x at h1; omega)
      rw [add_mul] at h4
      rw [add_mul,add_mul,one_mul] at h5
      have ha : n-u*p < b := by omega
      have heq : n-(n-u*p) = u*p := by omega
      have hdiff := Nat.dvd_sub (dvd_mul_left p u) hd
      rw [show u*p-(n-b) = b-(n-u*p) by omega] at hdiff
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,by omega,by omega⟩
      · obtain ⟨t,ht⟩ := hdiff
        rw [mul_comm p t] at ht
        have ht' : 0 < t := by
          by_contra! hzero
          simp [show t = 0 by omega] at ht
          omega
        exact mem_image.mpr ⟨t,mem_Icc.mpr ⟨ht',(Nat.le_div_iff_mul_le hp).mpr
          (by omega)⟩,by omega⟩
      · intro c hc hbad
        obtain ⟨hca,hno⟩ := hbad
        change c < n-u*p at hca
        rw [heq] at hno
        obtain ⟨q,hq,hqu,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
        have hm : q ∈ P := mem_biUnion.mpr ⟨c,hc,Nat.mem_primeFactors.mpr
          ⟨hq,hqc,by omega⟩⟩
        rcases hq.dvd_mul.mp hqu with hq'|hq'
        · exact (mem_filter.mp (mem_sdiff.mp h).1).2 q hm hq'
        · have hsel := hown.resolve_left (fun he => hq.one_lt.ne' (Nat.dvd_one.mp (he ▸ hq' : q ∣ 1)))
          exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq'.trans hd,hqc⟩)
              (hg.pair b hsel c (hh hc) (by omega))
    · intro u h v h' huv
      have := (hu u h).2.2
      have := (hu v h').2.2
      exact Nat.eq_of_mul_eq_mul_right hp (by dsimp at huv; omega)
  exact ⟨x,y,he,hcard⟩

/-- The unit step with b=n models the full scan. Otherwise b owns the step. -/
theorem strip_count {n b p k : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2*k*p ≤ b) :
    let r := (blockerPrimes n H).card
    k ≤ (r+1)*((strip n H b p k).card + 2*3^r) := by
  obtain ⟨x,y,he,hs⟩ := strip_source hg hh hb hp hd hown hk
  have hP : ∀ q ∈ blockerPrimes n H, Nat.Prime q := by
    intro q hq
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hq
    exact (Nat.mem_primeFactors.mp hc).1
  by_cases h : k = 0
  · simp [h]
  have hw := window_sieve hP (show x ≤ y by omega)
  rw [he] at hw
  let P := blockerPrimes n H
  have ht : k ≤ (P.card+1)*((freeWindow P x y).card+2*3^P.card) := by exact_mod_cast hw
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _))

theorem strip_load {n b p k : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2*k*p ≤ b)
    (hl : 4*((blockerPrimes n H).card+1)*3^(blockerPrimes n H).card ≤ k) :
    1 ≤ 4*((blockerPrimes n H).card+1:ℝ)*p*load (strip n H b p k) := by
  let r := (blockerPrimes n H).card
  let S := strip n H b p k
  have h := strip_count hg hh hb hp hd hown hk
  change k ≤ (r+1)*(S.card+2*3^r) at h
  change 4*(r+1)*3^r ≤ k at hl
  have hc : (k:ℝ) ≤ 2*(r+1:ℝ)*S.card := by
    exact_mod_cast (show k ≤ 2*(r+1)*S.card by linarith only [h,hl])
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hl
  have hm := load_lb (T := S) (x := 2*k*p) (by
    intro a ha
    obtain ⟨_,h1,h2⟩ := mem_filter.mp ha
    exact ⟨(Nat.mul_pos hkp hp).trans_le h1,h2.le⟩)
  push_cast at hm
  change 1 ≤ 4*(r+1:ℝ)*p*load S
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  linarith only [hc,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2*(r+1:ℝ))]

def highEscape (n : ℕ) (H : Finset ℕ) (b p m : ℕ) :=
  (escaped n H b p).filter fun a => 2^(4*m)*p ≤ a ∧ a < 2^(5*m)*p

theorem row_escape_load {n b p m : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2^(5*m)*p ≤ b) (hr : (blockerPrimes n H).card < m) :
    (m:ℝ) ≤ 4*((blockerPrimes n H).card+1:ℝ)*p*load (highEscape n H b p m) := by
  let r := (blockerPrimes n H).card
  let k := fun i : ℕ => 2^(4*m+i)
  have hu : ∀ i < m, 2*k i*p ≤ 2^(5*m)*p := by
    intro i hi
    apply Nat.mul_le_mul_right
    unfold k
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : ∀ i, 4*(r+1)*3^r ≤ k i := by
    intro i
    change r < m at hr
    calc
      _ ≤ 4*2^r*4^r := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide)))
        (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(2+r+2*r) := by rw [pow_add,pow_add,pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let S := fun i => strip n H b p (k i)
  have hsub : ∀ i < m, S i ⊆ highEscape n H b p m := by
    intro i hi a ha
    obtain ⟨he,h1,h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨he,(Nat.mul_le_mul_right p (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_add_right (4*m) i))).trans h1,h2.trans_le (hu i hi)⟩
  have hs := sum_load_le hsub (by
    intro i _ j _ hij a ha c hc
    have he : 2*k i ≤ k j := by
      unfold k
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (mem_filter.mp ha).2.2.trans_le
      ((Nat.mul_le_mul_right p he).trans (mem_filter.mp hc).2.1))
  have ha := sum_le_sum (s := range m) (fun i hi =>
    strip_load hg hh hb hp hd hown ((hu i (mem_range.mp hi)).trans hk) (hl i))
  rw [← mul_sum] at ha
  simpa using ha.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Count the large prime factors of a common blocker pool just once. -/
theorem pool_size {n m L t : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hL : 0 < L) (hn : n ≤ 2^(L*m))
    (hm : 2*t*(2^(2*t*L*H.card)+1) ≤ m) :
    t*((blockerPrimes n H).card+1) ≤ m := by
  let D := 2*t*L*H.card
  let P := blockerPrimes n H
  let T := P.filter fun q => 2^D ≤ q
  have hs : P.card ≤ 2^D + T.card := by
    have h : P ⊆ range (2^D) ∪ T := by
      intro q hq
      by_cases he : 2^D ≤ q
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,he⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    simpa only [card_range] using (card_le_card h).trans (card_union_le _ _)
  let M := ∏ c ∈ H, (n-c)
  have hM : 0 < M := by
    have h : (∏ _c ∈ H, (1:ℕ)) ≤ M := prod_le_prod fun _ hc => Nat.sub_pos_of_lt (hg.bound _ (hh hc))
    simp only [prod_const_one] at h
    exact h
  have hsub : T ⊆ M.primeFactors := by
    intro q hq
    obtain ⟨c,hc,hq'⟩ := mem_biUnion.mp (mem_filter.mp hq).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq'
    exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (dvd_prod_of_mem (fun c => n-c) hc),hM.ne'⟩
  have he : D*T.card ≤ L*m*H.card := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _q ∈ T, 2^D := by rw [prod_const,pow_mul]
      _ ≤ ∏ q ∈ T, q := prod_le_prod fun _ hq => (mem_filter.mp hq).2
      _ ≤ M := Nat.le_of_dvd hM ((prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
        (Nat.prod_primeFactors_dvd _))
      _ ≤ _ := by
        rw [pow_mul _ (L*m),← prod_const]
        exact prod_le_prod fun c _ => (Nat.sub_le n c).trans hn
  have hu : 2*t*T.card ≤ m := by
    by_cases hh' : H = ∅
    · simp [T,P,blockerPrimes,hh']
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hL (card_pos.mpr (nonempty_iff_ne_empty.mpr hh')))
    unfold D at he
    linarith only [he]
  change 2*t*(2^D+1) ≤ m at hm
  change t*(P.card+1) ≤ m
  linarith only [hm,hu,Nat.mul_le_mul_left t hs]

/-- All rows can use the same exceptional family H. -/
theorem polynomial_row {n b p m L C : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2^(5*m)*p ≤ b) (hL : 0 < L) (hn : n ≤ 2^(L*m)) (hc : 0 < C)
    (hm : 8*C*(2^(8*C*L*H.card)+1) ≤ m) :
    (C:ℝ)/p ≤ load (highEscape n H b p m) := by
  have hs := pool_size (t := 4*C) hg hh hL hn (by rw [← mul_assoc,show 2*4 = 8 by rfl]; exact hm)
  let r := (blockerPrimes n H).card
  have hr : r < m := lt_of_lt_of_le (by
    change r < 4*C*(r+1)
    exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega))) hs
  have hl := row_escape_load hg hh hb hp hd hown hk hr
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4*(r+1:ℝ))
  have he : 4*(C:ℝ)*(r+1:ℝ) ≤ m := by exact_mod_cast hs
  change (m:ℝ) ≤ 4*(r+1:ℝ)*p*load (highEscape n H b p m) at hl
  linarith only [he,hl]

def jointEscape (n m : ℕ) (H P : Finset ℕ) (b : ℕ → ℕ) :=
  P.biUnion fun p => highEscape n H (b p) p m

theorem joint_rejection {n m : ℕ} {G H P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    {a : ℕ} (ha : a ∈ jointEscape n m H P b) :
    a ∉ G ∧ ∃ c ∈ G \ H, serves n c a := by
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp ha
  obtain ⟨hr,havoid⟩ := mem_filter.mp (mem_filter.mp he).1
  obtain ⟨_,hs,_⟩ := hb p hp
  obtain ⟨hno,_⟩ := row_collision hg hb
    (mem_biUnion.mpr ⟨p,hp,hr⟩ : a ∈ P.biUnion (fun p => earlierRow (b p) p))
  have hlt' := (row_dvd (hb p hp).1 hr).1
  obtain ⟨d,hd,hda,hbad⟩ := hg.reject _ (hlt'.trans (hg.bound _ hs)) hno
  exact ⟨hno,d,mem_sdiff.mpr ⟨hd,fun h => havoid d h ⟨hda,hbad⟩⟩,hda,hbad⟩

private theorem union_bound_of_rows {n m L C : ℕ} {G H P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (hsize : ∀ p ∈ P, 2^m ≤ p ∧ 2^(5*m)*p ≤ b p)
    (hn : n ≤ 2^(L*m)) (hmp : 0 < m)
    (hrow : ∀ p ∈ P, (C:ℝ)/p ≤ load (highEscape n H (b p) p m)) :
    (C:ℝ)*load P ≤ L * load (jointEscape n m H P b) := by
  let S := fun p => highEscape n H (b p) p m
  let U := jointEscape n m H P b
  have hover : ∀ a ∈ U, (P.filter fun p => a ∈ S p).card ≤ L := by
    intro a ha
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp ha
    have hr := (mem_filter.mp (mem_filter.mp he).1).1
    have hlt := (row_dvd (hb p hp).1 hr).1.trans (hg.bound _ (hb p hp).2.1)
    obtain ⟨_,_,_,_,q,hq,_,hd⟩ := row_collision hg hb
      (mem_biUnion.mpr ⟨p,hp,hr⟩ : a ∈ P.biUnion (fun p => earlierRow (b p) p))
    let T := P.filter fun p => a ∈ earlierRow (b p) p
    have ht : P.filter (fun p => a ∈ S p) ⊆ T := by
      intro v hv
      obtain ⟨hv,h⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hv,(mem_filter.mp (mem_filter.mp h).1).1⟩
    refine (card_le_card ht).trans ?_
    apply Nat.le_of_mul_le_mul_left _ hmp
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _v ∈ T, 2^m := by rw [pow_mul,prod_const]
      _ ≤ ∏ v ∈ T, v := prod_le_prod fun v hv => (hsize v (mem_filter.mp hv).1).1
      _ ≤ n-a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((dvd_mul_left _ q).trans hd)
      _ ≤ _ := by rw [mul_comm m L]; exact (Nat.sub_le _ _).trans hn
  calc
    _ = ∑ p ∈ P, (C:ℝ)/p := by unfold load; rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ ∑ p ∈ P, load (S p) := by
      exact sum_le_sum hrow
    _ = ∑ p ∈ P, ∑ a ∈ U, if a ∈ S p then (1:ℝ)/a else 0 := by
      apply sum_congr rfl
      intro p hp
      have he : U.filter (fun a => a ∈ S p) = S p := by
        ext a
        rw [mem_filter]
        exact and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨p,hp,h⟩)
      rw [← sum_filter,he]
      rfl
    _ ≤ _ := by
      rw [sum_comm]
      unfold load
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hover a ha) (by positivity)

/-- Distinct rejected offsets, with multiplicity bounded by the endpoint exponent. -/
theorem joint_load {n m L C : ℕ} {G H P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (hsize : ∀ p ∈ P, 2^m ≤ p ∧ 2^(5*m)*p ≤ b p)
    (hL : 0 < L) (hn : n ≤ 2^(L*m)) (hc : 0 < C)
    (hm : 8*C*(2^(8*C*L*H.card)+1) ≤ m) :
    (C:ℝ)*load P ≤ L * load (jointEscape n m H P b) := by
  apply union_bound_of_rows hg hb hsize hn (lt_of_lt_of_le (by positivity) hm)
  intro p hp
  obtain ⟨hp',hs,hd⟩ := hb p hp
  exact polynomial_row hg hh (hg.bound _ hs).le hp'.pos hd (.inr hs) (hsize p hp).2 hL hn hc hm

/-- Fix any single assignment of a serving blocker to each distinct
rejected offset. A shared offset may be charged only once. -/
def overloaded (U G : Finset ℕ) (f : ℕ → ℕ) (D : ℝ) :=
  G.filter fun c => 0 < c ∧ D < c * load (U.filter fun a => f a = c)

private theorem assigned_cost {U V G : Finset ℕ} {f : ℕ → ℕ} {D : ℝ} (hd : 0 ≤ D)
    (hv : V ⊆ U)
    (hf : ∀ a ∈ V, f a ∈ G ∧ f a ∉ insert 0 (overloaded U G f D)) :
    load V ≤ D * load G := by
  calc
    _ = ∑ a ∈ V, ∑ c ∈ G, if f a = c then (1:ℝ)/a else 0 := by
      apply sum_congr rfl
      intro a ha
      simp [(hf a ha).1]
    _ ≤ _ := by
      rw [sum_comm]
      unfold load
      rw [mul_sum]
      apply sum_le_sum
      intro c hc
      rw [← sum_filter]
      by_cases h : c ∈ insert 0 (overloaded U G f D)
      · have he : V.filter (fun a => f a = c) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨haV,rfl⟩ := mem_filter.mp ha
          exact (hf a haV).2 h
        rw [he,sum_empty]
        positivity
      have hp : 0 < c := Nat.pos_of_ne_zero (fun he => h (mem_insert.mpr (.inl he)))
      have hl : (c:ℝ)*load (U.filter fun a => f a = c) ≤ D :=
        le_of_not_gt fun h' => h (mem_insert_of_mem (mem_filter.mpr ⟨hc,hp,h'⟩))
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter (fun a => f a = c) hv) (fun _ _ _ => by positivity)) ?_
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact hl

theorem whole_row_dichotomy {n m L C K : ℕ} {G P : Finset ℕ} {b f : ℕ → ℕ}
    {D : ℝ} (hg : Anchored n G)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (hsize : ∀ p ∈ P, 2^m ≤ p ∧ 2^(5*m)*p ≤ b p)
    (hL : 0 < L) (hn : n ≤ 2^(L*m)) (hc : 0 < C) (hd : 0 ≤ D)
    (hm : 8*C*(2^(8*C*L*(K+1))+1) ≤ m)
    (hf : ∀ a ∈ jointEscape n m ∅ P b, f a ∈ G ∧ serves n (f a) a) :
    (C:ℝ)*load P ≤ L*D*load G ∨ K < (overloaded (jointEscape n m ∅ P b) G f D).card := by
  let U := jointEscape n m ∅ P b
  let H := insert 0 (overloaded U G f D)
  let V := jointEscape n m H P b
  apply or_iff_not_imp_right.mpr
  intro h
  have hcard : H.card ≤ K+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (le_of_not_gt h) _)
  have hh : H ⊆ G := insert_subset hg.zero (filter_subset _ _)
  have hv : V ⊆ U := by
    intro a ha
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp ha
    obtain ⟨he,hl⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,by simp⟩,hl⟩⟩
  have hcost := assigned_cost (f := f) (G := G) hd hv (by
    intro a ha
    obtain ⟨hc',hs⟩ := hf a (hv ha)
    obtain ⟨p,_,he⟩ := mem_biUnion.mp ha
    exact ⟨hc',fun h' => (mem_filter.mp (mem_filter.mp he).1).2 _ h' hs⟩)
  have hm' : 8*C*(2^(8*C*L*H.card)+1) ≤ m :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ hcard)) _)) hm
  rw [mul_assoc (L:ℝ)]
  exact (joint_load hg hh hb hsize hL hn hc hm').trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))

def rejectedWindow (m : ℕ) (G : Finset ℕ) :=
  Ico (2^(4*m)) (2^(5*m)) \ G

theorem scan_assignment {n m : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hk : 2^(5*m) ≤ n) :
    ∃ f : ℕ → ℕ, ∀ a ∈ rejectedWindow m G, f a ∈ G ∧ serves n (f a) a := by
  have h : ∀ a ∈ rejectedWindow m G, ∃ c ∈ G, serves n c a := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    exact hg.reject _ ((mem_Ico.mp ha).2.trans_le hk) hn
  choose! f hf using h
  exact ⟨f,hf⟩

/-- No row-length hypothesis. Either the selected mass is large, or
every single assignment has more than K overloaded positive blockers. -/
theorem scan_overload {n m L C K : ℕ} {G : Finset ℕ} {f : ℕ → ℕ}
    {D : ℝ} (hg : Anchored n G) (hk : 2^(5*m) ≤ n)
    (hL : 0 < L) (hn : n ≤ 2^(L*m)) (hc : 0 < C) (hd : 0 ≤ D)
    (hm : 8*C*(2^(8*C*L*(K+1))+1) ≤ m)
    (hf : ∀ a ∈ rejectedWindow m G, f a ∈ G ∧ serves n (f a) a) :
    (C:ℝ) ≤ (1+D)*load G ∨ K < (overloaded (rejectedWindow m G) G f D).card := by
  let U := rejectedWindow m G
  let H := insert 0 (overloaded U G f D)
  let V := highEscape n H n 1 m
  apply or_iff_not_imp_right.mpr
  intro h
  have hcard : H.card ≤ K+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (le_of_not_gt h) _)
  have hh : H ⊆ G := insert_subset hg.zero (filter_subset _ _)
  have hv : V \ G ⊆ U := by
    intro a ha
    obtain ⟨ha,hno⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_Ico.mpr (by simpa using (mem_filter.mp ha).2),hno⟩
  have hcost := assigned_cost (f := f) (G := G) hd hv (by
    intro a ha
    obtain ⟨hc',hs⟩ := hf a (hv ha)
    exact ⟨hc',fun h' => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2 _ h' hs⟩)
  have hm' : 8*C*(2^(8*C*L*H.card)+1) ≤ m :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ hcard)) _)) hm
  have he : (C:ℝ) ≤ load V := by
    simpa [V] using polynomial_row (p := 1) hg hh (le_refl n) (by decide) (one_dvd _)
      (.inl rfl) (by simpa) hL hn hc hm'
  have hu : V ⊆ G ∪ (V \ G) := by
    intro a ha
    by_cases h : a ∈ G
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
  have hl : load V ≤ load G + load (V \ G) := by
    unfold load
    rw [← sum_union (by exact disjoint_sdiff_self_right)]
    exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
  linarith only [he,hl,hcost]

/-- At every sufficiently large endpoint the entire rejection window
lies below the fourth root and above the tenth root. -/
theorem pointwise_overload {n C K : ℕ} {G : Finset ℕ} {D : ℝ}
    (hg : Anchored n G) (hc : 0 < C) (hd : 0 ≤ D)
    (hn : 2^(20*(8*C*(2^(8*C*40*(K+1))+1))) ≤ n)
    (hsmall : (1+D)*load G < C) :
    ∃ m : ℕ, (∀ a ∈ rejectedWindow m G, n ≤ a^10 ∧ a^4 < n) ∧
      (∃ f : ℕ → ℕ, ∀ a ∈ rejectedWindow m G, f a ∈ G ∧ serves n (f a) a) ∧
      ∀ f : ℕ → ℕ, (∀ a ∈ rejectedWindow m G, f a ∈ G ∧ serves n (f a) a) →
        K < (overloaded (rejectedWindow m G) G f D).card := by
  let m := Nat.log 2 n / 20
  have hm : 8*C*(2^(8*C*40*(K+1))+1) ≤ m := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    unfold m
    omega
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hl : 2^(20*m) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold m; omega))
      (Nat.pow_log_le_self _ (hg.bound _ hg.zero).ne')
  have hu : n ≤ 2^(40*m) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold m at *
    omega
  have hk := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*m ≤ 20*m by omega)) hl
  refine ⟨m,?_,scan_assignment hg hk,fun f hf =>
    (scan_overload hg hk (by decide : 0 < 40) hu hc hd hm hf).resolve_left hsmall.not_ge⟩
  intro a ha
  obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp ha).1
  constructor
  · refine hu.trans ?_
    rw [show 40*m = 4*m*10 by ring,pow_mul]
    exact Nat.pow_le_pow_left h1 _
  · refine lt_of_lt_of_le ?_ hl
    rw [show 20*m = 5*m*4 by ring,pow_mul]
    exact Nat.pow_lt_pow_left h2 (by decide)


#print axioms prefix_error
#print axioms density_floor
#print axioms window_sieve
#print axioms strip_count
#print axioms strip_load
#print axioms row_escape_load
#print axioms pool_size
#print axioms polynomial_row
#print axioms joint_rejection
#print axioms joint_load
#print axioms whole_row_dichotomy
#print axioms scan_assignment
#print axioms scan_overload
#print axioms pointwise_overload



/-! ## Truncating the whole-row sieve by depth -/
/-- Factor contributed by the discarded branches when doubling the
weight at each recursion step. -/
def tilt (P : Finset ℕ) : ℝ := ∏ q ∈ P, (1 + (2:ℝ)/q)

theorem tilt_bounds {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) :
    1 ≤ tilt P ∧ tilt P ≤ (P.card+1:ℝ)^2 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h|h
    · simp [h,tilt]
    let p := P.max' h
    have hp : p ∈ P := max'_mem _ _
    have hsub : P ⊆ Icc 2 p := fun q hq =>
      mem_Icc.mpr ⟨(hP q hq).two_le,le_max' _ _ hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hp' := (hP p hp).two_le
    have hl : (P.card:ℝ)+1 ≤ p := by exact_mod_cast (show P.card+1 ≤ p by omega)
    obtain ⟨h1,h2⟩ := ih (P.erase p) (erase_ssubset hp) (fun q hq => hP q (mem_erase.mp hq).2)
    have hd : tilt P = (1+2/(p:ℝ))*tilt (P.erase p) := by
      unfold tilt
      exact (mul_prod_erase _ _ hp).symm
    have he : ((P.erase p).card:ℝ)+1 = P.card := by exact_mod_cast card_erase_add_one hp
    rw [he] at h2
    rw [hd]
    refine ⟨h1.trans (le_mul_of_one_le_left (by linarith) (by simp; positivity)),?_⟩
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 1+2/p)).trans ?_
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have hle : (2:ℝ)*P.card^2/p ≤ 2*P.card := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

private theorem window_diff (P : Finset ℕ) {x y : ℕ} (hxy : x ≤ y) :
    ((freeWindow P x y).card:ℝ)+(freePrefix P x).card = (freePrefix P y).card := by
  have hs : freePrefix P x ⊆ freePrefix P y := by
    intro u hu
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hxy⟩,h'⟩
  exact_mod_cast card_sdiff_add_card_eq_card hs

private theorem spare {B r d : ℕ} (hb : 8*(r+1) ≤ B) :
    2*(r+1:ℝ)*B^(d+2)+2*(r+1:ℝ)^2+2^(d+1) ≤ (B:ℝ)^(d+1+2) := by
  have h : 8*(r+1:ℝ) ≤ B := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ B := by linarith
  have h2 : (r+1:ℝ)^2 ≤ (B:ℝ)^(d+2) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (r+1:ℝ) ≤ B) 2).trans
      (pow_le_pow_right₀ h1 (by omega))
  have h3 : (2:ℝ)^(d+1) ≤ (B:ℝ)^(d+2) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ B) _).trans
      (pow_le_pow_right₀ h1 (by omega))
  rw [show d+1+2=d+2+1 by omega,pow_succ _ (d+2)]
  linarith only [h2,h3,mul_le_mul_of_nonneg_right
    (by linarith : 2*(r+1:ℝ)+3 ≤ B) (by positivity : 0 ≤ (B:ℝ)^(d+2))]

/-- Peeling a prime preserves the budget on the main branch. The
divided interval costs one depth level, even when it straddles a floor.
This gives a polynomial error in the pool size at fixed depth. -/
theorem depth_error {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {B : ℕ} (hb : 8*(P.card+1) ≤ B) (d : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    (2:ℝ)^d * |((freeWindow P x y).card:ℝ) - (y-(x:ℝ))*density P| ≤
      (P.card+1:ℝ)*B^(d+2) + (y-(x:ℝ))*tilt P := by
  induction P using Finset.induction_on generalizing x y d with
  | empty =>
    have := window_diff ∅ hxy
    simp [freePrefix,Nat.card_Icc] at this
    simp [density,tilt,show ((freeWindow ∅ x y).card:ℝ) = y-(x:ℝ) by linarith]
    have : (x:ℝ) ≤ y := by exact_mod_cast hxy
    linarith [sq_nonneg (B:ℝ),show 0 ≤ (B:ℝ)^(d+2) by positivity]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hs := fun q hq => hP q (mem_insert_of_mem hq)
    have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy
    cases d with
    | zero =>
      have hsub : freeWindow (insert p P) x y ⊆ Ioc x y := by
        intro u hu
        obtain ⟨hm,hn'⟩ := mem_sdiff.mp hu
        obtain ⟨hl,hf⟩ := mem_filter.mp hm
        obtain ⟨h1,h2⟩ := mem_Icc.mp hl
        exact mem_Ioc.mpr ⟨lt_of_not_ge fun hle =>
          hn' (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hle⟩,hf⟩),h2⟩
      have hc := card_le_card hsub
      rw [Nat.card_Ioc] at hc
      have hc' : ((freeWindow (insert p P) x y).card:ℝ) ≤ y-(x:ℝ) := by
        rw [← Nat.cast_sub hxy]; exact_mod_cast hc
      rw [pow_zero,one_mul]
      refine le_trans (b := (y:ℝ)-x) ?_ ((le_mul_of_one_le_right
        (by linarith) (tilt_bounds hP).1).trans (le_add_of_nonneg_left (by positivity)))
      rw [abs_le]
      obtain ⟨h0,h1,_⟩ := prefix_error hP
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (freeWindow (insert p P) x y).card]
    | succ d =>
      rw [card_insert_of_notMem hn] at hb ⊢
      have hb' : 8*(P.card+1) ≤ B := by omega
      have hd : x/p ≤ y/p := Nat.div_le_div_right hxy
      have he : ((freeWindow (insert p P) x y).card:ℝ) + (freeWindow P (x/p) (y/p)).card =
          (freeWindow P x y).card := by
        have aux (z : ℕ) : ((freePrefix (insert p P) z).card:ℝ) +
            (freePrefix P (z/p)).card = (freePrefix P z).card := by exact_mod_cast peel hs hp hn z
        linarith only [aux x,aux y,window_diff (insert p P) hxy,window_diff P hxy,window_diff P hd]
      have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
      have div (z : ℕ) : (↑(z/p):ℝ) ≤ z/(p:ℝ) ∧ (z:ℝ)/p < ↑(z/p)+1 := by
        rw [le_div_iff₀ hpr,div_lt_iff₀ hpr,mul_comm (_+1 : ℝ)]
        exact ⟨by exact_mod_cast Nat.div_mul_le_self z p,by exact_mod_cast Nat.lt_mul_div_succ z hp.pos⟩
      let l := (y:ℝ)-x
      let u := (↑(y/p):ℝ)-↑(x/p)
      have herr : |u-l/p| ≤ 1 := by
        unfold u l
        rw [sub_div,abs_le]
        constructor <;> linarith only [(div x).1,(div x).2,(div y).1,(div y).2]
      have hlo := ih hs hb' (d+1) hxy
      have hhi := ih hs hb' d hd
      obtain ⟨h0,h1,_⟩ := prefix_error hs
      have hv : |(u-l/p)*density P| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg h0]
        exact (mul_le_of_le_one_left h0 herr).trans h1
      have ht := tilt_bounds hs
      have ht' : u*tilt P ≤ l/p*tilt P + (P.card+1:ℝ)^2 := by
        linarith only [ht.2,mul_le_mul_of_nonneg_right (abs_le.mp herr).2 (by linarith : 0 ≤ tilt P)]
      have hw : tilt (insert p P) = (1+2/(p:ℝ))*tilt P := by unfold tilt; rw [prod_insert hn]
      have hw' : l*tilt (insert p P) = l*tilt P + 2*(l/p*tilt P) := by rw [hw]; ring
      have hD : density (insert p P) = (1-1/(p:ℝ))*density P := by unfold density; rw [prod_insert hn]
      have heq : ((freeWindow (insert p P) x y).card:ℝ) - l*density (insert p P) =
          ((freeWindow P x y).card-l*density P) -
          ((freeWindow P (x/p) (y/p)).card-u*density P) - (u-l/p)*density P := by
        rw [hD,show ((freeWindow (insert p P) x y).card:ℝ) = _ from eq_sub_of_add_eq he]; ring
      rw [heq,Nat.cast_add,Nat.cast_one,hw']
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (abs_sub _ _) hv)) (by positivity : 0 ≤ (2:ℝ)^(d+1))).trans ?_
      unfold u l at *
      have hsp := spare (d := d) hb'
      rw [pow_succ _ d] at hlo hsp ⊢
      linarith only [hlo,hhi,hsp,ht']

def depthScale (j : ℕ) := 100*j*j

private theorem scale_room {j : ℕ} (hj : 0 < j) :
    16*depthScale j ≤ 2^(13*j) := by
  calc
    _ ≤ 2^11*2^j*2^j := by
      unfold depthScale
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.lt_pow_self (by decide)).le)
        (Nat.lt_pow_self (by decide)).le
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_accuracy {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j x y : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j)
    (hl : 2^depthScale j ≤ y-x) :
    2^(13*j) * |((freeWindow P x y).card:ℝ) - (y-(x:ℝ))*density P| ≤ y-(x:ℝ) := by
  have hs : 13*j+j ≤ depthScale j := by unfold depthScale; nlinarith
  have hxy : x ≤ y := by have : 0 < y-x := lt_of_lt_of_le (by positivity) hl; omega
  have hb : 8*(P.card+1) ≤ 2^(4*j) := by
    refine (Nat.mul_le_mul_left 8 hr).trans ?_
    rw [show 8 = 2^3 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := depth_error hP hb (16*j) hxy
  push_cast at h
  have ha : (P.card+1:ℝ)*(2^(4*j):ℝ)^(16*j+2) ≤ y-(x:ℝ) := by
    rw [← Nat.cast_sub hxy]
    suffices (P.card+1)*(2^(4*j))^(16*j+2) ≤ y-x by exact_mod_cast this
    refine (Nat.mul_le_mul_right _ hr).trans (le_trans ?_ hl)
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold depthScale
    nlinarith
  have ht : tilt P ≤ (2:ℝ)^(2*j) := by
    refine (tilt_bounds hP).2.trans ?_
    rw [mul_comm 2 j,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
  have hpow : 1+(2:ℝ)^(2*j) ≤ 2^(3*j) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*j+1 ≤ 3*j by omega))
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 2*j)]
  have hp : (x:ℝ) ≤ y := by exact_mod_cast hxy
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(3*j))
  rw [← mul_assoc,← pow_add,show 3*j+13*j=16*j by omega]
  linarith only [h,ha,mul_le_mul_of_nonneg_left (by linarith : 1+tilt P ≤ 2^(3*j))
    (sub_nonneg.mpr hp)]

private theorem prime_supply {J : ℕ} (hj : 2 ≤ J) {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) :
    2^J ≤ 4*J*((freePrefix P (2^J)).card+P.card) := by
  let k := 2^(J-2)
  have he : 2^J = 4*k := by
    unfold k
    rw [show 4=2^2 by rfl,← pow_add,Nat.add_sub_of_le hj]
  let A := (2^J).choose k
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 < A := Nat.choose_pos (by omega)
  have hlo : 2^k ≤ A := by
    have h : (2*k)^k ≤ k.factorial*A := by
      unfold A
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      have aux (t : ℕ) (ht : t ≤ k) : (2*k)^t ≤ (2^J).descFactorial t := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ,Nat.descFactorial_succ,mul_comm]
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact aux _ le_rfl
    rw [mul_pow,mul_comm] at h
    exact Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)))
      (by positivity)
  have hu : A ≤ (2^J)^A.primeFactors.card := by
    calc
      A = ∏ p ∈ A.primeFactors, p^A.factorization p := Nat.prod_primeFactors_pow_factorization ha.ne'
      _ ≤ ∏ _p ∈ A.primeFactors, 2^J := prod_le_prod fun _ _ =>
        Nat.pow_factorization_choose_le (by positivity)
      _ = _ := prod_const _
  have hs : A.primeFactors ⊆ freePrefix P (2^J) ∪ P := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases h : p ∈ P
    · exact mem_union_right _ h
    have hle : p ≤ 2^J := by
      have hfac : A ∣ (2^J).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ 2^J by omega)]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact prime_factorial hpr (hd.trans hfac)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hle⟩,?_⟩)
    intro q hq hdiv
    rcases (Nat.dvd_prime hpr).mp hdiv with hq'|hq'
    · exact (hP q hq).one_lt.ne' hq'
    · exact h (hq' ▸ hq)
  rw [← pow_mul] at hu
  have hk' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans hu)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  linarith only [he,hk',Nat.mul_le_mul_left J hc]

private theorem scaled_error {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j x y : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j)
    (hl : 2^depthScale j ≤ y-x) :
    16*(depthScale j:ℝ) * |((freeWindow P x y).card:ℝ) - (y-(x:ℝ))*density P| ≤ y-(x:ℝ) :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast scale_room hj :
    16*(depthScale j:ℝ) ≤ 2^(13*j)) (abs_nonneg _)).trans (depth_accuracy hP hj hr hl)

/-- Calibrate the main term using prime divisors of a single binomial
coefficient at an auxiliary scale. No averaging over scan endpoints. -/
theorem depth_density {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j) :
    1 ≤ 8*(depthScale j:ℝ)*density P := by
  let J := depthScale j
  have hJ : 2 ≤ J := by unfold J depthScale; nlinarith
  have ha : 16*J*P.card ≤ 2^J := by
    refine (Nat.mul_le_mul (scale_room hj) ((Nat.le_succ P.card).trans hr)).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold J depthScale
    nlinarith
  have hb : 16*(J:ℝ)*P.card ≤ 2^J := by exact_mod_cast ha
  have hc : (2:ℝ)^J ≤ 4*J*((freePrefix P (2^J)).card+P.card:ℝ) := by
    exact_mod_cast prime_supply hJ hP
  have he := scaled_error (x := 0) (y := 2^J) hP hj hr (by simp [J])
  have he' : freeWindow P 0 (2^J) = freePrefix P (2^J) := by
    simp [freeWindow,freePrefix]
  rw [he',Nat.cast_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^J)
  change 2^J*1 ≤ (2:ℝ)^J*(8*J*density P)
  change 16*(J:ℝ)*_ ≤ _ at he
  linarith only [hc,hb,he,mul_le_mul_of_nonneg_left
    (le_abs_self (((freePrefix P (2^J)).card:ℝ)-2^J*density P))
    (by positivity : (0:ℝ) ≤ 16*J)]

theorem depth_window {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j x y : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j)
    (hl : 2^depthScale j ≤ y-x) :
    y-x ≤ 16*depthScale j*(freeWindow P x y).card := by
  have hxy : x ≤ y := by have : 0 < y-x := lt_of_lt_of_le (by positivity) hl; omega
  have he := scaled_error hP hj hr hl
  have h : (x:ℝ) ≤ y := by exact_mod_cast hxy
  suffices (y:ℝ)-x ≤ 16*depthScale j*(freeWindow P x y).card by
    rw [← Nat.cast_sub hxy] at this
    exact_mod_cast this
  linarith only [he,mul_le_mul_of_nonneg_left (depth_density hP hj hr) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left
      (neg_le_abs (((freeWindow P x y).card:ℝ)-(y-(x:ℝ))*density P))
      (by positivity : (0:ℝ) ≤ 16*depthScale j)]
theorem depth_strip {n b p k j : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G) (hk : 2*k*p ≤ b)
    (hj : 0 < j) (hr : (blockerPrimes n H).card+1 ≤ 2^j)
    (hl : 2^depthScale j ≤ k) :
    1 ≤ 32*(depthScale j:ℝ)*p*load (strip n H b p k) := by
  obtain ⟨x,y,he,hs⟩ := strip_source hg hh hb hp hd hown hk
  have hP : ∀ q ∈ blockerPrimes n H, Nat.Prime q := by
    intro q hq
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hq
    exact (Nat.mem_primeFactors.mp hc).1
  have hw := depth_window (x := x) (y := y) hP hj hr (he.symm ▸ hl : 2^depthScale j ≤ y-x)
  rw [he] at hw
  let S := strip n H b p k
  have hc : (k:ℝ) ≤ 16*(depthScale j:ℝ)*S.card := by
    exact_mod_cast hw.trans (Nat.mul_le_mul_left _ hs)
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hl
  have hm := load_lb (T := S) (x := 2*k*p) (by
    intro a ha
    obtain ⟨_,h1,h2⟩ := mem_filter.mp ha
    exact ⟨(Nat.mul_pos hkp hp).trans_le h1,h2.le⟩)
  push_cast at hm
  change 1 ≤ 32*(depthScale j:ℝ)*p*load S
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  linarith only [hc,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 16*depthScale j)]

theorem pool_bits {n m L : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hn : n ≤ 2^(L*m)) :
    (blockerPrimes n H).card ≤ L*m*H.card := by
  let T := blockerPrimes n H
  let M := ∏ c ∈ H, (n-c)
  have hM : 0 < M := by
    have h : (∏ _c ∈ H, (1:ℕ)) ≤ M := prod_le_prod fun _ hc => Nat.sub_pos_of_lt (hg.bound _ (hh hc))
    simp only [prod_const_one] at h
    exact h
  have hsub : T ⊆ M.primeFactors := by
    intro q hq
    obtain ⟨c,hc,hq'⟩ := mem_biUnion.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq'
    exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (dvd_prod_of_mem (fun c => n-c) hc),hM.ne'⟩
  suffices 1*T.card ≤ L*m*H.card by simpa [T] using this
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
      _ = ∏ _q ∈ T, 2^1 := by rw [prod_const,pow_mul]
      _ ≤ ∏ q ∈ T, q := prod_le_prod fun _ hq => (Nat.prime_of_mem_primeFactors (hsub hq)).two_le
      _ ≤ M := Nat.le_of_dvd hM ((prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
        (Nat.prod_primeFactors_dvd _))
      _ ≤ _ := by
        rw [pow_mul _ (L*m),← prod_const]
        exact prod_le_prod fun c _ => (Nat.sub_le n c).trans hn

theorem depth_row {n b p m L C j : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : b ≤ n) (hp : 0 < p) (hd : p ∣ n-b)
    (hown : p = 1 ∨ b ∈ G)
    (hk : 2^(5*m)*p ≤ b) (hn : n ≤ 2^(L*m)) (hc : 0 < C)
    (hj : 0 < j) (hr : L*m*H.card+1 ≤ 2^j) (hm : 32*depthScale j*C ≤ m) :
    (C:ℝ)/p ≤ load (highEscape n H b p m) := by
  let k := fun i : ℕ => 2^(4*m+i)
  have hu : ∀ i < m, 2*k i*p ≤ 2^(5*m)*p := by
    intro i hi
    apply Nat.mul_le_mul_right
    unfold k
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : ∀ i, 2^depthScale j ≤ k i := by
    intro i
    have h := Nat.le_mul_of_pos_right (32*depthScale j) hc
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let S := fun i => strip n H b p (k i)
  have hsub : ∀ i < m, S i ⊆ highEscape n H b p m := by
    intro i hi a ha
    obtain ⟨he,h1,h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨he,(Nat.mul_le_mul_right p (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_add_right (4*m) i))).trans h1,h2.trans_le (hu i hi)⟩
  have hs := sum_load_le hsub (by
    intro i _ j _ hij a ha c hc
    have he : 2*k i ≤ k j := by
      unfold k
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (mem_filter.mp ha).2.2.trans_le
      ((Nat.mul_le_mul_right p he).trans (mem_filter.mp hc).2.1))
  have ha := sum_le_sum (s := range m) (fun i hi =>
    depth_strip hg hh hb hp hd hown ((hu i (mem_range.mp hi)).trans hk) hj
      ((Nat.add_le_add_right (pool_bits hg hh hn) 1).trans hr) (hl i))
  rw [← mul_sum] at ha
  have hw : (m:ℝ) ≤ 32*(depthScale j:ℝ)*p*load (highEscape n H b p m) := by
    simpa using ha.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hJ : 0 < depthScale j := by unfold depthScale; positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 32*depthScale j)
  have he : 32*(depthScale j:ℝ)*C ≤ m := by exact_mod_cast hm
  linarith only [he,hw]

theorem depth_joint {n m L C j : ℕ} {G H P : Finset ℕ} {b : ℕ → ℕ} (hg : Anchored n G)
    (hh : H ⊆ G) (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (hsize : ∀ p ∈ P, 2^m ≤ p ∧ 2^(5*m)*p ≤ b p)
    (hn : n ≤ 2^(L*m)) (hc : 0 < C) (hj : 0 < j)
    (hr : L*m*H.card+1 ≤ 2^j) (hm : 32*depthScale j*C ≤ m) :
    (C:ℝ)*load P ≤ L * load (jointEscape n m H P b) := by
  have hJ : 0 < depthScale j := by unfold depthScale; positivity
  apply union_bound_of_rows hg hb hsize hn (lt_of_lt_of_le (by positivity) hm)
  intro p hp
  obtain ⟨hp',hs,hd⟩ := hb p hp
  exact depth_row hg hh (hg.bound _ hs).le hp'.pos hd (.inr hs) (hsize p hp).2 hn hc hj hr hm

/-- Remove both the first K offsets and every owner of a prime at most K.
Pairwise coprimality makes the second deletion cost at most K. -/
def earlyPool (n K : ℕ) (G : Finset ℕ) :=
  G.filter fun c => c ≤ K ∨ ∃ q : ℕ, q.Prime ∧ q ≤ K ∧ q ∣ n-c

theorem early_size {n K : ℕ} {G : Finset ℕ} (hg : Anchored n G) :
    (earlyPool n K G).card ≤ 2*K+1 := by
  obtain ⟨b,hb⟩ := full_ownership hg
  have hs : earlyPool n K G ⊆ range (K+1) ∪ (Icc 1 K).image b := by
    intro c hc
    obtain ⟨hc,hl|⟨q,hq,hk,hd⟩⟩ := mem_filter.mp hc
    · exact mem_union_left _ (mem_range.mpr (by omega))
    by_cases hz : c = 0
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have hqn : q < n := by
      have hcn := hg.bound _ hc
      have hle := Nat.le_of_dvd (by omega : 0 < n-c) hd
      by_contra! h
      omega
    obtain ⟨hs,hb'⟩ := hb q hq hqn
    refine mem_union_right _ (mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq.pos,hk⟩,?_⟩)
    by_contra hne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hb',hd⟩) (hg.pair _ hs _ hc hne)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hv := card_image_le (s := Icc 1 K) (f := b)
  rw [card_range] at hu
  rw [Nat.card_Icc] at hv
  omega

/-- Charge only the selected tail after deleting E. -/
private theorem residual_cost {n : ℕ} {G E U V : Finset ℕ} {f : ℕ → ℕ} {D : ℝ}
    (hd : 0 ≤ D) (h0 : 0 ∈ E)
    (hv : V ⊆ U) (hf : ∀ a ∈ U, f a ∈ G ∧ serves n (f a) a)
    (havoid : ∀ a ∈ V, ∀ c ∈ E ∪ overloaded U (G \ E) f D, ¬ serves n c a) :
    load V ≤ D * load (G \ E) := by
  apply assigned_cost hd hv
  intro a ha
  obtain ⟨hs,hc⟩ := hf a (hv ha)
  have hn := fun h => havoid a ha (f a) h hc
  have he : f a ∉ E := fun h => hn (mem_union_left _ h)
  refine ⟨mem_sdiff.mpr ⟨hs,he⟩,?_⟩
  intro h
  rcases mem_insert.mp h with h|h
  · exact he (by rwa [h])
  · exact hn (mem_union_right _ h)

/-- Only demand surviving the deletion is assigned. Any K further
blockers can be deleted from the same endpoint before applying the bound. -/
theorem depth_whole_rows {n m L C K j : ℕ} {G E P : Finset ℕ} {b f : ℕ → ℕ}
    {D : ℝ} (hg : Anchored n G) (he : E ⊆ G) (h0 : 0 ∈ E)
    (hb : ∀ p ∈ P, p.Prime ∧ b p ∈ G ∧ p ∣ n-b p)
    (hsize : ∀ p ∈ P, 2^m ≤ p ∧ 2^(5*m)*p ≤ b p)
    (hn : n ≤ 2^(L*m)) (hc : 0 < C) (hj : 0 < j) (hd : 0 ≤ D)
    (hr : L*m*(E.card+K)+1 ≤ 2^j) (hm : 32*depthScale j*C ≤ m)
    (hf : ∀ a ∈ jointEscape n m E P b, f a ∈ G ∧ serves n (f a) a) :
    (C:ℝ)*load P ≤ L*D*load (G \ E) ∨
      K < (overloaded (jointEscape n m E P b) (G \ E) f D).card := by
  let U := jointEscape n m E P b
  let H := E ∪ overloaded U (G \ E) f D
  let V := jointEscape n m H P b
  apply or_iff_not_imp_right.mpr
  intro h
  have hcard : H.card ≤ E.card+K := (card_union_le _ _).trans
    (Nat.add_le_add_left (le_of_not_gt h) _)
  have hh : H ⊆ G := union_subset he (Subset.trans (filter_subset _ _) sdiff_subset)
  have hv : V ⊆ U := by
    intro a ha
    obtain ⟨p,hp,hs⟩ := mem_biUnion.mp ha
    obtain ⟨hs,hl⟩ := mem_filter.mp hs
    obtain ⟨hs,hn'⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hs,fun c h => hn' c (mem_union_left _ h)⟩,hl⟩⟩
  have hcost := residual_cost hd h0 hv hf (by
    intro a ha
    obtain ⟨p,_,hs⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp (mem_filter.mp hs).1).2)
  have hr' := (Nat.add_le_add_right (Nat.mul_le_mul_left (L*m) hcard) 1).trans hr
  rw [mul_assoc (L:ℝ)]
  exact (depth_joint hg hh hb hsize hn hc hj hr' hm).trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))

def residualWindow (n m : ℕ) (G E : Finset ℕ) := highEscape n E n 1 m \ G

theorem depth_scan {n m L C K j : ℕ} {G E : Finset ℕ} {f : ℕ → ℕ}
    {D : ℝ} (hg : Anchored n G) (he : E ⊆ G) (h0 : 0 ∈ E)
    (hk : 2^(5*m) ≤ n) (hn : n ≤ 2^(L*m)) (hc : 0 < C) (hj : 0 < j) (hd : 0 ≤ D)
    (hr : L*m*(E.card+K)+1 ≤ 2^j) (hm : 32*depthScale j*C ≤ m)
    (hf : ∀ a ∈ residualWindow n m G E, f a ∈ G ∧ serves n (f a) a) :
    (C:ℝ) ≤ load (G ∩ Ico (2^(4*m)) (2^(5*m))) + D*load (G \ E) ∨
      K < (overloaded (residualWindow n m G E) (G \ E) f D).card := by
  let U := residualWindow n m G E
  let H := E ∪ overloaded U (G \ E) f D
  let V := highEscape n H n 1 m
  apply or_iff_not_imp_right.mpr
  intro h
  have hcard : H.card ≤ E.card+K := (card_union_le _ _).trans
    (Nat.add_le_add_left (le_of_not_gt h) _)
  have hh : H ⊆ G := union_subset he (Subset.trans (filter_subset _ _) sdiff_subset)
  have hv : V \ G ⊆ U := by
    intro a ha
    obtain ⟨ha,hno⟩ := mem_sdiff.mp ha
    obtain ⟨ha,hl⟩ := mem_filter.mp ha
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,fun c h => hs c (mem_union_left _ h)⟩,hl⟩,hno⟩
  have hcost := residual_cost hd h0 hv hf (fun _ ha =>
    (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2)
  have hr' := (Nat.add_le_add_right (Nat.mul_le_mul_left (L*m) hcard) 1).trans hr
  have hl : (C:ℝ) ≤ load V := by
    simpa [V] using depth_row (p := 1) hg hh (le_refl n) (by decide) (one_dvd _)
      (.inl rfl) (by simpa) hn hc hj hr' hm
  let A := G ∩ Ico (2^(4*m)) (2^(5*m))
  have hu : V ⊆ A ∪ (V \ G) := by
    intro a ha
    by_cases h : a ∈ G
    · exact mem_union_left _ (mem_inter.mpr ⟨h,mem_Ico.mpr (by simpa using (mem_filter.mp ha).2)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
  have hsum : load V ≤ load A + load (V \ G) := by
    unfold load
    rw [← sum_union (disjoint_sdiff_self_right.mono_left (show A ⊆ G from inter_subset_left))]
    exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
  exact hl.trans (hsum.trans (add_le_add le_rfl hcost))

private theorem exp_room (s : ℕ) (hs : 64 ≤ s) : 9000000*s^3 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    have h : (s+1)^3 ≤ 2*s^3 := by
      have he := Nat.pow_le_pow_left (show 5*(s+1) ≤ 6*s by omega) 3
      linarith only [he,Nat.zero_le (s^3)]
    linarith only [ih,h]

def escapeIndex (n C : ℕ) := Nat.sqrt (Nat.log 2 n / 20 / (12800*C))

private theorem depth_parameters {n C : ℕ} (hc : 0 < C)
    (hn : 2^(20*((64+C)^2*(12800*C))) ≤ n) :
    let m := Nat.log 2 n / 20
    let s := escapeIndex n C
    0 < s ∧ 40*m*(3*2^s+1)+1 ≤ 2^(2*s) ∧ 32*depthScale (2*s)*C ≤ m ∧
      2^(20*m) ≤ n ∧ n ≤ 2^(40*m) := by
  let m := Nat.log 2 n / 20
  let s := escapeIndex n C
  have hl : 64+C ≤ s := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 12800*C)).mpr
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    rw [← pow_two]
    omega
  have hsq : s^2*(12800*C) ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mp
    (Nat.sqrt_le' (m/(12800*C)))
  have hsq' : m < (s+1)^2*(12800*C) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_sqrt' (m/(12800*C)))
  have hm : m ≤ 51200*s^3 := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (show s+1 ≤ 2*s by omega) 2)
      (Nat.mul_le_mul_left 12800 (show C ≤ s by omega))
    linarith only [hsq',h]
  have hs : 0 < s := by omega
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hsq
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨show 0 < s by omega,?_,?_,?_,?_⟩
  · have ht := exp_room s (by omega)
    have h1 : 160*m+1 ≤ 2^s := by
      have : 0 < s^3 := by positivity
      omega
    change 40*m*(3*2^s+1)+1 ≤ 2^(2*s)
    rw [mul_comm 2 s,pow_mul,pow_two]
    have h2 := Nat.mul_le_mul_left (40*m) (show 3*2^s+1 ≤ 4*2^s by omega)
    linarith only [h2,Nat.mul_le_mul_right (2^s) h1,show 1 ≤ 2^s from Nat.one_le_pow _ _ (by decide)]
  · change 32*depthScale (2*s)*C ≤ m
    unfold depthScale
    linarith only [hsq]
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.pow_log_le_self _ hn'.ne')
  · refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold m at hp
    omega

/-- Bounded selected mass forces many distinct positive blockers even
after removing every demand served by a small offset or by any owner of
a small prime. The assignment is arbitrary and charges each offset once. -/
theorem rough_overload {n C : ℕ} {G : Finset ℕ} {D : ℝ}
    (hg : Anchored n G) (hc : 0 < C) (hd : 0 ≤ D)
    (hn : 2^(20*((64+C)^2*(12800*C))) ≤ n)
    (hsmall : (1+D)*load G < C) :
    let K := 2^escapeIndex n C
    ∃ U : Finset ℕ,
      (∀ a ∈ U, n ≤ a^10 ∧ a^4 < n ∧ a ∉ G ∧ Nat.Coprime (n-a) n) ∧
      (∀ a ∈ U, ∀ c ∈ G, serves n c a → K < c ∧
        ∀ q : ℕ, q.Prime → q ∣ n-c → K < q) ∧
      (∃ f : ℕ → ℕ, ∀ a ∈ U, f a ∈ G ∧ serves n (f a) a) ∧
      ∀ f : ℕ → ℕ, (∀ a ∈ U, f a ∈ G ∧ serves n (f a) a) →
        K < (overloaded U (G \ earlyPool n K G) f D).card := by
  let m := Nat.log 2 n / 20
  let s := escapeIndex n C
  let K := 2^s
  let E := earlyPool n K G
  let U := residualWindow n m G E
  obtain ⟨hs,hr,hm,hl,hu⟩ := depth_parameters hc hn
  have he : E ⊆ G := filter_subset _ _
  have h0 : 0 ∈ E := mem_filter.mpr ⟨hg.zero,.inl (Nat.zero_le _)⟩
  have hk : 2^(5*m) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*m ≤ 20*m by omega)).trans hl
  have hw : U ⊆ rejectedWindow m G := by
    intro a ha
    obtain ⟨ha,hno⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_Ico.mpr (by simpa using (mem_filter.mp ha).2),hno⟩
  have hfree : ∀ a ∈ U, ∀ c ∈ E, ¬ serves n c a := fun _ ha =>
    (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2
  refine ⟨U,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp (hw ha)).1
    refine ⟨hu.trans ?_,lt_of_lt_of_le ?_ hl,(mem_sdiff.mp ha).2,?_⟩
    · change 2^(40*m) ≤ a^10
      rw [show 40*m = 4*m*10 by ring,pow_mul]
      exact Nat.pow_le_pow_left h1 _
    · change a^4 < 2^(20*m)
      rw [show 20*m = 5*m*4 by ring,pow_mul]
      exact Nat.pow_lt_pow_left h2 (by decide)
    · by_contra h
      exact hfree a ha 0 h0 ⟨lt_of_lt_of_le (by positivity) h1,by simpa using h⟩
  · intro a ha c hcg hca
    have hnot : c ∉ E := fun h => hfree a ha c h hca
    exact ⟨lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hcg,.inl h⟩),
      fun q hq hdq => lt_of_not_ge fun h =>
        hnot (mem_filter.mpr ⟨hcg,.inr ⟨q,hq,h,hdq⟩⟩)⟩
  · obtain ⟨f,hf⟩ := scan_assignment hg hk
    exact ⟨f,fun a ha => hf a (hw ha)⟩
  · intro f hf
    have hcard : E.card+K ≤ 3*K+1 := by
      have h : E.card ≤ 2*K+1 := early_size hg
      omega
    have hr' := (Nat.add_le_add_right (Nat.mul_le_mul_left (40*m) hcard) 1).trans hr
    apply (depth_scan hg he h0 hk hu hc (by omega : 0 < 2*s) hd hr' hm hf).resolve_left
    have hmono : ∀ T ⊆ G, load T ≤ load G := fun _ h =>
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
    have h1 := hmono (G ∩ Ico (2^(4*m)) (2^(5*m))) inter_subset_left
    have h2 := mul_le_mul_of_nonneg_left (hmono (G \ E) sdiff_subset) hd
    change ¬ (C:ℝ) ≤ load (G ∩ Ico (2^(4*m)) (2^(5*m))) + D*load (G \ E)
    linarith only [hsmall,h1,h2]


#print axioms tilt_bounds
#print axioms depth_error
#print axioms depth_accuracy
#print axioms depth_density
#print axioms depth_window
#print axioms depth_strip
#print axioms pool_bits
#print axioms depth_row
#print axioms depth_joint
#print axioms early_size
#print axioms depth_whole_rows
#print axioms depth_scan
#print axioms rough_overload

/-! ## Reciprocal capacity of distinct assignment primes

For a common pool P, count the multiples of each further blocking
prime inside the P-sifted interval. When division leaves a short
interval, the error is paid on an edge range of primes. The band
spacing makes these ranges pairwise disjoint. The final iteration
also separates the prime ranges at successive cutoffs.
-/

private theorem relative_window {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j x y : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j)
    (hl : 2^depthScale j ≤ y-x) :
    (↑(y-x):ℝ)*density P ≤ 2*(freeWindow P x y).card ∧
      ((freeWindow P x y).card:ℝ) ≤ 2*↑(y-x)*density P := by
  have hxy : x ≤ y := by have : 0 < y-x := lt_of_lt_of_le (by positivity) hl; omega
  have he := scaled_error hP hj hr hl
  have hJ : 0 < depthScale j := by unfold depthScale; positivity
  have h := mul_le_mul_of_nonneg_left (depth_density hP hj hr)
    (show (0:ℝ) ≤ y-(x:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hxy))
  rw [Nat.cast_sub hxy]
  have hs := le_abs_self (((freeWindow P x y).card:ℝ)-(y-(x:ℝ))*density P)
  have ht := neg_le_abs (((freeWindow P x y).card:ℝ)-(y-(x:ℝ))*density P)
  have h0 : (0:ℝ) ≤ 16*depthScale j := by positivity
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 16*depthScale j) <;>
    linarith only [he,h,mul_le_mul_of_nonneg_left hs h0,mul_le_mul_of_nonneg_left ht h0,
      mul_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ y by exact_mod_cast hxy)) (prefix_error hP).1,
      abs_nonneg (((freeWindow P x y).card:ℝ)-(y-(x:ℝ))*density P),
      show (0:ℝ) ≤ y-(x:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hxy)]

private theorem window_mem {P : Finset ℕ} {x y u : ℕ} :
    u ∈ freeWindow P x y ↔ x < u ∧ u ≤ y ∧ ∀ p ∈ P, ¬ p ∣ u := by
  simp only [freeWindow,freePrefix,mem_sdiff,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hf⟩,hn⟩
    exact ⟨lt_of_not_ge fun h => hn ⟨⟨h1,h⟩,hf⟩,h2,hf⟩
  · rintro ⟨hl,hu,hf⟩
    exact ⟨⟨⟨by omega,hu⟩,hf⟩,fun h => hl.not_ge h.1.2⟩

def hitsIn (P : Finset ℕ) (x y q : ℕ) :=
  (freeWindow P x y).filter fun u => q ∣ u

private theorem interval_hits {P : Finset ℕ} {x y q : ℕ} (hq : 0 < q) :
    (hitsIn P x y q).card ≤ (freeWindow P (x/q) (y/q)).card := by
  apply card_le_card_of_injOn (fun u => u/q)
  · intro u hu
    obtain ⟨hm,hd⟩ := mem_filter.mp hu
    obtain ⟨hl,hr,hf⟩ := window_mem.mp hm
    have he := Nat.div_mul_cancel hd
    refine window_mem.mpr ⟨?_,Nat.div_le_div_right hr,?_⟩
    · exact (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [he] using hl)
    · intro p hp h
      exact hf p hp (h.trans (Nat.div_dvd_of_dvd hd))
  · intro u hu v hv he
    change u/q = v/q at he
    rw [← Nat.div_mul_cancel (mem_filter.mp hu).2,he,Nat.div_mul_cancel (mem_filter.mp hv).2]

/-- Primes large enough to leave too short a divided interval. -/
def edge (j k : ℕ) (Q : Finset ℕ) :=
  Q.filter fun q => q ≤ 2*k ∧ k < (2^depthScale j+1)*q

private theorem hit_budget {P Q : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {j x y k q : ℕ} (hj : 0 < j) (hr : P.card+1 ≤ 2^j)
    (he : y-x = k) (hk : 0 < k) (hm : q ∈ Q) (hq : 0 < q) :
    ((if q ≤ 2*k then (hitsIn P x y q).card else 0 : ℕ):ℝ) ≤
      4*k*density P*(1/q) + (if q ∈ edge j k Q then 3*k*(1/(q:ℝ)) else 0) := by
  have h0 := (prefix_error hP).1
  have hp : (0:ℝ) < q := by positivity
  by_cases h : q ≤ 2*k
  · rw [ite_eq_left h]
    have hxy : x ≤ y := by omega
    have hdiv : x/q ≤ y/q := Nat.div_le_div_right hxy
    let l := y/q-x/q
    have h1 := Nat.div_mul_le_self x q
    have h2 := Nat.div_mul_le_self y q
    have h3 := Nat.lt_div_mul_add (a := x) hq
    have h4 := Nat.lt_div_mul_add (a := y) hq
    have hu : l*q ≤ k+q := by unfold l; rw [Nat.sub_mul]; omega
    have hh := interval_hits (P := P) (x := x) (y := y) hq
    have hv : ((hitsIn P x y q).card:ℝ) ≤ (freeWindow P (x/q) (y/q)).card := by exact_mod_cast hh
    by_cases ht : k < (2^depthScale j+1)*q
    · have hed : q ∈ edge j k Q := mem_filter.mpr ⟨hm,h,ht⟩
      rw [ite_eq_left hed]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have hs : freeWindow P (x/q) (y/q) ⊆ Ioc (x/q) (y/q) := fun _ hu =>
        mem_Ioc.mpr ⟨(window_mem.mp hu).1,(window_mem.mp hu).2.1⟩
      have hc := hh.trans (card_le_card hs)
      rw [Nat.card_Ioc] at hc
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
      exact_mod_cast (Nat.mul_le_mul_right q hc).trans (hu.trans (by omega : k+q ≤ 3*k))
    · have hl : 2^depthScale j ≤ y/q-x/q := by
        apply Nat.le_of_mul_le_mul_right _ hq
        rw [Nat.sub_mul]
        rw [add_mul,one_mul] at ht
        omega
      have hqk : q ≤ k := by rw [add_mul,one_mul] at ht; omega
      have hmul : (l:ℝ)*q ≤ 2*k := by exact_mod_cast hu.trans (by omega : k+q ≤ 2*k)
      refine le_add_of_le_of_nonneg (hv.trans ((relative_window hP hj hr hl).2.trans ?_))
        (by split <;> positivity)
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
      change 2*(l:ℝ)*density P*q ≤ _
      linarith only [mul_le_mul_of_nonneg_right hmul h0]
  · rw [ite_eq_right h,Nat.cast_zero]
    split <;> positivity

/-- Every sifted offset is either paid for by R or hit by a prime
of Q whose size permits an earlier occurrence. -/
def covered (n : ℕ) (P Q R : Finset ℕ) (X : ℕ) : Prop :=
  ∀ a : ℕ, a < X → (∀ p ∈ P, ¬ p ∣ n-a) → a ∈ R ∨
    ∃ q ∈ Q, q ≤ a ∧ q ∣ n-a

theorem band_capacity {n j k X : ℕ} {P Q R : Finset ℕ}
    (hP : ∀ q ∈ P, Nat.Prime q) (hQ : ∀ q ∈ Q, 0 < q)
    (hj : 0 < j) (hr : P.card+1 ≤ 2^j) (hl : 2^depthScale j ≤ k)
    (hk : 2*k ≤ X) (hn : X ≤ n) (hc : covered n P Q R X) :
    density P ≤ 4*load (R ∩ Ico k (2*k)) + 8*density P*load Q + 6*load (edge j k Q) := by
  let x := n-2*k
  let y := n-k
  let A := R ∩ Ico k (2*k)
  let T := fun q => if q ≤ 2*k then hitsIn P x y q else ∅
  have he : y-x = k := by unfold x y; omega
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hl
  have hs : freeWindow P x y ⊆ A.image (fun a => n-a) ∪ Q.biUnion T := by
    intro u hu
    obtain ⟨h1,h2,hf⟩ := window_mem.mp hu
    unfold x at h1
    unfold y at h2
    have hu' : n-(n-u) = u := by omega
    rcases hc (n-u) (by omega) (by rwa [hu']) with h|⟨q,hq,hlt,hd⟩
    · exact mem_union_left _ (mem_image.mpr ⟨n-u,mem_inter.mpr ⟨h,mem_Ico.mpr (by omega)⟩,hu'⟩)
    · rw [hu'] at hd
      refine mem_union_right _ (mem_biUnion.mpr ⟨q,hq,?_⟩)
      unfold T
      rw [ite_eq_left (by omega : q ≤ 2*k)]
      exact mem_filter.mpr ⟨hu,hd⟩
  have hu : ((freeWindow P x y).card:ℝ) ≤ A.card + ∑ q ∈ Q, ((T q).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le))
  have hb : (∑ q ∈ Q, ((T q).card:ℝ)) ≤ 4*k*density P*load Q + 3*k*load (edge j k Q) := by
    unfold load
    rw [mul_sum,mul_sum,edge,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have h := hit_budget hP hj hr he hkp hq (hQ q hq)
    simpa [T,edge,hq,apply_ite Finset.card] using h
  have ha := load_lb (T := A) (x := 2*k) (by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_inter.mp ha).2
    omega)
  push_cast at ha
  have hd := (relative_window (x := x) (y := y) hP hj hr (by rwa [he])).1
  rw [he] at hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  change _ ≤ (k:ℝ)*(4*load A + _ + _)
  linarith only [ha,hb,hu,hd]

def reach (j C : ℕ) := (depthScale j+2)*(80*depthScale j*C+1)

/-- Covering a full prefix outside a bounded reciprocal reserve forces
a constant amount of distinct prime mass. -/
theorem joint_capacity {n j C : ℕ} {P Q R : Finset ℕ}
    (hP : ∀ q ∈ P, Nat.Prime q) (hQ : ∀ q ∈ Q, 0 < q)
    (hj : 0 < j) (hr : P.card+1 ≤ 2^j) (hC : 0 < C)
    (hn : 2^reach j C ≤ n) (hc : covered n P Q R (2^reach j C))
    (hR : load R ≤ C) : 1 ≤ 16*load Q := by
  let J := depthScale j
  let m := 80*J*C
  let k := fun i : ℕ => 2^((J+2)*(i+1))
  have hJ : 0 < J := by unfold J depthScale; positivity
  have hg : ∀ i t : ℕ, i < t → (2^J+1)*(2*k i) ≤ k t := by
    intro i t h
    calc
      _ ≤ 2^(J+1)*(2*k i) := by
        apply Nat.mul_le_mul_right
        rw [pow_succ]
        have : 0 < 2^J := by positivity
        omega
      _ = 2^((J+2)*(i+2)) := by
        unfold k
        rw [← mul_assoc,← pow_succ,← pow_add]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  let A := fun i => R ∩ Ico (k i) (2*k i)
  let T := fun i => edge j (k i) Q
  have ha : (∑ i ∈ range m, load (A i)) ≤ load R := by
    apply sum_load_le (fun _ _ => inter_subset_left)
    intro i _ t _ hit a ha b hb
    have h := (Nat.le_mul_of_pos_left _ (Nat.succ_pos (2^J))).trans (hg i t hit)
    exact (mem_Ico.mp (mem_inter.mp ha).2).2.trans_le (h.trans (mem_Ico.mp (mem_inter.mp hb).2).1)
  have ht : (∑ i ∈ range m, load (T i)) ≤ load Q := by
    apply sum_load_le (fun _ _ => filter_subset _ _)
    intro i _ t _ hit a ha b hb
    have h := (Nat.mul_le_mul_left _ (mem_filter.mp ha).2.1).trans (hg i t hit)
    exact Nat.lt_of_mul_lt_mul_left (h.trans_lt (mem_filter.mp hb).2.2)
  have hsum : (∑ _i ∈ range m, density P) ≤ ∑ i ∈ range m,
      (4*load (A i) + 8*density P*load Q + 6*load (T i)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have h1 : 2^J ≤ k i := Nat.pow_le_pow_right (by decide)
      (le_trans (by omega : J ≤ J+2) (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : 2*k i ≤ 2^reach j C :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos (2^J))).trans (hg i m hi')
    exact band_capacity hP hQ hj hr h1 h2 hn hc
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum (a := (6:ℝ)),sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul] at hsum
  have hd : 10*(C:ℝ) ≤ m*density P := by
    unfold m J
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (depth_density hP hj hr) (Nat.cast_nonneg (α := ℝ) C)]
  by_contra! h
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hC
  linarith only [ha,ht,hR,hsum,hd,h,hc',mul_lt_mul_of_pos_left h
    (by linarith : 0 < (m:ℝ)*density P)]

def misses (n : ℕ) (G : Finset ℕ) := ((range n).filter fun a => a^4 < n) \ G

/-- Each rejected offset receives one earlier selected blocker and
one actual common prime, even when several choices are available. -/
def routing (n : ℕ) (G : Finset ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ a ∈ misses n G, f a ∈ G ∧ f a < a ∧ (g a).Prime ∧
    g a ∣ n-f a ∧ g a ∣ n-a

theorem routing_exists {n : ℕ} {G : Finset ℕ} (hg : Anchored n G) :
    ∃ f g : ℕ → ℕ, routing n G f g := by
  have aux : ∀ a ∈ misses n G, ∃ c q : ℕ, c ∈ G ∧ c < a ∧ q.Prime ∧
      q ∣ n-c ∧ q ∣ n-a := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    obtain ⟨c,hc,hl,hn⟩ := hg.reject _ (mem_range.mp (mem_filter.mp h1).1) h2
    obtain ⟨q,hq,hd,hc'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact ⟨c,q,hc,hl,hq,hc',hd⟩
  choose! f g h using aux
  exact ⟨f,g,h⟩

/-- Selected offsets overloaded by assignments below the fourth root. -/
def busy (n : ℕ) (G : Finset ℕ) (f : ℕ → ℕ) (D : ℝ) :=
  overloaded (misses n G) G f D

/-- The actual prime labels of assignments to overloaded rough owners. -/
def used (n : ℕ) (G : Finset ℕ) (f g : ℕ → ℕ) (D : ℝ) (K : ℕ) :=
  ((misses n G).filter fun a =>
    f a ∈ busy n G f D \ earlyPool n K G).image g

def reserve (n : ℕ) (G : Finset ℕ) (f : ℕ → ℕ) (D : ℝ) :=
  G ∪ ((misses n G).filter fun a => f a ∉ insert 0 (busy n G f D))

theorem reserve_bound {n : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D : ℝ}
    (hf : routing n G f g) (hd : 0 ≤ D) :
    load (reserve n G f D) ≤ (1+D)*load G := by
  let V := (misses n G).filter fun a => f a ∉ insert 0 (busy n G f D)
  have hs : Disjoint G V := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_filter.mp h').1).2 h
  have h := assigned_cost (G := G) (f := f) (U := misses n G) hd
    (show V ⊆ misses n G from filter_subset _ _) (fun a ha =>
      ⟨(hf a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
  have he : load (reserve n G f D) = load G + load V := sum_union hs
  linarith

theorem routed_cover {n K M X : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} (D : ℝ)
    (hg : Anchored n G) (hf : routing n G f g) (hk : K ≤ M) (hx : X^4 ≤ n) :
    covered n (blockerPrimes n (earlyPool n M G))
      (used n G f g D K ∩ Ioc M X) (reserve n G f D) X := by
  intro a ha hfree
  by_cases h : a ∈ G
  · exact .inl (mem_union_left _ h)
  have hmiss : a ∈ misses n G := by
    have h4 := (Nat.pow_lt_pow_left ha (by decide : 4 ≠ 0)).trans_le hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_self_pow (by decide : 4 ≠ 0) a).trans_lt h4),h4⟩,h⟩
  obtain ⟨hc,hl,hp,hd,hu⟩ := hf a hmiss
  have hnot : f a ∉ earlyPool n M G := by
    intro he
    exact hfree _ (mem_biUnion.mpr ⟨f a,he,Nat.mem_primeFactors.mpr
      ⟨hp,hd,(Nat.sub_pos_of_lt (hg.bound _ hc)).ne'⟩⟩) hu
  have hq : M < g a := lt_of_not_ge fun hle =>
    hnot (mem_filter.mpr ⟨hc,.inr ⟨g a,hp,hle,hd⟩⟩)
  have hc' : M < f a := lt_of_not_ge fun hle => hnot (mem_filter.mpr ⟨hc,.inl hle⟩)
  by_cases hb : f a ∈ busy n G f D
  · have hdiff := Nat.dvd_sub hd hu
    have han := mem_range.mp (mem_filter.mp (mem_sdiff.mp hmiss).1).1
    rw [show n-f a-(n-a) = a-f a by omega] at hdiff
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hdiff
    have hsmall : f a ∉ earlyPool n K G := by
      intro he
      rcases (mem_filter.mp he).2 with h'|⟨p,hp',hpk,hpd⟩
      · omega
      · exact hnot (mem_filter.mpr ⟨hc,.inr ⟨p,hp',hpk.trans hk,hpd⟩⟩)
    exact .inr ⟨g a,mem_inter.mpr ⟨mem_image.mpr ⟨a,mem_filter.mpr
      ⟨hmiss,mem_sdiff.mpr ⟨hb,hsmall⟩⟩,rfl⟩,mem_Ioc.mpr ⟨hq,by omega⟩⟩,by omega,hu⟩
  · exact .inl (mem_union_right _ (mem_filter.mpr ⟨hmiss,by simp [hb]; omega⟩))

def nextCut (C s : ℕ) := reach (3*s+2) C

theorem prime_slice {n K s C : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D : ℝ}
    (hg : Anchored n G) (hf : routing n G f g) (hd : 0 ≤ D) (hc : 0 < C)
    (hb : (1+D)*load G ≤ C) (hk : K ≤ 2^s)
    (hl : (2^nextCut C s)^4 ≤ n) (hu : n ≤ 2^(2^s)) :
    1 ≤ 16*load (used n G f g D K ∩ Ioc (2^s) (2^nextCut C s)) := by
  have hcap := routed_cover D hg hf hk hl
  apply joint_capacity (j := 3*s+2) (C := C) _ _ (by omega) _ hc ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hl) hcap
    ((reserve_bound hf hd).trans hb)
  · intro q hq
    obtain ⟨c,_,h⟩ := mem_biUnion.mp hq
    exact Nat.prime_of_mem_primeFactors h
  · intro q hq
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_inter.mp hq).2).1
  · have h := pool_bits (H := earlyPool n (2^s) G) (L := 1) (m := 2^s)
      hg (filter_subset _ _) (by simpa)
    rw [one_mul] at h
    have h' := h.trans (Nat.mul_le_mul_left _ (early_size hg))
    rw [pow_add,pow_mul 2 3 s]
    have he : (2:ℕ)^(3*s) = (2^s)^3 := by rw [mul_comm 3 s,pow_mul]
    rw [← pow_mul,he]
    have h1 : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
    have h2 := Nat.pow_le_pow_right (i := 2) (j := 3) (by positivity : 0 < 2^s) (by decide)
    nlinarith

private theorem reach_le {t C : ℕ} (ht : 32 ≤ t) (hc : C ≤ 2^t) :
    nextCut C (2^t) ≤ 2^(8*t) := by
  let s := 2^t
  have hs : 1000000000 ≤ s := le_trans (by decide : 1000000000 ≤ 2^32)
    (Nat.pow_le_pow_right (by decide) ht)
  have h1 : depthScale (3*s+2) ≤ 1600*s^2 := by
    unfold depthScale
    have h := Nat.pow_le_pow_left (show 3*s+2 ≤ 4*s by omega) 2
    linarith only [h]
  have h2 : depthScale (3*s+2)+2 ≤ 2000*s^2 := by nlinarith
  have h3 : 80*depthScale (3*s+2)*C+1 ≤ 130000*s^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 80 h1) (show C ≤ s from hc)
    have : 1 ≤ s^3 := Nat.one_le_pow _ _ (by omega)
    linarith only [h,this]
  rw [mul_comm 8 t,pow_mul]
  refine (Nat.mul_le_mul h2 h3).trans ?_
  change _ ≤ s^8
  have h4 : 260000000 ≤ s^3 := le_trans (by omega : 260000000 ≤ s)
    (Nat.le_self_pow (by decide) _)
  linarith only [Nat.mul_le_mul_right (s^5) h4]

private theorem stack_room {t B : ℕ} (ht : 8 ≤ t) (hb : B ≤ t) :
    B*t < 2^(t-1) := by
  have h : t*t < 2^(t-1) := by
    clear hb
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [show t+1-1 = t-1+1 by omega,pow_succ]
      nlinarith
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) h

private theorem sum_separated_slices {n C t : ℕ} {Q : Finset ℕ}
    (ht : 32 ≤ t) (hct : C ≤ t) (hu : n ≤ 2^(2^(2^t)))
    (hs : ∀ s : ℕ, 2^t ≤ s → (2^nextCut C s)^4 ≤ n → n ≤ 2^(2^s) →
      1 ≤ 16*load (Q ∩ Ioc (2^s) (2^nextCut C s)))
    (r : ℕ) (hl : (2^(2^(8^r*t)))^4 ≤ n) :
    (r:ℝ) ≤ 16 * load (Q ∩ Ioc (2^(2^t)) (2^(2^(8^r*t)))) := by
  induction r with
  | zero => simp [load]
  | succ r ih =>
    let v := 8^r*t
    have hv : t ≤ v := Nat.le_mul_of_pos_left _ (by positivity)
    have hv' : v ≤ 8*v := by omega
    rw [pow_succ 8 r,mul_comm (8^r),mul_assoc] at hl ⊢
    have hpow : ∀ a b : ℕ, a ≤ b → 2^(2^a) ≤ 2^(2^b) :=
      fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
    have hsmall := ih ((Nat.pow_le_pow_left (hpow v (8*v) hv') 4).trans hl)
    have hreach := reach_le (show 32 ≤ v by omega)
      (hct.trans (hv.trans (Nat.lt_pow_self (by decide : 1 < 2)).le))
    have hnext := Nat.pow_le_pow_right (by decide : 0 < 2) hreach
    have hslice := hs (2^v) (Nat.pow_le_pow_right (by decide) hv)
      ((Nat.pow_le_pow_left hnext 4).trans hl) (hu.trans (Nat.pow_le_pow_right (by decide) (hpow t v hv)))
    let A := Q ∩ Ioc (2^(2^t)) (2^(2^v))
    let B := Q ∩ Ioc (2^(2^v)) (2^nextCut C (2^v))
    have hdj : Disjoint A B := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_Ioc.mp (mem_inter.mp hb).2).1.not_ge (mem_Ioc.mp (mem_inter.mp ha).2).2
    have hsub : A ∪ B ⊆ Q ∩ Ioc (2^(2^t)) (2^(2^(8*v))) := by
      intro a ha
      rcases mem_union.mp ha with h|h
      · obtain ⟨hm,he⟩ := mem_inter.mp h
        obtain ⟨h1,h2⟩ := mem_Ioc.mp he
        exact mem_inter.mpr ⟨hm,mem_Ioc.mpr ⟨h1,h2.trans (hpow _ _ hv')⟩⟩
      · obtain ⟨hm,he⟩ := mem_inter.mp h
        obtain ⟨h1,h2⟩ := mem_Ioc.mp he
        exact mem_inter.mpr ⟨hm,mem_Ioc.mpr ⟨(hpow _ _ hv).trans_lt h1,h2.trans hnext⟩⟩
    have he : load A + load B ≤ load (Q ∩ Ioc (2^(2^t)) (2^(2^(8*v)))) := by
      unfold load
      rw [← sum_union hdj]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    change (r:ℝ) ≤ 16*load A at hsmall
    change 1 ≤ 16*load B at hslice
    rw [Nat.cast_succ]
    change _ ≤ 16*load (Q ∩ Ioc (2^(2^t)) (2^(2^(8*v))))
    linarith only [hsmall,hslice,he]

theorem stack_slices {n K C t : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D : ℝ}
    (hg : Anchored n G) (hf : routing n G f g) (hd : 0 ≤ D) (hc : 0 < C)
    (hb : (1+D)*load G ≤ C) (hk : K ≤ 2^(2^t))
    (ht : 32 ≤ t) (hct : C ≤ t) (hu : n ≤ 2^(2^(2^t)))
    (r : ℕ) (hl : (2^(2^(8^r*t)))^4 ≤ n) :
    (r:ℝ) ≤ 16 * load (used n G f g D K ∩ Ioc (2^(2^t)) (2^(2^(8^r*t)))) := by
  apply sum_separated_slices ht hct hu _ r hl
  intro s hs
  exact prime_slice hg hf hd hc hb (hk.trans (Nat.pow_le_pow_right (by decide) hs))

def capacityThreshold (C r : ℕ) := 2^(2^(2^(32+C+8^r+2)))

private theorem tower_room {n C r : ℕ} (hn : capacityThreshold C r ≤ n) :
    ∃ t : ℕ, 32 ≤ t ∧ C ≤ t ∧ n ≤ 2^(2^(2^t)) ∧ (2^(2^(8^r*t)))^4 ≤ n := by
  let a := Nat.log 2 n
  let b := Nat.log 2 a
  let c := Nat.log 2 b
  let t := c+1
  have ha : 2^(2^(32+C+8^r+2)) ≤ a := Nat.le_log_of_pow_le (by decide) hn
  have hb : 2^(32+C+8^r+2) ≤ b := Nat.le_log_of_pow_le (by decide) ha
  have hc : 32+C+8^r+2 ≤ c := Nat.le_log_of_pow_le (by decide) hb
  have hpow : ∀ x y : ℕ, x ≤ y → 2^x ≤ 2^y := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have hr : 0 ≤ (8:ℕ)^r := Nat.zero_le _
  have hn0 : 0 < n := lt_of_lt_of_le (by unfold capacityThreshold; positivity) hn
  refine ⟨t,by unfold t; omega,by unfold t; omega,?_,?_⟩
  · have h1 : n < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : a < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h3 : b < 2^t := Nat.lt_pow_succ_log_self (by decide) _
    exact h1.le.trans (hpow _ _ (h2.trans_le (hpow _ _ h3)))
  · have h1 : 2^a ≤ n := Nat.pow_log_le_self _ hn0.ne'
    have h2 : 2^b ≤ a := Nat.pow_log_le_self _ (by have : 0 < a := lt_of_lt_of_le (by positivity) ha; omega)
    have h3 : 2^c ≤ b := Nat.pow_log_le_self _ (by have : 0 < b := lt_of_lt_of_le (by positivity) hb; omega)
    have h4 : (8^r+2)*t < 2^c := by
      simpa [t] using stack_room (t := c+1) (B := 8^r+2) (by omega) (by omega)
    rw [← pow_mul,show 2^(8^r*t)*4 = 2^(8^r*t+2) by rw [pow_add]; rfl]
    have h5 : 8^r*t+2 ≤ b := by rw [add_mul] at h4; unfold t at *; omega
    exact (hpow _ _ ((hpow _ _ h5).trans h2)).trans h1

/-- All primes are actually assigned. The lower bound holds for every
routing at the given endpoint. The roughness cutoff grows with n. -/
theorem forced_prime_mass {n C r : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D : ℝ}
    (hg : Anchored n G) (hf : routing n G f g) (hd : 0 ≤ D) (hc : 0 < C)
    (hb : (1+D)*load G ≤ C) (hn : capacityThreshold C r ≤ n) :
    ∃ K : ℕ, n ≤ 2^K ∧ (r:ℝ) ≤ 16*load (used n G f g D K) := by
  obtain ⟨t,ht,hct,hu,hl⟩ := tower_room hn
  refine ⟨2^(2^t),hu,?_⟩
  exact (stack_slices hg hf hd hc hb le_rfl ht hct hu r hl).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      inter_subset_left (fun _ _ _ => by positivity)) (by norm_num))

def assignedPrimes (n : ℕ) (G : Finset ℕ) (f g : ℕ → ℕ) (c : ℕ) :=
  ((misses n G).filter fun a => f a = c).image g

theorem assigned_spec {n c q : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ}
    (hf : routing n G f g) (hq : q ∈ assignedPrimes n G f g c) :
    c ∈ G ∧ q.Prime ∧ q ∣ n-c ∧ ∃ a ∉ G, c < a ∧ a^4 < n ∧
      q ∣ a-c ∧ f a = c ∧ g a = q := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  obtain ⟨hm,rfl⟩ := mem_filter.mp ha
  obtain ⟨hc,hl,hp,hd,hu⟩ := hf a hm
  obtain ⟨hr,hno⟩ := mem_sdiff.mp hm
  obtain ⟨hna,h4⟩ := mem_filter.mp hr
  have := mem_range.mp hna
  have h := Nat.dvd_sub hd hu
  rw [show n-f a-(n-a) = a-f a by omega] at h
  exact ⟨hc,hp,hd,a,hno,hl,h4,h,rfl,rfl⟩

theorem prime_accounting {n : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ}
    (hg : Anchored n G) (hf : routing n G f g) (H : Finset ℕ) :
    load (H.biUnion (assignedPrimes n G f g)) =
      ∑ c ∈ H, load (assignedPrimes n G f g c) := by
  apply sum_biUnion
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro q ha hb
  obtain ⟨h1,hq,hda,_⟩ := assigned_spec hf ha
  obtain ⟨h2,_,hdb,_⟩ := assigned_spec hf hb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hda,hdb⟩) (hg.pair _ h1 _ h2 hab)

/-- Apply a second test to the total reciprocal mass of distinct labels
per owner, after imposing the rejection-load test. -/
def heavyOwners (n : ℕ) (G : Finset ℕ) (f g : ℕ → ℕ) (D T : ℝ) (K : ℕ) :=
  (busy n G f D \ earlyPool n K G).filter fun c =>
    T < c * load (assignedPrimes n G f g c)

theorem heavy_spec {n K c : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D T : ℝ}
    (h : c ∈ heavyOwners n G f g D T K) :
    c ∈ G ∧ K < c ∧ (∀ q : ℕ, q.Prime → q ∣ n-c → K < q) ∧
    D < c * load ((misses n G).filter fun a => f a = c) ∧
    T < c * load (assignedPrimes n G f g c) := by
  obtain ⟨h,ht⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  obtain ⟨hc,_,hd⟩ := mem_filter.mp h1
  exact ⟨hc,lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨hc,.inl h⟩),
    fun q hp hq => lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨hc,.inr ⟨q,hp,h,hq⟩⟩),hd,ht⟩

theorem prune_light {n K : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D T : ℝ}
    (hg : Anchored n G) (hf : routing n G f g) (ht : 0 ≤ T) :
    load (used n G f g D K) ≤ T*load G +
      load ((heavyOwners n G f g D T K).biUnion (assignedPrimes n G f g)) := by
  let H := busy n G f D \ earlyPool n K G
  let A := assignedPrimes n G f g
  let B := heavyOwners n G f g D T K
  have he : used n G f g D K = H.biUnion A := by
    ext q
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨f a,hb,mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩⟩
    · intro h
      obtain ⟨c,hc,h⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hmm,rfl⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨hmm,hc⟩,rfl⟩
  have hs : B ⊆ H := filter_subset _ _
  have hu : H \ B ⊆ G := fun _ hc =>
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hc).1).1).1
  have hcost : (∑ c ∈ H \ B, load (A c)) ≤ T * load G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show load (H \ B) ≤ load G from
      sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)) ht)
    unfold load
    rw [mul_sum]
    apply sum_le_sum
    intro c hc
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    have hp := (mem_filter.mp (mem_sdiff.mp h1).1).2.1
    have hl : (c:ℝ)*load (A c) ≤ T := le_of_not_gt fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact hl
  rw [he,prime_accounting hg hf,prime_accounting hg hf]
  rw [← sum_sdiff hs]
  exact add_le_add hcost le_rfl

/-- Bounded selected mass forces unbounded reciprocal mass of *distinct*
assigned primes on owners passing both the rejection and prime mass tests.
The bound is pointwise and uniform over all assignment choices. -/
theorem joint_prime_escape (B M D T : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
      ∀ f g : ℕ → ℕ, routing n G f g →
        ∃ K : ℕ, n ≤ 2^K ∧ (M:ℝ) ≤
          load ((heavyOwners n G f g D T K).biUnion (assignedPrimes n G f g)) := by
  let C := (1+D)*B+1
  let r := 16*(T*B+M)
  refine ⟨capacityThreshold C r,?_⟩
  intro n hn G hg hb f g hf
  have hc : (1+(D:ℝ))*load G ≤ C := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+(D:ℝ))).trans ?_
    exact_mod_cast (Nat.le_succ ((1+D)*B))
  obtain ⟨K,hk,h⟩ := forced_prime_mass (r := r) hg hf (by positivity)
    (by unfold C; omega) hc hn
  refine ⟨K,hk,?_⟩
  unfold r at h
  push_cast at h
  linarith only [h,prune_light (K := K) (D := D) hg hf (Nat.cast_nonneg (α := ℝ) T),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) T)]

theorem delay_or_multiplicity {n K c A d : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ} {D : ℝ}
    (hf : routing n G f g)
    (h : c ∈ heavyOwners n G f g D ((A:ℝ)*d) K) :
    d < (assignedPrimes n G f g c).card ∨
      ∃ q ∈ assignedPrimes n G f g c, A*q < c := by
  by_contra! hh
  obtain ⟨hc,hl,_,_,ht⟩ := heavy_spec h
  let S := assignedPrimes n G f g c
  have he : (c:ℝ)*load S ≤ ∑ _q ∈ S, (A:ℝ) := by
    unfold load
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hp := (assigned_spec hf hq).2.1.pos
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact_mod_cast hh.2 q hq
  rw [sum_const,nsmul_eq_mul,mul_comm _ (A:ℝ)] at he
  exact ht.not_ge (he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh.1)
    (by positivity)))

#print axioms band_capacity
#print axioms joint_capacity
#print axioms routing_exists
#print axioms reserve_bound
#print axioms routed_cover
#print axioms prime_slice
#print axioms stack_slices
#print axioms forced_prime_mass
#print axioms assigned_spec
#print axioms prime_accounting
#print axioms heavy_spec
#print axioms prune_light
#print axioms joint_prime_escape
#print axioms delay_or_multiplicity

/-! ## Simultaneous deletion of prime labels and direct payments

First choose a common residual set of rejected offsets, independently
of any assignment. Remove all inexpensive isolated options globally.
After any assignment on the remaining offsets, repeat that deletion
using only labels actually assigned to each owner. -/

/-- S may contain any primes, including labels never assigned.
Only divisors at most the offset can have an earlier occurrence. -/
def remaining (n : ℕ) (G S : Finset ℕ) (K : ℕ) :=
  (misses n G).filter fun a =>
    (∀ c ∈ earlyPool n K G, Nat.Coprime (n-a) (n-c)) ∧
    ∀ q ∈ S, q ≤ a → ¬ q ∣ n-a

private theorem slice_after_deletion {n K s C Z : ℕ} {G S : Finset ℕ}
    (hg : Anchored n G) (hS : ∀ p ∈ S, Nat.Prime p)
    (hc : 0 < C) (hk : K ≤ 2^s) (hs : 0 < s)
    (hz : 2^nextCut C s ≤ Z)
    (hR : load G + load (remaining n G S K ∩ range Z) ≤ C)
    (hl : (2^nextCut C s)^4 ≤ n) (hu : n ≤ 2^(2^s)) :
    1 ≤ 16*load (S ∩ Ioc (2^s) (2^nextCut C s)) := by
  let M := 2^s
  let E := earlyPool n K G
  let P := blockerPrimes n E ∪ (Icc 1 M).filter Nat.Prime
  let R := G ∪ (remaining n G S K ∩ range Z)
  let X := 2^nextCut C s
  have hx : X ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) X).trans hl
  have hcap : covered n P (S ∩ Ioc M X) R X := by
    intro a ha hfree
    by_cases h : a ∈ G
    · exact .inl (mem_union_left _ h)
    by_cases hq : ∃ q ∈ S, q ≤ a ∧ q ∣ n-a
    · obtain ⟨q,hq,hqa,hd⟩ := hq
      have hp := hS q hq
      have ht : M < q := lt_of_not_ge fun he =>
        hfree q (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,he⟩,hp⟩)) hd
      exact .inr ⟨q,mem_inter.mpr ⟨hq,mem_Ioc.mpr ⟨ht,hqa.trans ha.le⟩⟩,hqa,hd⟩
    have hm : a ∈ misses n G := mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (ha.trans_le hx),(Nat.pow_lt_pow_left ha (by decide : 4 ≠ 0)).trans_le hl⟩,h⟩
    refine .inl (mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hm,?_,
      fun q hq' he hd => hq ⟨q,hq',he,hd⟩⟩,mem_range.mpr (ha.trans_le hz)⟩))
    intro c hc
    by_contra he
    obtain ⟨q,hp,hd,hc'⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    exact hfree q (mem_union_left _ (mem_biUnion.mpr ⟨c,hc,Nat.mem_primeFactors.mpr
      ⟨hp,hc',(Nat.sub_pos_of_lt (hg.bound _ (mem_filter.mp hc).1)).ne'⟩⟩)) hd
  have hd : Disjoint G (remaining n G S K ∩ range Z) := disjoint_left.mpr fun a ha h =>
    (mem_sdiff.mp (mem_filter.mp (mem_inter.mp h).1).1).2 ha
  have he : load R = load G + load (remaining n G S K ∩ range Z) := sum_union hd
  apply joint_capacity (j := 3*s+2) (C := C) _ _ (by omega) _ hc hx hcap (he.trans_le hR)
  · intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨c,_,h'⟩ := mem_biUnion.mp h
      exact Nat.prime_of_mem_primeFactors h'
    exact (mem_filter.mp h).2
  · exact fun p hp => (hS p (mem_inter.mp hp).1).pos
  · have h := pool_bits (H := E) (L := 1) (m := M) hg (filter_subset _ _) (by rw [one_mul]; exact hu)
    rw [one_mul] at h
    have h1 := h.trans (Nat.mul_le_mul_left _ (early_size (K := K) hg))
    have h2 : P.card ≤ M*(2*M+1)+M := by
      refine (card_union_le _ _).trans (Nat.add_le_add (h1.trans
        (Nat.mul_le_mul_left _ (by unfold M; omega))) ?_)
      simpa [Nat.card_Icc] using card_filter_le (Icc 1 M) Nat.Prime
    rw [pow_add,mul_comm 3 s,pow_mul]
    change P.card+1 ≤ M^3*4
    have hM : 2 ≤ M := Nat.le_self_pow (by omega) _
    clear * - h2 hM
    nlinarith [Nat.pow_le_pow_right (i := 2) (j := 3) (by omega : 0 < M) (by decide)]

/-- Direct and prime payments already fail on a much shorter prefix. -/
theorem early_mixed_escape (B M L F : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K s : ℕ, n ≤ 2^K ∧ K ≤ 2^s ∧ F ≤ s ∧ (2^(s^8))^4 ≤ n ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → load S ≤ L →
        (M:ℝ) < load (remaining n G S K ∩ range (2^s)) := by
  let C := B+M+1
  let r := 16*L+1
  refine ⟨capacityThreshold (C+F) (r+1),?_⟩
  intro n hn
  obtain ⟨t,ht,hct,hu,hbig⟩ := tower_room hn
  let K := 2^(2^t)
  let s := 2^(8^r*t)
  have ht' : t ≤ 8^r*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hK : K ≤ 2^s := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ht')
  have hs : F ≤ s := (show F ≤ 8^r*t by omega).trans (Nat.lt_two_pow_self.le)
  have hl : (2^(s^8))^4 ≤ n := by
    unfold s
    rw [← pow_mul 2 (8^r*t) 8]
    rw [pow_succ 8 r,show 8^r*8*t = 8^r*t*8 by ring] at hbig
    exact hbig
  have hsmall : (2^s)^4 ≤ n := (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (by decide : 8 ≠ 0) s)) _).trans hl
  refine ⟨K,s,hu,hK,hs,hl,?_⟩
  intro G hg hb S hS hL
  by_contra! h
  have hR : load G + load (remaining n G S K ∩ range (2^s)) ≤ C := by
    unfold C
    push_cast
    linarith
  have hsum := sum_separated_slices (n := (2^s)^4) (C := C) (Q := S) ht (by omega) (hsmall.trans hu) (by
    intro v hv h1 _
    exact slice_after_deletion hg hS (by unfold C; omega)
      (Nat.pow_le_pow_right (by decide) hv) (lt_of_lt_of_le (by positivity) hv)
      (le_of_not_gt fun hh => h1.not_gt (Nat.pow_lt_pow_left hh (by decide : 4 ≠ 0))) hR (h1.trans hsmall)
      (hu.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hv)))) r le_rfl
  have hle : (r:ℝ) ≤ 16*load S := hsum.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun _ _ _ => by positivity)) (by norm_num))
  unfold r at hle
  push_cast at hle
  linarith

/-- No mixture of bounded prime prices and bounded direct payments
covers all the rejections below the fourth root. The same cutoff works
for every deletion set S, however it is chosen at this endpoint. -/
theorem mixed_escape (B M L : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, n ≤ 2^K ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → load S ≤ L →
        (M:ℝ) < load (remaining n G S K) := by
  obtain ⟨N,hN⟩ := early_mixed_escape B M L 0
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,s,hk,_,_,_,hh⟩ := hN n hn
  refine ⟨K,hk,?_⟩
  intro G hg hb S hS hL
  exact (hh G hg hb S hS hL).trans_le
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => by positivity))


/-- Strictly larger labels within a factor 1 + 1/h for positive h. -/
def neighbors (P : Finset ℕ) (h q : ℕ) :=
  P.filter fun p => q < p ∧ h*p ≤ (h+1)*q

def isolated (P : Finset ℕ) (A c h d : ℕ) :=
  P.filter fun q => c ≤ A*q ∧ (neighbors P h q).card < d

private theorem cluster_bound {h d : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, 0 < q) (hs : ∀ q ∈ S, (neighbors S h q).card < d) :
    ∀ x : ℕ, (∀ q ∈ S, x ≤ q) → (x:ℝ)*load S ≤ (h+1:ℝ)*d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he,load]; positivity
    let q := S.min' he
    have hq : q ∈ S := min'_mem _ _
    have hmin : ∀ p ∈ S, q ≤ p := fun p h => min'_le _ _ h
    let U := S.filter fun p => h*p ≤ (h+1)*q
    let V := S \ U
    have hqu : q ∈ U := mem_filter.mpr ⟨hq,by rw [add_mul,one_mul]; omega⟩
    have hu : U.card ≤ d := by
      have hsub : U ⊆ insert q (neighbors S h q) := by
        intro p h
        obtain ⟨ha,hb⟩ := mem_filter.mp h
        rcases (hmin p ha).eq_or_lt with he'|hl
        · exact mem_insert.mpr (.inl he'.symm)
        exact mem_insert_of_mem (mem_filter.mpr ⟨ha,hl,hb⟩)
      exact ((card_le_card hsub).trans (card_insert_le _ _)).trans (hs q hq)
    have hu' : (q:ℝ)*load U ≤ d := by
      unfold load
      rw [mul_sum]
      calc
        _ ≤ ∑ _p ∈ U, (1:ℝ) := by
          apply sum_le_sum
          intro p h
          have hh := (mem_filter.mp h).1
          have := hp p hh
          rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
          exact_mod_cast hmin p hh
        _ ≤ _ := by simpa using (show (U.card:ℝ) ≤ d by exact_mod_cast hu)
    have hv : V ⊂ S := ⟨sdiff_subset,fun he' => (mem_sdiff.mp (he' hq)).2 hqu⟩
    have hv' : (q:ℝ)*load V ≤ h*d := by
      rcases V.eq_empty_or_nonempty with he'|hne
      · simp [he',load]; positivity
      let p := V.min' hne
      have hpp : p ∈ V := min'_mem _ _
      have hgt : (h+1)*q < h*p := lt_of_not_ge fun hh =>
        (mem_sdiff.mp hpp).2 (mem_filter.mpr ⟨hv.1 hpp,hh⟩)
      have hupp := ih V hv (fun _ ha => hp _ (hv.1 ha)) (fun z hz =>
        lt_of_le_of_lt (card_le_card (filter_subset_filter _ hv.1)) (hs z (hv.1 hz)))
        p (fun z hz => min'_le _ _ hz)
      have hpos : 0 ≤ load V := sum_nonneg fun _ _ => by positivity
      have hineq : (h+1:ℝ)*q ≤ h*p := by exact_mod_cast hgt.le
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < h+1)
      linarith only [mul_le_mul_of_nonneg_right hineq hpos,
        mul_le_mul_of_nonneg_left hupp (Nat.cast_nonneg (α := ℝ) h)]
    have heq : load V + load U = load S := sum_sdiff (filter_subset _ _)
    rw [← heq]
    refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hx q hq : (x:ℝ) ≤ q)
      (show 0 ≤ load V + load U from heq.symm ▸ (show 0 ≤ load S from
        sum_nonneg fun _ _ => by positivity))) ?_
    linarith only [hu',hv']

/-- The isolated labels can be paid for at bounded cost per owner,
even if the number of distinct factors is arbitrarily large. -/
theorem isolated_price {P : Finset ℕ} (hp : ∀ q ∈ P, 0 < q)
    {c : ℕ} (hc : 0 < c) (A h d : ℕ) :
    load (isolated P A c h d) ≤ ((A:ℝ)*(h+1)*d)*(1/c) := by
  let S := isolated P A c h d
  rcases S.eq_empty_or_nonempty with he|he
  · change load S ≤ _
    rw [he]
    simp only [load,sum_empty]
    positivity
  let q := S.min' he
  have hq : q ∈ S := min'_mem _ _
  have hle : (c:ℝ) ≤ (A:ℝ)*q := by exact_mod_cast (mem_filter.mp hq).2.1
  have h := cluster_bound (S := S) (h := h) (d := d)
    (fun _ hz => hp _ (mem_filter.mp hz).1) (fun p hz =>
      lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show S ⊆ P from filter_subset _ _)))
        (mem_filter.mp hz).2.2) q (fun p hz => min'_le _ _ hz)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  change load S * (c:ℝ) ≤ _
  have hs : 0 ≤ load S := sum_nonneg fun _ _ => by positivity
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A),
    mul_le_mul_of_nonneg_left hle hs]

def exceptions (n : ℕ) (G : Finset ℕ) (A h d : ℕ) :=
  (G.erase 0).biUnion fun c => isolated (n-c).primeFactors A c h d

private theorem load_union (U V : Finset ℕ) : load (U ∪ V) ≤ load U + load V := by
  have h : 0 ≤ load (U ∩ V) := sum_nonneg fun _ _ => by positivity
  exact le_trans (le_add_of_nonneg_right h) (le_of_eq sum_union_inter)

private theorem load_union_family (G : Finset ℕ) (F : ℕ → Finset ℕ) :
    load (G.biUnion F) ≤ ∑ c ∈ G, load (F c) := by
  induction G using Finset.induction_on with
  | empty => simp [load]
  | @insert c G hc ih =>
    rw [biUnion_insert,sum_insert hc]
    exact (load_union _ _).trans (add_le_add le_rfl ih)

theorem exception_price (n : ℕ) (G : Finset ℕ) (A h d : ℕ) :
    load (exceptions n G A h d) ≤ (A:ℝ)*(h+1)*d*load G := by
  have he : load (G.erase 0) ≤ load G :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ A*(h+1:ℝ)*d))
  unfold load exceptions
  rw [mul_sum]
  refine (load_union_family (G.erase 0) (fun c => isolated (n-c).primeFactors A c h d)).trans ?_
  apply sum_le_sum
  intro c hc
  exact isolated_price (fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos)
    (Nat.pos_of_ne_zero (mem_erase.mp hc).1) A h d

/-- Every possible shared prime at the rejected offset faces the
same restriction, without first fixing an assignment. -/
def constrained (n : ℕ) (G : Finset ℕ) (K A h d a : ℕ) : Prop :=
  ∀ c ∈ G, c < a → ∀ q : ℕ, q.Prime → q ∣ n-c → q ∣ n-a →
    K < c ∧ (∀ p : ℕ, p.Prime → p ∣ n-c → K < p) ∧
    (A*q < c ∨ d ≤ (neighbors (n-c).primeFactors h q).card)

theorem remaining_constrained {n K A h d a : ℕ} {G S : Finset ℕ}
    (hg : Anchored n G) (hs : exceptions n G A h d ⊆ S)
    (ha : a ∈ remaining n G S K) : constrained n G K A h d a := by
  obtain ⟨hm,he,hf⟩ := mem_filter.mp ha
  have han := mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
  intro c hc hca q hp hd hu
  have hne : c ∉ earlyPool n K G := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hp,hu,hd⟩) (he c h)
  have hck : K < c := lt_of_not_ge fun h => hne (mem_filter.mpr ⟨hc,.inl h⟩)
  refine ⟨hck,fun p hpr hpd => lt_of_not_ge fun h =>
    hne (mem_filter.mpr ⟨hc,.inr ⟨p,hpr,h,hpd⟩⟩),?_⟩
  by_contra! h
  have hq : q ∈ (n-c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hd,(Nat.sub_pos_of_lt (hg.bound _ hc)).ne'⟩
  have hsub := Nat.dvd_sub hd hu
  rw [show n-c-(n-a) = a-c by omega] at hsub
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hca) hsub
  exact hf q (hs (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨by omega,hc⟩,
    mem_filter.mpr ⟨hq,h⟩⟩)) (by omega) hu

def hardSet (n : ℕ) (G : Finset ℕ) (K A h d : ℕ) :=
  remaining n G (exceptions n G A h d) K

def labelsAt (U : Finset ℕ) (f g : ℕ → ℕ) (c : ℕ) :=
  (U.filter fun a => f a = c).image g

def retained (U : Finset ℕ) (f g : ℕ → ℕ) (A h d c : ℕ) :=
  labelsAt U f g c \ isolated (labelsAt U f g c) A c h d

def intense (U G : Finset ℕ) (f g : ℕ → ℕ) (D T : ℕ) :=
  (overloaded U G f D).filter fun c => (T:ℝ) < c * load (labelsAt U f g c)

/-- Keep only delayed or locally clustered labels on owners passing both
tests within U. The neighboring labels need not themselves be retained. -/
def critical (U G : Finset ℕ) (f g : ℕ → ℕ) (A h d D T : ℕ) :=
  (intense U G f g D T).biUnion (retained U f g A h d)

private theorem within_label {n c q : ℕ} {G U : Finset ℕ} {f g : ℕ → ℕ}
    (hu : U ⊆ misses n G) (hq : q ∈ labelsAt U f g c) :
    q ∈ assignedPrimes n G f g c :=
  image_mono g (filter_subset_filter _ hu) hq

theorem critical_spec {n K A h d D T q : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ}
    (hf : routing n G f g) (hq : q ∈ critical (hardSet n G K A h d) G f g A h d D T) :
    let U := hardSet n G K A h d
    ∃ c ∈ G, ∃ a ∈ U, f a = c ∧ g a = q ∧ q.Prime ∧ q ∣ n-c ∧
      (D:ℝ) < c * load (U.filter fun z => f z = c) ∧
      (T:ℝ) < c * load (labelsAt U f g c) ∧
      (A*q < c ∨ d ≤ (neighbors (labelsAt U f g c) h q).card) := by
  intro U
  obtain ⟨c,hc,hq⟩ := mem_biUnion.mp hq
  obtain ⟨hc,ht⟩ := mem_filter.mp hc
  obtain ⟨hc,_,hd⟩ := mem_filter.mp hc
  obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
  obtain ⟨a,ha,he⟩ := mem_image.mp hq
  obtain ⟨ha,hfa⟩ := mem_filter.mp ha
  have hu : U ⊆ misses n G := filter_subset _ _
  obtain ⟨_,hpr,hdiv,_⟩ := assigned_spec hf (within_label hu hq)
  refine ⟨c,hc,a,ha,hfa,he,hpr,hdiv,hd,ht,?_⟩
  by_contra! hh
  exact hnot (mem_filter.mpr ⟨hq,hh⟩)

private theorem label_price {G U : Finset ℕ} {F : ℕ → Finset ℕ} {L : ℝ}
    (hl : 0 ≤ L) (hu : U ⊆ G)
    (h : ∀ c ∈ U, load (F c) ≤ L * (1/c)) :
    load (U.biUnion F) ≤ L * load G := by
  refine (load_union_family _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show load U ≤ load G from
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)) hl)
  unfold load
  rw [mul_sum]
  exact sum_le_sum h

private theorem all_labels_bound {n A h d D T : ℕ} {G U : Finset ℕ} {f g : ℕ → ℕ}
    (hf : routing n G f g) (hu : U ⊆ misses n G) :
    load ((overloaded U G f D).biUnion (labelsAt U f g)) ≤
      ((T:ℝ)+A*(h+1:ℝ)*d)*load G + load (critical U G f g A h d D T) := by
  let O := overloaded U G f (D:ℝ)
  let I := intense U G f g D T
  let F := labelsAt U f g
  let J := fun c => isolated (F c) A c h d
  have ho : O ⊆ G := filter_subset _ _
  have hi : I ⊆ O := filter_subset _ _
  have h1 : load ((O \ I).biUnion F) ≤ T*load G := by
    apply label_price (by positivity) (Subset.trans sdiff_subset ho)
    intro c hc
    obtain ⟨hc,he⟩ := mem_sdiff.mp hc
    have hp := (mem_filter.mp hc).2.1
    have ht : (c:ℝ)*load (F c) ≤ T := le_of_not_gt fun h => he (mem_filter.mpr ⟨hc,h⟩)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact ht
  have h2 : load (I.biUnion J) ≤ (A:ℝ)*(h+1)*d*load G := by
    apply label_price (by positivity) (hi.trans ho)
    intro c hc
    exact isolated_price (fun q hq => (assigned_spec hf (within_label hu hq)).2.1.pos)
      (mem_filter.mp (hi hc)).2.1 A h d
  let Q := critical U G f g A h d D T
  have hs : O.biUnion F ⊆ ((O \ I).biUnion F ∪ I.biUnion J) ∪ Q := by
    intro q hq
    obtain ⟨c,hc,hq⟩ := mem_biUnion.mp hq
    by_cases he : c ∈ I
    · by_cases hj : q ∈ J c
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨c,he,hj⟩))
      exact mem_union_right _ (mem_biUnion.mpr ⟨c,he,mem_sdiff.mpr ⟨hq,hj⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hc,he⟩,hq⟩))
  rw [add_mul]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((load_union _ _).trans (add_le_add ((load_union _ _).trans (add_le_add h1 h2)) le_rfl))

/-- Both overload tests use only demands below the early cutoff. -/
theorem early_robust_escape (B M A h d D T F : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K s : ℕ, n ≤ 2^K ∧ K ≤ 2^s ∧ F ≤ s ∧ (2^(s^8))^4 ≤ n ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d ∩ range (2^s)
        (M:ℝ) < load U ∧ (∀ a ∈ U, constrained n G K A h d a) ∧
        ∀ f g : ℕ → ℕ, routing n G f g → (M:ℝ) < load (critical U G f g A h d D T) := by
  let W := A*(h+1)*d
  let L := W*B + ((T+W)*B+M)
  obtain ⟨N,hN⟩ := early_mixed_escape B (M+D*B) L F
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,s,hk,hu,hf,hl,hforce⟩ := hN n hn
  refine ⟨K,s,hk,hu,hf,hl,?_⟩
  intro G hg hb U
  let E := exceptions n G A h d
  have hE : ∀ q ∈ E, Nat.Prime q := by
    intro q hq
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hq
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hh).1
  have he : load E ≤ (W:ℝ)*B := by
    unfold W
    push_cast
    exact (exception_price n G A h d).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hu : U ⊆ misses n G := inter_subset_left.trans (filter_subset _ _)
  have hU : ∀ a ∈ U, constrained n G K A h d a :=
    fun _ ha => remaining_constrained hg (Subset.refl E) (mem_inter.mp ha).1
  refine ⟨?_,hU,?_⟩
  · have hl : (W:ℝ)*B ≤ L := by exact_mod_cast Nat.le_add_right (W*B) ((T+W)*B+M)
    have h := hforce G hg hb E hE (he.trans hl)
    exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right M (D*B)) h
  intro f g hf
  by_contra! hlow
  let O := overloaded U G f D
  let Q := O.biUnion (labelsAt U f g)
  have hq : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    obtain ⟨_,_,hq⟩ := mem_biUnion.mp hq
    exact (assigned_spec hf (within_label hu hq)).2.1
  have hprice : load (E ∪ Q) ≤ L := by
    have h1 := all_labels_bound (A := A) (h := h) (d := d) (D := D) (T := T) hf hu
    refine (load_union E Q).trans (add_le_add he (h1.trans
      (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hlow)) |>.trans ?_)
    unfold L W
    push_cast
    exact le_rfl
  let V := remaining n G (E ∪ Q) K ∩ range (2^s)
  have hv : V ⊆ U := by
    intro a ha
    refine mem_inter.mpr ⟨?_,(mem_inter.mp ha).2⟩
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp (mem_inter.mp ha).1
    exact mem_filter.mpr ⟨hm,h1,fun q hq => h2 q (mem_union_left _ hq)⟩
  have hsmall : load V ≤ (D:ℝ)*load G := by
    apply assigned_cost (f := f) (by positivity) hv
    intro a ha
    obtain ⟨hc,hca,hp,hd',hga⟩ := hf a (hu (hv ha))
    have hck := (hU a (hv ha) _ hc hca _ hp hd' hga).1
    refine ⟨hc,?_⟩
    intro hbad
    rcases mem_insert.mp hbad with hz|ho
    · omega
    have hmem : g a ∈ Q := mem_biUnion.mpr ⟨f a,ho,mem_image.mpr
      ⟨a,mem_filter.mpr ⟨hv ha,rfl⟩,rfl⟩⟩
    have hdiff := Nat.dvd_sub hd' hga
    have := hg.bound _ hc
    have := mem_range.mp (mem_filter.mp (mem_sdiff.mp (hu (hv ha))).1).1
    rw [show n-f a-(n-a) = a-f a by omega] at hdiff
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hca) hdiff
    exact (mem_filter.mp (mem_inter.mp ha).1).2.2 _ (mem_union_right _ hmem) (by omega) hga
  have hl : ((M+D*B:ℕ):ℝ) < load V :=
    hforce G hg hb _ (fun q hq' => (mem_union.mp hq').elim (hE q) (hq q)) hprice
  push_cast at hl
  linarith only [hl,hsmall,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) M]

private theorem load_inclusion {U V : Finset ℕ} (hs : U ⊆ V) : load U ≤ load V :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem critical_mono {U V : Finset ℕ} (hs : U ⊆ V) (G : Finset ℕ) (f g : ℕ → ℕ)
    (A h d D T : ℕ) : critical U G f g A h d D T ⊆ critical V G f g A h d D T := by
  intro q hq
  obtain ⟨c,hc,hr⟩ := mem_biUnion.mp hq
  have hu : (U.filter fun a => f a = c) ⊆ (V.filter fun a => f a = c) :=
    filter_subset_filter _ hs
  have hl : labelsAt U f g c ⊆ labelsAt V f g c := image_mono _ hu
  refine mem_biUnion.mpr ⟨c,?_,?_⟩
  · obtain ⟨hc,ht⟩ := mem_filter.mp hc
    obtain ⟨hg,hp,hd⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg,hp,hd.trans_le
      (mul_le_mul_of_nonneg_left (load_inclusion hu) (by positivity))⟩,
      ht.trans_le (mul_le_mul_of_nonneg_left (load_inclusion hl) (by positivity))⟩
  obtain ⟨hm,hi⟩ := mem_sdiff.mp hr
  refine mem_sdiff.mpr ⟨hl hm,fun he => hi ?_⟩
  obtain ⟨_,hh,hd⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hm,hh,lt_of_le_of_lt (card_le_card (filter_subset_filter _ hl)) hd⟩

/-- The same family works against all assignments. Both overload tests
are computed using this family alone. -/
theorem robust_escape (B M A h d D T : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, n ≤ 2^K ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d
        (M:ℝ) < load U ∧ (∀ a ∈ U, constrained n G K A h d a) ∧
        ∀ f g : ℕ → ℕ, routing n G f g → (M:ℝ) < load (critical U G f g A h d D T) := by
  obtain ⟨N,hN⟩ := early_robust_escape B M A h d D T 0
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,s,hk,_,_,_,hh⟩ := hN n hn
  refine ⟨K,hk,?_⟩
  intro G hg hb U
  obtain ⟨hl,_,hr⟩ := hh G hg hb
  refine ⟨hl.trans_le (load_inclusion inter_subset_left),?_,?_⟩
  · exact fun _ ha => remaining_constrained hg (Subset.refl _) ha
  intro f g hf
  exact (hr f g hf).trans_le (load_inclusion (critical_mono inter_subset_left G f g A h d D T))

/-- A label is available only through a strictly earlier selected offset. -/
def availablePrime (n : ℕ) (G : Finset ℕ) (a q : ℕ) : Prop :=
  ∃ c ∈ G, c < a ∧ Nat.Prime q ∧ q ∣ n-c ∧ q ∣ n-a

def irredundant (n : ℕ) (G U : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ q ∈ U.image g, ∃ a ∈ U, g a = q ∧
    ∀ p ∈ U.image g, availablePrime n G a p → p = q

theorem private_routing {n : ℕ} {G U : Finset ℕ} (hg : Anchored n G)
    (hu : U ⊆ misses n G) :
    ∃ f g : ℕ → ℕ, routing n G f g ∧ irredundant n G U g := by
  obtain ⟨f,g,hf⟩ := routing_exists hg
  let covers := fun S : Finset ℕ => ∀ a ∈ U, ∃ q ∈ S, availablePrime n G a q
  let F := (U.image g).powerset.filter covers
  have h0 : U.image g ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    intro a ha
    exact ⟨g a,mem_image_of_mem g ha,f a,hf a (hu ha)⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image F Finset.card ⟨_,h0⟩
  obtain ⟨hsub,hcov⟩ := mem_filter.mp hs
  have h : ∀ a ∈ misses n G, ∃ q c : ℕ, (a ∈ U → q ∈ S) ∧
      c ∈ G ∧ c < a ∧ q.Prime ∧ q ∣ n-c ∧ q ∣ n-a := by
    intro a ha
    by_cases he : a ∈ U
    · obtain ⟨q,hq,c,hc⟩ := hcov a he
      exact ⟨q,c,fun _ => hq,hc⟩
    exact ⟨g a,f a,fun h => (he h).elim,hf a ha⟩
  choose! v u hv using h
  have hvS : U.image v ⊆ S := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact (hv a (hu ha)).1 ha
  refine ⟨u,v,fun a ha => (hv a ha).2,?_⟩
  intro q hq
  have hbad : ¬ covers (S.erase q) := by
    intro hc
    have hle := hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset q S).trans (mem_powerset.mp hsub)),hc⟩ : S.erase q ∈ F)
    exact (card_lt_card (erase_ssubset (hvS hq))).not_ge hle
  unfold covers at hbad
  push Not at hbad
  obtain ⟨a,ha,hpr⟩ := hbad
  have hone : ∀ p ∈ U.image v, availablePrime n G a p → p = q := by
    intro p hp hpa
    exact by_contra fun hne => hpr p (mem_erase.mpr ⟨hne,hvS hp⟩) hpa
  exact ⟨a,ha,hone _ (mem_image_of_mem v ha) ⟨u a,(hv a (hu ha)).2⟩,hone⟩

theorem private_escape (B M A h d D T : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, n ≤ 2^K ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d
        ∃ f g : ℕ → ℕ, routing n G f g ∧ irredundant n G U g ∧
          (M:ℝ) < load (critical U G f g A h d D T) := by
  obtain ⟨N,hN⟩ := robust_escape B M A h d D T
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,hk,h⟩ := hN n hn
  refine ⟨K,hk,?_⟩
  intro G hg hb U
  obtain ⟨f,g,hf,hir⟩ := private_routing hg (show U ⊆ misses n G from filter_subset _ _)
  exact ⟨f,g,hf,hir,(h G hg hb).2.2 f g hf⟩

/-- For labels of a common owner, private demands separate the divisibility
patterns even when the same prime covers other rows elsewhere. -/
theorem private_hit {n c q : ℕ} {G U : Finset ℕ} {f g : ℕ → ℕ}
    (hg : Anchored n G) (hf : routing n G f g) (hu : U ⊆ misses n G)
    (hi : irredundant n G U g) (hq : q ∈ labelsAt U f g c) :
    ∃ a ∈ U, c < a ∧ f a = c ∧ g a = q ∧
      ∀ p ∈ labelsAt U f g c, p ∣ n-a ↔ p = q := by
  have hsub : labelsAt U f g c ⊆ U.image g := image_mono _ (filter_subset _ _)
  obtain ⟨a,ha,hg',ha'⟩ := hi q (hsub hq)
  obtain ⟨hc,hp,hd,_⟩ := assigned_spec hf (within_label hu hq)
  obtain ⟨hs,hlt,_,hd',hu'⟩ := hf a (hu ha)
  rw [hg'] at hd' hu'
  have he : f a = c := by
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hp,hd',hd⟩) (hg.pair _ hs _ hc h)
  rw [he] at hlt
  refine ⟨a,ha,hlt,he,hg',?_⟩
  intro p hm
  obtain ⟨_,hp',hdp,_⟩ := assigned_spec hf (within_label hu hm)
  exact ⟨fun h => ha' p (hsub hm) ⟨c,hc,hlt,hp',hdp,h⟩,fun h => h.symm ▸ hu'⟩

/-- A critical prime forces a long earlier row or a tight cluster
with an explicit multiplicative cost at the same selected offset. -/
theorem row_or_cluster {n K A h d D T q : ℕ} {G : Finset ℕ} {f g : ℕ → ℕ}
    (hg : Anchored n G) (hf : routing n G f g)
    (hq : q ∈ critical (hardSet n G K A h d) G f g A h d D T) :
    let U := hardSet n G K A h d
    ∃ c ∈ G, q ∈ labelsAt U f g c ∧
      (A ≤ (earlierRow c q).card ∨
        ∃ P ⊆ labelsAt U f g c, d+1 ≤ P.card ∧ q ∈ P ∧
          (∀ p ∈ P, q ≤ p ∧ h*p ≤ (h+1)*q) ∧
          (∏ p ∈ P, p) ∣ n-c ∧ q^(d+1) ≤ n-c) := by
  intro U
  obtain ⟨c,hc,a,ha,he,he',hp,_,_,_,hor⟩ := critical_spec hf hq
  have hmm : q ∈ labelsAt U f g c := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩,he'⟩
  refine ⟨c,hc,hmm,?_⟩
  rcases hor with hl|hl
  · exact .inl (by rw [earlierRow_card c hp]; exact (Nat.le_div_iff_mul_le hp.pos).mpr hl.le)
  right
  let F := labelsAt U f g c
  let P := insert q (neighbors F h q)
  have hsub : P ⊆ F := insert_subset hmm (filter_subset _ _)
  have hsize : d+1 ≤ P.card := by
    have hnot : q ∉ neighbors F h q := fun h => (mem_filter.mp h).2.1.false
    unfold P
    rw [card_insert_of_notMem hnot]
    exact Nat.succ_le_succ hl
  have hbounds : ∀ p ∈ P, q ≤ p ∧ h*p ≤ (h+1)*q := by
    intro p hm
    rcases mem_insert.mp hm with h'|h'
    · subst p
      rw [add_mul,one_mul]
      omega
    exact ⟨(mem_filter.mp h').2.1.le,(mem_filter.mp h').2.2⟩
  have hpos := Nat.sub_pos_of_lt (hg.bound _ hc)
  have hs : P ⊆ (n-c).primeFactors := by
    intro p hm
    obtain ⟨_,hpr,hd,_⟩ := assigned_spec hf
      (within_label (show U ⊆ misses n G from filter_subset _ _) (hsub hm))
    exact Nat.mem_primeFactors.mpr ⟨hpr,hd,hpos.ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _)
  refine ⟨P,hsub,hsize,mem_insert_self _ _,hbounds,hd,?_⟩
  calc
    _ ≤ q^P.card := Nat.pow_le_pow_right hp.pos hsize
    _ = ∏ _p ∈ P, q := (prod_const _).symm
    _ ≤ ∏ p ∈ P, p := prod_le_prod fun p hm => (hbounds p hm).1
    _ ≤ _ := Nat.le_of_dvd hpos hd


#print axioms mixed_escape
#print axioms isolated_price
#print axioms exception_price
#print axioms remaining_constrained
#print axioms critical_spec
#print axioms robust_escape
#print axioms private_routing
#print axioms private_escape
#print axioms private_hit
#print axioms row_or_cluster

/-! ## Long delays and tight clusters in a bounded prefix

Use a narrow interval of primes Q, then choose a larger prime B
avoiding the few additive relations that allow early row survivors.
Outside Q and B, force residue one. The only possible survivors after
offset one are shifted smooth numbers. Powers of B supply witnesses.
This construction controls a prefix, with no control of the remaining
mass up to the fourth root. -/

private def primesTo (x : ℕ) := (Icc 1 x).filter Nat.Prime

private theorem abundant {j r : ℕ} (hj : 64 ≤ j) (_hr : 1 ≤ r) (hu : r ≤ 3) :
    let N := 2^j
    j*N^r < (primesTo (N^(r+1))).card := by
  intro N
  let X := N^(r+1)
  let P := primesTo X
  have h1 : freePrefix P X ⊆ {1} := by
    intro a ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    rw [mem_singleton]
    by_contra he
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    exact hf q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,(Nat.le_of_dvd hl hd).trans hu⟩,hq⟩) hd
  have h := prime_supply (J := j*(r+1)) (P := P) (by nlinarith)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [pow_mul] at h
  change X ≤ 4*(j*(r+1))*((freePrefix P X).card+P.card) at h
  have hs := card_le_card h1
  rw [card_singleton] at hs
  by_contra! he
  change P.card ≤ j*N^r at he
  have hn : 0 < N^r := by unfold N; positivity
  have h2 := Nat.mul_le_mul (show 4*(j*(r+1)) ≤ 16*j by nlinarith)
    (show (freePrefix P X).card+P.card ≤ (j+1)*N^r by rw [add_mul,one_mul]; omega)
  have h3 : 16*j*(j+1) < N := by
    have he := exp_room j hj
    unfold N
    nlinarith [Nat.mul_le_mul_left (j*j) hj]
  have h4 := Nat.mul_lt_mul_of_pos_right h3 hn
  unfold X at h h2
  rw [pow_succ] at h h2
  linarith only [h,h2,h4]


private theorem bunch {j d : ℕ} (hj : 64 ≤ j) (hd : d+2 ≤ j) :
    let N := 2^j
    ∃ Q : Finset ℕ, Q.card = d ∧ (∀ q ∈ Q, q.Prime ∧ N^2 < q ∧ q ≤ N^3) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p < q+N := by
  intro N
  let P := primesTo (N^3)
  let F := fun i => P.filter fun q => N^2 < q ∧ q/N = i
  have h : ∃ i, d ≤ (F i).card := by
    by_contra! hn
    have hs : P ⊆ range (N^2+1) ∪ (range (N^2+1)).biUnion F := by
      intro q hq
      have hu := (mem_Icc.mp (mem_filter.mp hq).1).2
      by_cases he : N^2 < q
      · have hp : 0 < N := by unfold N; positivity
        have hl : q/N < N^2+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by
          rw [add_mul,one_mul,← pow_succ,show 2+1=3 by rfl]; omega)
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨_,mem_range.mpr hl,mem_filter.mpr ⟨hq,he,rfl⟩⟩)
      exact mem_union_left _ (mem_range.mpr (by omega))
    have hf : ((range (N^2+1)).biUnion F).card ≤ (N^2+1)*d := by
      refine card_biUnion_le.trans ?_
      simpa using (sum_le_sum (s := range (N^2+1)) (fun i _ => (hn i).le))
    have hp := (card_le_card hs).trans (card_union_le _ _)
    rw [card_range] at hp
    have ht : j*N^2 < P.card := abundant hj (r := 2) (by decide) (by decide)
    have hN : j < N := Nat.lt_pow_self (by decide)
    nlinarith [Nat.mul_le_mul_right (N^2) hd]
  obtain ⟨i,hi⟩ := h
  obtain ⟨Q,hq,he⟩ := exists_subset_card_eq hi
  refine ⟨Q,he,?_,?_⟩
  · intro q h
    obtain ⟨ha,hb,_⟩ := mem_filter.mp (hq h)
    exact ⟨(mem_filter.mp ha).2,hb,(mem_Icc.mp (mem_filter.mp ha).1).2⟩
  · intro p hp q h
    have ha := (mem_filter.mp (hq hp)).2.2
    have hb := (mem_filter.mp (hq h)).2.2
    have ht := Nat.lt_div_mul_add (a := p) (show 0 < N by unfold N; positivity)
    rw [ha,← hb] at ht
    exact ht.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private theorem choose_base {j d A : ℕ} {Q : Finset ℕ} (hj : 64 ≤ j)
    (hd : A+2+d*(d+2) ≤ j) (he : Q.card = d)
    (hq : ∀ q ∈ Q, (2^j)^2 < q) :
    let N := 2^j
    ∃ B : ℕ, B.Prime ∧ (A+2)*N^3 < B ∧ B ≤ N^4 ∧
      ∀ q ∈ Q, ∀ t : ℕ, t*q ≤ B+1 →
        B+1 ≠ t*q ∧ B ≠ t*q+1 ∧ ∀ p ∈ Q, B ≠ t*q+p := by
  intro N
  let P := primesTo (N^4)
  let W := Q ×ˢ (range (N^2+2) ×ˢ insert 0 (insert 2 (Q.image (fun p => p+1))))
  let F := W.image fun z => z.2.1*z.1+z.2.2-1
  let X := (A+2)*N^3
  have hn : 2 ≤ N := Nat.le_self_pow (by omega) _
  have hf : F.card ≤ d*(N^3*(d+2)) := by
    refine card_image_le.trans ?_
    unfold W
    rw [card_product,card_product,card_range,he]
    have h1 : N^2+2 ≤ N^3 := by nlinarith [Nat.mul_le_mul_left (N^2) hn]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1
      ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans he.le) _)) _)))
  have hnot : ¬ P ⊆ Icc 1 X ∪ F := by
    intro h
    have ht := (card_le_card h).trans (card_union_le _ _)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
    have hl : j*N^3 < P.card := abundant hj (r := 3) (by decide) (by decide)
    unfold X at ht
    linarith only [ht,hf,hl,Nat.mul_le_mul_right (N^3) hd]
  obtain ⟨B,hb,hno⟩ := not_subset.mp hnot
  obtain ⟨hb,hpr⟩ := mem_filter.mp hb
  obtain ⟨hl,hu⟩ := mem_Icc.mp hb
  rw [mem_union,mem_Icc] at hno
  refine ⟨B,hpr,by change X < B; omega,hu,?_⟩
  intro q hq' t ht
  have h1 := Nat.mul_le_mul_left t (hq q hq').le
  have h2 : t < N^2+2 := by
    by_contra! h
    have h3 := Nat.mul_le_mul_right (N^2) h
    change t*N^2 ≤ t*q at h1
    nlinarith
  have aux : ∀ x ∈ insert 0 (insert 2 (Q.image (fun p => p+1))), B+1 ≠ t*q+x := by
    intro x hx ha
    apply hno
    right
    exact mem_image.mpr ⟨(q,t,x),mem_product.mpr ⟨hq',mem_product.mpr
      ⟨mem_range.mpr h2,hx⟩⟩,by dsimp; omega⟩
  refine ⟨by simpa using aux 0 (by simp),by have := aux 2 (by simp); omega,?_⟩
  intro p hp
  have := aux (p+1) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hp)))
  omega
private theorem smooth_cost (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (hl : load P ≤ 1/2) (X : ℕ) :
    let S := (Icc 1 X).filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P
    load S ≤ 2 := by
  intro S
  let U := fun p => S.image (fun a => p*a)
  have hs : S ⊆ {1} ∪ P.biUnion U := by
    intro a ha
    by_cases h : a = 1
    · exact mem_union_left _ (mem_singleton.mpr h)
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    obtain ⟨hl',hu⟩ := mem_Icc.mp ha
    obtain ⟨b,rfl⟩ := hd
    have hb : 0 < b := Nat.pos_of_mul_pos_left hl'
    have hle := (Nat.le_mul_of_pos_left b hp'.pos).trans hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hf p hp' (dvd_mul_right _ _),
      mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hle⟩,
        fun q hq hd => hf q hq (dvd_mul_of_dvd_right hd _)⟩,rfl⟩⟩)
  have hr : load (P.biUnion U) ≤ load P * load S := by
    refine (load_union_family P U).trans ?_
    unfold load
    rw [sum_mul]
    apply sum_le_sum
    intro p h
    have hi : Set.InjOn (fun a => p*a) ↑S :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (hp p h) he
    unfold U
    rw [sum_image hi,mul_sum]
    simp [div_eq_mul_inv,mul_comm]
  have h : load S ≤ load {1} + load P*load S :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      ((load_union _ _).trans (add_le_add le_rfl hr))
  have h0 : 0 ≤ load S := sum_nonneg fun _ _ => by positivity
  linarith only [h,mul_le_mul_of_nonneg_right hl h0,show load {1} = 1 by simp [load]]

private theorem return_power {B : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q < B) (hb : B.Prime) :
    ∃ e : ℕ, 0 < e ∧ ∀ q ∈ Q, B^e ≡ 1 [MOD q] := by
  let M := ∏ q ∈ Q, q
  have hc : Nat.Coprime M B := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes hb (hQ q h).1).mpr (hQ q h).2.ne'
  have hm : 0 < M := by
    have h : (∏ _q ∈ Q, (1:ℕ)) ≤ M := prod_le_prod fun _ h => (hQ _ h).1.pos
    simp only [prod_const_one] at h
    exact h
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M+1)) (t := range M) (f := fun i => B^i%M) (by simp)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
  have aux : ∀ i j : ℕ, i < j → B^i ≡ B^j [MOD M] →
      ∃ e : ℕ, 0 < e ∧ ∀ q ∈ Q, B^e ≡ 1 [MOD q] := by
    intro a b h he
    have eq : B^a * B^(b-a) ≡ B^a*1 [MOD M] := by
      rw [← pow_add,Nat.add_sub_of_le h.le,mul_one]
      exact he.symm
    have hv := Nat.ModEq.cancel_left_of_coprime (hc.pow_right a) eq
    exact ⟨b-a,by omega,fun q hq => hv.of_dvd (dvd_prod_of_mem (fun q => q) hq)⟩
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h he) (fun h => aux j i h he.symm)

private theorem shift_budget {X : ℕ} {G P : Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) (hl : load P ≤ 1/2)
    (hs : ∀ a ∈ G, 1 < a → a ≤ X → ∀ p : ℕ, p.Prime → p ∣ a-1 → p ∈ P) :
    load (G ∩ Icc 1 X) ≤ 3 := by
  let T := G ∩ Icc 2 X
  let S := (Icc 1 X).filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P
  have hi : Set.InjOn (fun a : ℕ => a-1) ↑T := by
    intro a ha b hb he
    have := mem_Icc.mp (mem_inter.mp ha).2
    have := mem_Icc.mp (mem_inter.mp hb).2
    dsimp at he
    omega
  have hsub : T.image (fun a => a-1) ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hg,ha⟩ := mem_inter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs a hg h1 h2⟩
  have ht : load T ≤ load S := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity) :
      load (T.image (fun a => a-1)) ≤ load S)
    unfold load
    rw [sum_image hi]
    apply sum_le_sum
    intro a ha
    have := mem_Icc.mp (mem_inter.mp ha).2
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < a-1 by omega))
      (by exact_mod_cast Nat.sub_le a 1)
  have h : G ∩ Icc 1 X ⊆ {1} ∪ T := by
    intro a ha
    obtain ⟨hg,ha⟩ := mem_inter.mp ha
    have := mem_Icc.mp ha
    by_cases he : a = 1
    · exact mem_union_left _ (mem_singleton.mpr he)
    exact mem_union_right _ (mem_inter.mpr ⟨hg,mem_Icc.mpr (by omega)⟩)
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
    ((load_union _ _).trans ?_)
  have h2 : load S ≤ 2 := smooth_cost P hp hl X
  have h1 : load {1} = 1 := by simp [load]
  linarith

private theorem deny_row {B N n : ℕ} {Q : Finset ℕ}
    (hb : B.Prime) (hu : B ≤ N^4)
    (hq : ∀ q ∈ Q, q.Prime ∧ N^2 < q ∧ q < B)
    (avoid : ∀ q ∈ Q, ∀ t : ℕ, t*q ≤ B+1 →
        B+1 ≠ t*q ∧ B ≠ t*q+1 ∧ ∀ p ∈ Q, B ≠ t*q+p)
    (hs : ∀ a : ℕ, 1 < a → a < B+1 → Nat.Coprime (n-a) (n-1) →
      ∀ p : ℕ, p.Prime → p ∣ a-1 → p ∈ insert B Q)
    (q : ℕ) (h : q ∈ Q) (a : ℕ) (ha : a < B+1) (hd : q ∣ B+1-a) :
    serves n 1 a := by
  obtain ⟨t,ht⟩ := hd
  rw [mul_comm] at ht
  obtain ⟨h0,h2,h3⟩ := avoid q h t (by omega)
  have h1 : 1 < a := by
    have hn : ¬ q ∣ B := fun e => ((Nat.dvd_prime hb).mp e).elim
      (hq q h).1.ne_one (hq q h).2.2.ne
    by_contra! hle
    exact hn ⟨t,by rw [mul_comm]; omega⟩
  refine ⟨h1,fun hc => ?_⟩
  have hf : ∀ p : ℕ, p.Prime → p ∣ a-1 → p ∈ Q := by
    intro p hp hd
    have := Nat.le_of_dvd (by omega : 0 < a-1) hd
    exact (mem_insert.mp (hs a h1 ha hc p hp hd)).resolve_left (by omega)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a-1 ≠ 1 by omega)
  have hm := hf p hp hd
  obtain ⟨z,hz⟩ := hd
  have hn : z ≠ 1 := by
    rintro rfl
    rw [mul_one] at hz
    exact h3 p hm (by omega)
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn
  have hr' := hf r hr (hz.symm ▸ dvd_mul_of_dvd_right hd p)
  have hz' : 0 < z := Nat.pos_of_mul_pos_left (show 0 < p*z by omega)
  have hle := Nat.mul_le_mul (hq p hm).2.1.le
    ((hq r hr').2.1.le.trans (Nat.le_of_dvd hz' hd))
  rw [← pow_add] at hle
  norm_num at hle
  omega

set_option maxHeartbeats 1600000 in
private theorem realize_rows {B N X : ℕ} {Q : Finset ℕ}
    (hb : B.Prime) (hb2 : 2 < B) (hu : B ≤ N^4)
    (hq : ∀ q ∈ Q, q.Prime ∧ N^2 < q ∧ q < B)
    (avoid : ∀ q ∈ Q, ∀ t : ℕ, t*q ≤ B+1 →
        B+1 ≠ t*q ∧ B ≠ t*q+1 ∧ ∀ p ∈ Q, B ≠ t*q+p)
    (hl : load (insert B Q) ≤ 1/2) (hx : B+1 ≤ X) :
    ∃ n G, X^4 < n ∧ Anchored n G ∧ load (G ∩ Icc 1 X) ≤ 3 ∧ B+1 ∈ G ∧
      (∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ X → p ∣ n-(B+1) → p ∈ Q) ∧
      (∀ q ∈ Q, q ∣ n-(B+1) ∧ ∀ a ∈ earlierRow (B+1) q, serves n 1 a) ∧
      ∀ i : ℕ, 0 < i → B+1 < 1+B^i → 1+B^i ≤ X →
        (∀ q ∈ Q, B^i ≡ B [MOD q]) →
        (∀ q ∈ Q, q ∣ n-(1+B^i)) ∧
        ∀ c ∈ G, serves n c (1+B^i) → c = B+1 := by
  have hX : X ≤ X^4 := Nat.le_self_pow (by decide) X
  obtain ⟨n,hn,_,hr⟩ := largeCRT (X^4) (fun p => if p ∈ Q then B+1 else if p=B then 2 else 1)
  have hqmod : ∀ q ∈ Q, B+1 ≡ n [MOD q] := by
    intro q h
    have ht := hq q h
    simpa [h] using (hr q ht.1 (by omega)).symm
  have hbmod : 2 ≡ n [MOD B] := by
    have h : B ∉ Q := fun e => (hq B e).2.2.false
    simpa [h] using (hr B hb (by omega)).symm
  have hother : ∀ p : ℕ, p.Prime → p ≤ X → p ∉ insert B Q → 1 ≡ n [MOD p] := by
    intro p hp he h
    simp only [mem_insert,not_or] at h
    simpa [h.1,h.2] using (hr p hp (by omega)).symm
  have anchor : ∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ n := by
    intro p hp he hd
    have hm : 0 ≡ n [MOD p] := (Nat.modEq_iff_dvd' (Nat.zero_le n)).mpr (by simpa)
    by_cases h : p ∈ Q
    · have hd' : p ∣ B+1 := by
        simpa using (Nat.modEq_iff_dvd' (Nat.zero_le (B+1))).mp (hm.trans (hqmod p h).symm)
      obtain ⟨t,ht⟩ := hd'
      rw [mul_comm] at ht
      exact (avoid p h t ht.ge).1 ht
    by_cases e : p = B
    · subst p
      exact (by decide : 0 ≠ (2:ℕ)) ((hm.trans hbmod.symm).eq_of_lt_of_lt hb.pos hb2)
    exact Nat.zero_ne_one ((hm.trans (hother p hp he (by simp [h,e])).symm).eq_of_lt_of_lt
      hp.pos hp.one_lt)
  have hs : ∀ a : ℕ, 1 < a → a ≤ X → Nat.Coprime (n-a) (n-1) →
      ∀ p : ℕ, p.Prime → p ∣ a-1 → p ∈ insert B Q := by
    intro a h1 ha hc p hp hd
    by_contra he
    have hu := Nat.le_of_dvd (by omega : 0 < a-1) hd
    have hm := hother p hp (by omega) he
    have hma := ((Nat.modEq_iff_dvd' h1.le).mpr hd).symm.trans hm
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(Nat.modEq_iff_dvd' (by omega)).mp hma,
      (Nat.modEq_iff_dvd' (by omega)).mp hm⟩ hc
  have row := deny_row hb hu hq avoid (n := n) (fun a h1 ha => hs a h1 (by omega))
  let G := actual n (n-1)
  have hg : Anchored n G := anchored_of_scan (by omega) (actual n) rfl (fun t => by rw [actual])
  have h1 := one_selected hg (by omega)
  have onlyQ : ∀ i : ℕ, 0 < i → 1+B^i ≤ X →
      ∀ p : ℕ, p.Prime → p ≤ X → 1+B^i ≡ n [MOD p] → p ∈ Q := by
    intro i hi he p hp hpx hm
    have hi' : B ∣ (1+B^i)-1 := by simp [dvd_pow_self B hi.ne']
    by_contra h
    by_cases e : p = B
    · subst p
      have hh := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 1+B^i)).mpr hi').trans
        (hm.trans hbmod.symm)
      exact (by decide : 1 ≠ (2:ℕ)) (hh.eq_of_lt_of_lt (by omega) hb2)
    have ht := (hother p hp hpx (by simp [h,e])).trans hm.symm
    have hd : p ∣ B^i := by simpa using (Nat.modEq_iff_dvd' (by omega)).mp ht
    exact e (((Nat.dvd_prime hb).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have base : ∀ p : ℕ, p.Prime → p ≤ X → p ∣ n-(B+1) → p ∈ Q := by
    intro p hp he hd
    apply onlyQ 1 (by decide) (by simpa [add_comm] using hx) p hp he
    rw [pow_one,add_comm]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr hd
  have picked : B+1 ∈ G := by
    by_contra h
    obtain ⟨c,hc,hlt,hbad⟩ := hg.reject _ (by omega) h
    obtain ⟨p,hp,hm,hm'⟩ := conflict (by omega : B+1 ≤ n) (by omega : c ≤ n) hbad
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp (hm'.trans hm.symm)
    have := Nat.le_of_dvd (by omega : 0 < B+1-c) hd
    have hmem := base p hp (by omega) ((Nat.modEq_iff_dvd' (by omega)).mp hm)
    have hc' := row p hmem c hlt hd
    exact hc'.2 (hg.pair c hc 1 h1 hc'.1.ne')
  refine ⟨n,G,hn,hg,shift_budget ?_ hl ?_,picked,anchor,base,?_,?_⟩
  · intro p h
    rcases mem_insert.mp h with rfl|h
    · exact hb.pos
    exact (hq p h).1.pos
  · exact fun a ha he hu => hs a he hu (hg.pair a ha 1 h1 he.ne')
  · intro q h
    refine ⟨(Nat.modEq_iff_dvd' (by omega)).mp (hqmod q h),?_⟩
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨ht,he⟩ := mem_Icc.mp ht
    have hle := (Nat.le_div_iff_mul_le (hq q h).1.pos).mp he
    have := Nat.mul_pos ht (hq q h).1.pos
    apply row q h _ (by omega)
    rw [Nat.sub_sub_self hle]
    exact dvd_mul_left _ _
  intro i hi hlt he hmod
  constructor
  · intro q h
    apply (Nat.modEq_iff_dvd' (by omega)).mp
    rw [add_comm]
    exact ((hmod q h).add_right 1).trans (hqmod q h)
  intro c hc hs'
  obtain ⟨hlt',hbad⟩ := hs'
  obtain ⟨p,hp,hm,hm'⟩ := conflict (by omega : 1+B^i ≤ n) (hg.bound c hc).le hbad
  have hd := (Nat.modEq_iff_dvd' hlt'.le).mp (hm'.trans hm.symm)
  have := Nat.le_of_dvd (by omega : 0 < 1+B^i-c) hd
  have h := onlyQ i hi he p hp (by omega) hm
  by_contra hn'
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(Nat.modEq_iff_dvd' (hg.bound c hc).le).mp hm',
    (Nat.modEq_iff_dvd' (by omega)).mp (hqmod p h)⟩ (hg.pair c hc _ picked hn')

set_option maxHeartbeats 1600000 in
/-- Arbitrarily long rows and arbitrarily tight clusters coexist even with
a bounded greedy prefix. Each later witness is served by the same unique
selected offset and can be routed through any prime in the cluster.
There is no polynomial lower bound on X in terms of n here. -/
theorem simultaneous_rows (K A h d : ℕ) :
    ∃ n X b : ℕ, ∃ G Q : Finset ℕ, ∃ w : ℕ → ℕ,
      K < b ∧ b ≤ X ∧ X^4 < n ∧ Anchored n G ∧ load (G ∩ Icc 1 X) ≤ 3 ∧
      b ∈ G ∧ Q.card = d+1 ∧
      (∀ p : ℕ, p.Prime → p ≤ X → ¬ p ∣ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ X → p ∣ n-b → p ∈ Q) ∧
      (∀ q ∈ Q, q.Prime ∧ K < q ∧ q ∣ n-b ∧ A*q < b ∧
        A ≤ (earlierRow b q).card ∧ (∀ a ∈ earlierRow b q, serves n 1 a) ∧
        ∀ p ∈ Q, h*p ≤ (h+1)*q) ∧
      StrictMono w ∧ ∀ i ≤ d, b < w i ∧ w i ≤ X ∧ w i ∈ misses n G ∧
        (∀ q ∈ Q, q ∣ n-w i) ∧ ∀ c ∈ G, serves n c (w i) ↔ c = b := by
  let j := 64+K+A+h+2*(d+2)+(d+1)*(d+1+2)
  let N := 2^j
  have hj : 64 ≤ j := by unfold j; omega
  have hn : j < N := Nat.lt_two_pow_self
  have hn2 : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have hn3 : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨Q,he,hq,ht⟩ := bunch (d := d+1) hj (by unfold j; omega)
  obtain ⟨B,hb,hlo,hu,avoid⟩ := choose_base (A := A) hj (by unfold j; omega) he
    (fun q h => (hq q h).2.1)
  have hb' : N^3 < B := (Nat.le_mul_of_pos_left _ (by omega : 0 < A+2)).trans_lt hlo
  have hQ : ∀ q ∈ Q, q.Prime ∧ N^2 < q ∧ q < B :=
    fun q h => ⟨(hq q h).1,(hq q h).2.1,(hq q h).2.2.trans_lt hb'⟩
  have hl : load (insert B Q) ≤ 1/2 := by
    have hs : 2*(insert B Q).card ≤ N^2 := by
      have := card_insert_le B Q
      unfold j at hn
      omega
    have hp : 0 < (N^2 : ℕ) := by omega
    unfold load
    calc
      _ ≤ ∑ _p ∈ insert B Q, 1 / ((N^2 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro p h
        apply one_div_le_one_div_of_le (by exact_mod_cast hp)
        have hle : N^2 ≤ p := by
          rcases mem_insert.mp h with rfl|h
          · omega
          exact (hQ p h).2.1.le
        exact_mod_cast hle
      _ ≤ 1/2 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
          div_le_div_iff₀ (by exact_mod_cast hp) (by norm_num),one_mul,mul_comm]
        exact_mod_cast hs
  obtain ⟨e,he0,hpow⟩ := return_power Q (fun q h => ⟨(hQ q h).1,(hQ q h).2.2⟩) hb
  let w := fun i : ℕ => 1+B^(e*(i+1)+1)
  have hw : StrictMono w := by
    intro i k hik
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right hb.one_lt
      (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hik) he0))) _
  have hw' : ∀ i, B+1 < w i := by
    intro i
    have hh := Nat.pow_lt_pow_right hb.one_lt
      (show 1 < e*(i+1)+1 from Nat.succ_lt_succ (Nat.mul_pos he0 (Nat.succ_pos i)))
    rw [pow_one] at hh
    unfold w
    omega
  obtain ⟨n,G,hn',hg,hcost,hbG,anchor,base,row,late⟩ :=
    realize_rows hb (by omega) hu hQ avoid hl (hw' d).le
  have hk : K < N := by unfold j at hn; omega
  refine ⟨n,w d,B+1,G,Q,w,by omega,(hw' d).le,hn',hg,hcost,hbG,he,anchor,base,?_,hw,?_⟩
  · intro q hmem
    obtain ⟨hp,hlq,hup⟩ := hq q hmem
    change N^2 < q at hlq
    have hlt : A*q < B := (Nat.mul_le_mul (by omega : A ≤ A+2) hup).trans_lt hlo
    refine ⟨hp,by omega,(row q hmem).1,by omega,?_,(row q hmem).2,?_⟩
    · rw [earlierRow_card _ hp]
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    intro p hpm
    have hle : h ≤ N := by unfold j at hn; omega
    have hmul := Nat.mul_le_mul_right N hle
    rw [← pow_two] at hmul
    have hh : h*p ≤ h*(q+N) := Nat.mul_le_mul_left _ (ht p hpm q hmem).le
    rw [mul_add] at hh
    rw [add_mul,one_mul]
    omega
  intro i hi
  have hu' := hw.monotone hi
  obtain ⟨hd,honly⟩ := late (e*(i+1)+1) (by omega) (hw' i) hu' (by
    intro q h
    rw [pow_succ,pow_mul]
    simpa using ((hpow q h).pow (i+1)).mul_right B)
  obtain ⟨q,h⟩ := card_pos.mp (show 0 < Q.card by omega)
  have bad : ¬ Nat.Coprime (n-w i) (n-(B+1)) :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,(hq q h).1,hd q h,(row q h).1⟩
  have h4 := (Nat.pow_le_pow_left hu' 4).trans_lt hn'
  refine ⟨hw' i,hu',mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans_lt h4),h4⟩,
    fun ha => bad (hg.pair _ ha _ hbG (hw' i).ne')⟩,hd,?_⟩
  intro c hc
  exact ⟨honly c hc,fun he => he.symm ▸ (show serves n (B+1) (w i) from ⟨hw' i,bad⟩)⟩

#print axioms simultaneous_rows

/-! ## Polynomial-scale simultaneous rows

Take the translate at the owner to be a product of nearby primes in
one residue class. Removing any one prime leaves a product congruent
to one modulo (A+1)!. Place the owner so that n is also one modulo
(A+1)!. Offset one then rejects all A earlier occurrences on every row.
The later grid gives one routing, with no assertion of uniqueness. -/

private theorem cycle_factorial {M q : ℕ} (hm : 0 < M) (hp : q.Prime) (hq : M < q) :
    q^M.factorial ≡ 1 [MOD M] := by
  have hc : Nat.Coprime M q := Nat.coprime_comm.mpr
    (hp.coprime_iff_not_dvd.mpr fun hd => hq.not_ge (Nat.le_of_dvd hm hd))
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (M+1)) (t := range M) (f := fun i => q^i%M) (by simp)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
  have aux : ∀ i j : ℕ, i < j → j ≤ M → q^i ≡ q^j [MOD M] →
      q^M.factorial ≡ 1 [MOD M] := by
    intro a b h hb he
    have eq : q^a * q^(b-a) ≡ q^a*1 [MOD M] := by
      rw [← pow_add,Nat.add_sub_of_le h.le,mul_one]
      exact he.symm
    have hv := Nat.ModEq.cancel_left_of_coprime (hc.pow_right a) eq
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (by omega : 0 < b-a) (by omega : b-a ≤ M)
    rw [hk,pow_mul]
    simpa using hv.pow k
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h (Nat.le_of_lt_succ (mem_range.mp hj)) he)
    (fun h => aux j i h (Nat.le_of_lt_succ (mem_range.mp hi)) he.symm)

private theorem uniform_bunch {M D j : ℕ} (hm : 0 < M) (hj : 64 ≤ j) (hd : M*D+2 ≤ j) :
    let N := 2^j
    ∃ Q : Finset ℕ, Q.card = D ∧ (∀ q ∈ Q, q.Prime ∧ N^2 < q ∧ q ≤ N^3) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p < q+N ∧ p ≡ q [MOD M] := by
  intro N
  obtain ⟨P,he,hp,ht⟩ := bunch hj hd
  let F := fun i => P.filter fun p => p%M = i
  have h : ∃ i, D ≤ (F i).card := by
    by_contra! hn
    have hs : P ⊆ (range M).biUnion F := fun x hx => mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.mod_lt x hm),mem_filter.mpr ⟨hx,rfl⟩⟩
    have hh := (card_le_card hs).trans card_biUnion_le
    have hf : ∑ i ∈ range M, (F i).card < ∑ _i ∈ range M, D :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') (fun i _ => hn i)
    simp only [sum_const,card_range,smul_eq_mul] at hf
    omega
  obtain ⟨i,hi⟩ := h
  obtain ⟨Q,hQ,he⟩ := exists_subset_card_eq hi
  have hs : Q ⊆ P := hQ.trans (filter_subset _ _)
  exact ⟨Q,he,fun q h => hp q (hs h),fun p h q h' => ⟨ht p (hs h) q (hs h'),
    (mem_filter.mp (hQ h)).2.trans (mem_filter.mp (hQ h')).2.symm⟩⟩

private theorem erase_cycle {Q : Finset ℕ} {M q D : ℕ} (hm : 0 < M)
    (hp : q.Prime) (hq : M < q) (h : q ∈ Q) (he : Q.card = M.factorial*D+1)
    (hs : ∀ p ∈ Q, p ≡ q [MOD M]) : (∏ p ∈ Q.erase q, p) ≡ 1 [MOD M] := by
  have aux : ∀ S : Finset ℕ, S ⊆ Q → (∏ p ∈ S, p) ≡ q^S.card [MOD M] := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert p S h ih =>
      intro sub
      rw [prod_insert h,card_insert_of_notMem h,pow_succ']
      exact (hs p (sub (mem_insert_self _ _))).mul (ih ((subset_insert _ _).trans sub))
  apply (aux _ (erase_subset q Q)).trans
  rw [card_erase_of_mem h,he,Nat.add_sub_cancel,pow_mul]
  simpa using (cycle_factorial hm hp hq).pow D

private theorem in_prime_product {Q : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hQ : ∀ q ∈ Q, q.Prime) (hd : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  by_contra h
  have hc : Nat.Coprime p (∏ q ∈ Q, q) :=
    Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hQ q hq)).mpr (fun he => h (he.symm ▸ hq))
  exact hp.coprime_iff_not_dvd.mp hc hd


private theorem shared_factor {x y r : ℕ} (hr : 1 < r) (hx : r ∣ x) (hy : r ∣ y) :
    ¬ Nat.Coprime x y := by
  intro hc
  have hd := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at hd
  exact hr.ne' (Nat.eq_one_of_dvd_one hd)

private theorem product_rows {n b A D : ℕ} {Q : Finset ℕ}
    (hn : b < n) (hprod : n-b = ∏ q ∈ Q, q)
    (hdiv : (A+1).factorial ∣ n-1)
    (he : Q.card = (A+1).factorial.factorial*D+1)
    (hq : ∀ q ∈ Q, q.Prime ∧ (A+1).factorial < q ∧ A*q+1 < b ∧ b < (A+1)*q)
    (hs : ∀ p ∈ Q, ∀ q ∈ Q, p ≡ q [MOD (A+1).factorial]) :
    ∀ q ∈ Q, (earlierRow b q).card = A ∧ ∀ a ∈ earlierRow b q, serves n 1 a := by
  intro q h
  obtain ⟨hp,hbig,hlo,hhi⟩ := hq q h
  have ha : b/q = A := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr hhi))
    ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  refine ⟨by rw [earlierRow_card _ hp,ha],?_⟩
  intro a ha'
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha'
  obtain ⟨ht,hu⟩ := mem_Icc.mp ht
  rw [ha] at hu
  have hle := Nat.mul_le_mul_right q hu
  have hd := Nat.dvd_factorial (Nat.succ_pos t) (Nat.succ_le_succ hu)
  have hm := erase_cycle (Nat.factorial_pos _) hp hbig h he (fun p h => hs p h q ‹q ∈ Q›)
  have hmod : (∏ p ∈ Q.erase q, p)+t ≡ 0 [MOD t+1] := by
    have hh := (hm.of_dvd hd).add_right t
    rw [add_comm 1 t] at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hd' : n-(b-t*q) = ((∏ p ∈ Q.erase q, p)+t)*q := by
    rw [add_mul,prod_erase_mul _ _ h,← hprod]
    omega
  refine ⟨by omega,shared_factor (show 1 < t+1 by omega) ?_ (hd.trans hdiv)⟩
  rw [hd']
  exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hmod) _

private theorem product_selected {n b : ℕ} {Q G : Finset ℕ}
    (hg : Anchored n G) (hn : b < n) (hb : 1 < b)
    (hprod : n-b = ∏ q ∈ Q, q) (hp : ∀ q ∈ Q, q.Prime)
    (hr : ∀ q ∈ Q, ∀ a ∈ earlierRow b q, serves n 1 a) : b ∈ G := by
  by_contra h
  obtain ⟨c,hc,hlt,hbad⟩ := hg.reject b hn h
  obtain ⟨p,hp',hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hm := in_prime_product hp' hp (hprod ▸ hd : p ∣ ∏ q ∈ Q, q)
  have hdiff : p ∣ b-c := by
    rw [show b-c = (n-c)-(n-b) by omega]
    exact Nat.dvd_sub hd' hd
  obtain ⟨t,ht⟩ := hdiff
  rw [mul_comm] at ht
  have ht' : 0 < t := Nat.pos_of_mul_pos_right (by omega : 0 < t*p)
  have ha := hr p hm c (mem_image.mpr ⟨t,mem_Icc.mpr
    ⟨ht',(Nat.le_div_iff_mul_le hp'.pos).mpr (by omega)⟩,by omega⟩)
  exact ha.2 (hg.pair c hc 1 (one_selected hg (by omega)) ha.1.ne')

private theorem small_initial {n K : ℕ} {G : Finset ℕ}
    (hg : Anchored n G) (hn : 1 < n) (hd : K.factorial ∣ n-1) :
    load (G ∩ Icc 1 K) ≤ 3/2 := by
  have hs : G ∩ Icc 1 K ⊆ {1,2} := by
    intro a ha
    obtain ⟨ha,hi⟩ := mem_inter.mp ha
    obtain ⟨h1,hk⟩ := mem_Icc.mp hi
    simp only [mem_insert,mem_singleton]
    by_contra! h
    have ht : a-1 ∣ n-1 := (Nat.dvd_factorial (by omega : 0 < a-1) (by omega : a-1 ≤ K)).trans hd
    have he : a-1 ∣ n-a := by
      rw [show n-a = (n-1)-(a-1) by omega]
      exact Nat.dvd_sub ht dvd_rfl
    exact shared_factor (by omega) he ht (hg.pair a ha 1 (one_selected hg hn) h.1)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  norm_num

private theorem forward_grid {n b A : ℕ} {Q G : Finset ℕ}
    (hg : Anchored n G) (hb : b ∈ G) (h4 : (2*b)^4 < n)
    (hQ : ∀ q ∈ Q, q.Prime ∧ A < q ∧ A*q < b ∧ q ∣ n-b) :
    ∃ f g : ℕ → ℕ, routing n G f g ∧
      (∀ q ∈ Q, ∀ t ∈ Icc 1 A, b+t*q ∈ misses n G ∧ f (b+t*q) = b ∧ g (b+t*q) = q) ∧
      (A:ℝ)*Q.card ≤ 2*b*load ((misses n G).filter fun a => f a = b) := by
  let S := Q ×ˢ Icc 1 A
  let w := fun x : ℕ × ℕ => b+x.2*x.1
  have hi : Set.InjOn w ↑S := by
    rintro ⟨p,i⟩ hx ⟨q,j⟩ hy he
    obtain ⟨hp,hi⟩ := mem_product.mp hx
    obtain ⟨hq,hj⟩ := mem_product.mp hy
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have eq : i*p = j*q := Nat.add_left_cancel he
    obtain ⟨hp',hpa,_⟩ := hQ p hp
    have hd : p ∣ j*q := eq ▸ dvd_mul_left _ _
    have hd' := (hp'.dvd_mul.mp hd).resolve_left
      (fun h => hpa.not_ge ((Nat.le_of_dvd hj h).trans hj'))
    have ep := (Nat.prime_dvd_prime_iff_eq hp' (hQ q hq).1).mp hd'
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hp'.pos eq)
  have hw : ∀ x ∈ S, w x ∈ misses n G ∧ b < w x ∧ w x ≤ 2*b ∧
      x.1.Prime ∧ x.1 ∣ n-b ∧ x.1 ∣ n-w x := by
    rintro ⟨q,i⟩ hx
    obtain ⟨hq,hi⟩ := mem_product.mp hx
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    obtain ⟨hp,_,hlt,hd⟩ := hQ q hq
    change 1 ≤ i at hi
    change i ≤ A at hi'
    have hh := (Nat.mul_le_mul_right q hi').trans_lt hlt
    have := Nat.mul_pos hi hp.pos
    have hle : w (q,i) ≤ 2*b := by change b+i*q ≤ _; omega
    have hlt' : b < w (q,i) := by change b < b+i*q; omega
    have ht := (Nat.pow_le_pow_left hle 4).trans_lt h4
    have hd' : q ∣ n-w (q,i) := by
      change q ∣ n-(b+i*q)
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub hd (dvd_mul_left _ _)
    exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans_lt ht),ht⟩,
      fun h => shared_factor hp.one_lt hd' hd (hg.pair _ h _ hb hlt'.ne')⟩,
      hlt',hle,hp,hd,hd'⟩
  obtain ⟨f,g,hfg⟩ := routing_exists hg
  let F := fun a => if a ∈ S.image w then b else f a
  let H := fun a => if h : a ∈ S.image w then (mem_image.mp h).choose.1 else g a
  have val : ∀ x ∈ S, F (w x) = b ∧ H (w x) = x.1 := by
    intro x hx
    have hm := mem_image_of_mem w hx
    unfold F H
    rw [ite_eq_left hm,dite_eq_left hm]
    have h := (mem_image.mp hm).choose_spec
    exact ⟨rfl,congrArg Prod.fst (hi h.1 hx h.2)⟩
  refine ⟨F,H,?_,?_,?_⟩
  · intro a h
    by_cases hm : a ∈ S.image w
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      rw [(val x hx).1,(val x hx).2]
      exact ⟨hb,(hw x hx).2.1,(hw x hx).2.2.2⟩
    simpa only [F,H,ite_eq_right hm,dite_eq_right hm] using hfg a h
  · intro q hq i hi
    have h : (q,i) ∈ S := mem_product.mpr ⟨hq,hi⟩
    exact ⟨(hw _ h).1,val _ h⟩
  have hsub : S.image w ⊆ (misses n G).filter fun a => F a = b := by
    intro a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(hw x hx).1,(val x hx).1⟩
  have hl : load (S.image w) ≤ load ((misses n G).filter fun a => F a = b) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h := load_lb (T := S.image w) (x := 2*b) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨(Nat.zero_le b).trans_lt (hw x hx).2.1,(hw x hx).2.2.1⟩)
  rw [card_image_of_injOn hi] at h
  simp only [S,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [mul_comm (A:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left hl (by positivity))


private theorem place_owner {N P A L m : ℕ} (hl : 0 < L) (hu : L < N)
    (ha : A+1 ≤ N) (hm : N^2 < m) :
    ∃ b : ℕ, A*(m+N)+1 < b ∧ b < (A+1)*m ∧ L ∣ b+P-1 := by
  let u := A*(m+N)+P
  let v := (u/L+1)*L
  have h1 : u < v := by unfold v; rw [add_mul,one_mul]; exact Nat.lt_div_mul_add hl
  have h2 : v ≤ u+L := by
    unfold v
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h3 := Nat.mul_le_mul_right N ha
  rw [add_mul,one_mul,← pow_two] at h3
  have he : A*(m+N) = A*m+A*N := Nat.mul_add _ _ _
  have h4 : P ≤ v := by unfold u at h1; omega
  refine ⟨v-P+1,?_,?_,?_⟩
  · unfold u at h1; omega
  · rw [add_mul,one_mul]
    unfold u at h2
    omega
  rw [show v-P+1+P-1 = v by omega]
  exact dvd_mul_left _ _

private theorem polynomial_bounds {Q : Finset ℕ} {m b A D : ℕ} (he : Q.card = D)
    (hd : 5 ≤ D) (hm : (2*(A+1))^4 < m) (hb : b < (A+1)*m)
    (hQ : ∀ q ∈ Q, m ≤ q ∧ q < 2*m) :
    let P := ∏ q ∈ Q, q
    (2*b)^4 < P ∧ m^D ≤ P ∧ b+P ≤ 2*(2*m)^D := by
  intro P
  have hl : m^D ≤ P := by
    rw [← he,← prod_const]
    exact prod_le_prod fun q h => (hQ q h).1
  have hu : P ≤ (2*m)^D := by
    rw [← he,← prod_const]
    exact prod_le_prod fun q h => (hQ q h).2.le
  have hm0 : 0 < m := by omega
  have h : (2*b)^4 < P := by
    calc
      _ ≤ (2*((A+1)*m))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb.le) _
      _ = (2*(A+1))^4*m^4 := by rw [← mul_assoc,mul_pow]
      _ < m*m^4 := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = m^5 := by ring
      _ ≤ m^D := Nat.pow_le_pow_right hm0 hd
      _ ≤ _ := hl
  have := Nat.le_self_pow (by decide : 4 ≠ 0) (2*b)
  exact ⟨h,hl,by omega⟩


set_option maxHeartbeats 1800000 in
/-- Long delays, tight clusters and a large assigned load can coexist at
polynomial scale. The degree D is independent of the prefix cutoff K.
The prefix estimate does not extend to the whole scan. -/
theorem polynomial_cluster (A h d : ℕ) (ha : 0 < A) :
    ∃ D : ℕ, d+5 ≤ D ∧ ∀ K : ℕ, ∃ n b m : ℕ, ∃ G Q : Finset ℕ,
      K < m ∧ m ∈ Q ∧ Q.card = D ∧ m^D ≤ n-b ∧ n ≤ 2*(2*m)^D ∧
      (2*b)^4 < n ∧ Anchored n G ∧ b ∈ G ∧ load (G ∩ Icc 1 K) ≤ 3/2 ∧
      n-b = ∏ q ∈ Q, q ∧
      (∀ q ∈ Q, q.Prime ∧ m ≤ q ∧ A*q < b ∧ (earlierRow b q).card = A ∧
        (∀ a ∈ earlierRow b q, serves n 1 a) ∧ ∀ p ∈ Q, h*p ≤ (h+1)*q) ∧
      ∃ f g : ℕ → ℕ, routing n G f g ∧ assignedPrimes n G f g b = Q ∧
        (∀ q ∈ Q, ∀ t ∈ Icc 1 A, b+t*q ∈ misses n G ∧ f (b+t*q) = b ∧ g (b+t*q) = q) ∧
        (A:ℝ)*D ≤ 2*b*load ((misses n G).filter fun a => f a = b) := by
  let M := (A+1).factorial
  let D := M.factorial*(d+5)+1
  have hd : d+5 ≤ D := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos M)).trans
    (Nat.le_succ _)
  refine ⟨D,hd,?_⟩
  intro K
  let L := (K+A+1).factorial
  let j := 64+M*D+2+K+L+h+A+(2*(A+1))^4
  let N := 2^j
  have hj : 64 ≤ j := by unfold j; omega
  have hn : j < N := Nat.lt_two_pow_self
  have hn2 : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have hl : L < N := by unfold j at hn; omega
  have hA : A+1 ≤ N := by unfold j at hn; omega
  have hM : M ≤ L := Nat.factorial_le (by omega : A+1 ≤ K+A+1)
  obtain ⟨Q,he,hq,ht⟩ := uniform_bunch (D := D) (M := M) (Nat.factorial_pos _) hj
    (by unfold j; omega)
  change Q.card = D at he
  have hne : Q.Nonempty := card_pos.mp (by omega)
  let m := Q.min' hne
  have hm : m ∈ Q := min'_mem _ _
  have hm' : N^2 < m := (hq m hm).2.1
  have hc : ∀ q ∈ Q, m ≤ q ∧ q < m+N :=
    fun q h => ⟨min'_le _ _ h,(ht q h m hm).1⟩
  let P := ∏ q ∈ Q, q
  obtain ⟨b,hb,hb',hdiv⟩ := place_owner (P := P) (Nat.factorial_pos _) hl hA hm'
  have hu : (2*(A+1))^4 < m := by unfold j at hn; omega
  obtain ⟨h4,hlo,hhi⟩ := polynomial_bounds he (by omega) hu hb' (by
    intro q h
    obtain ⟨hl,hu⟩ := hc q h
    exact ⟨hl,by omega⟩)
  change (2*b)^4 < P at h4
  let n := b+P
  have hn' : b < n := by unfold n; omega
  have hp : n-b = ∏ q ∈ Q, q := Nat.add_sub_cancel_left _ _
  have hr : ∀ q ∈ Q, q.Prime ∧ M < q ∧ A*q+1 < b ∧ b < (A+1)*q := by
    intro q h
    obtain ⟨hl,hu⟩ := hc q h
    have := Nat.mul_le_mul_left A hu.le
    exact ⟨(hq q h).1,by omega,by omega,hb'.trans_le (Nat.mul_le_mul_left _ hl)⟩
  have rows := product_rows (A := A) (D := d+5) hn' hp
    ((Nat.factorial_dvd_factorial (by omega : A+1 ≤ K+A+1)).trans hdiv) he hr
    (fun p h q h' => (ht p h q h').2)
  let G := actual n (n-1)
  have hg : Anchored n G := anchored_of_scan (by omega) (actual n) rfl (fun t => by rw [actual])
  have hbG := product_selected hg hn' (by omega) hp (fun q h => (hq q h).1)
    (fun q h => (rows q h).2)
  have low := small_initial (K := K) hg (by omega)
    ((Nat.factorial_dvd_factorial (by omega : K ≤ K+A+1)).trans hdiv)
  have h4' : (2*b)^4 < n := by unfold n; omega
  have hk : K < m := by unfold j at hn; omega
  refine ⟨n,b,m,G,Q,hk,hm,he,by rw [hp]; exact hlo,hhi,h4',hg,hbG,low,hp,?_,?_⟩
  · intro q hq'
    obtain ⟨hp,_,haq,_⟩ := hr q hq'
    refine ⟨hp,(hc q hq').1,by omega,(rows q hq').1,(rows q hq').2,?_⟩
    intro p hpm
    have hle : h ≤ N := by unfold j at hn; omega
    have hmul := Nat.mul_le_mul_right N hle
    rw [← pow_two] at hmul
    have hlt := (hc q hq').1
    have hh : h*p ≤ h*(q+N) := Nat.mul_le_mul_left _ (ht p hpm q hq').1.le
    rw [mul_add] at hh
    rw [add_mul,one_mul]
    omega
  obtain ⟨f,g,hf,hw,hcost⟩ := forward_grid (Q := Q) (A := A) hg hbG h4' (by
    intro q h
    have := (hc q h).1
    have hh := (hr q h).2.2.1
    exact ⟨(hq q h).1,by omega,by omega,by rw [hp]; exact dvd_prod_of_mem (fun q => q) h⟩)
  refine ⟨f,g,hf,?_,hw,by rw [he] at hcost; exact hcost⟩
  apply Subset.antisymm
  · intro q h
    obtain ⟨_,hpr,hdv,_⟩ := assigned_spec hf h
    rw [hp] at hdv
    exact in_prime_product hpr (fun q h => (hq q h).1) hdv
  intro q h
  obtain ⟨hm,hf,hg⟩ := hw q h 1 (mem_Icc.mpr ⟨le_rfl,ha⟩)
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,hf⟩,hg⟩


/-! ## Joint cost across polynomial scales

Counting prime powers in a factorial prices entire square windows
independently of the number and locations of the owners. -/

/-- A single factorial pays for all primes between the square root
of the largest prime in the set and that prime, inclusive. -/
theorem square_window {Q : Finset ℕ} (hp : ∀ p ∈ Q, p.Prime)
    (hr : ∀ p ∈ Q, ∀ q ∈ Q, p ≤ q^2) : load Q ≤ 4 := by
  rcases Q.eq_empty_or_nonempty with h|h
  · simp [h,load]
  let m := Q.max' h
  have hm : m ∈ Q := max'_mem _ _
  have h1 := (hp m hm).one_lt
  have hle : ∀ q ∈ Q, q ≤ m := fun _ h => le_max' _ _ h
  have hs : Q ⊆ m.factorial.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨hp q hq,Nat.dvd_factorial (hp q hq).pos (hle q hq),
      (Nat.factorial_pos m).ne'⟩
  have hv : ∀ q ∈ Q, m/q ≤ m.factorial.factorization q := by
    intro q hq
    rw [Nat.factorization_factorial (hp q hq) (by omega : Nat.log q m < Nat.log q m+2)]
    have h := single_le_sum (f := fun i => m/q^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log q m+2) from mem_Ico.mpr ⟨le_rfl,by omega⟩)
    simpa using h
  have hprod : (∏ q ∈ Q, q^(m/q)) ≤ m.factorial := by
    calc
      _ ≤ ∏ q ∈ Q, q^(m.factorial.factorization q) :=
        prod_le_prod fun q hq => Nat.pow_le_pow_right (hp q hq).pos (hv q hq)
      _ ≤ m.factorial := by
        apply Nat.le_of_dvd (Nat.factorial_pos _)
        exact (prod_dvd_prod_of_subset _ _ (fun q => q^(m.factorial.factorization q)) hs).trans
          (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos m).ne').symm)
  have hc : ∑ q ∈ Q, m/q ≤ m*2 := by
    apply (Nat.pow_le_pow_iff_right h1).mp
    calc
      _ = ∏ q ∈ Q, m^(m/q) := (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ Q, (q^2)^(m/q) := prod_le_prod fun q hq =>
        Nat.pow_le_pow_left (hr m hm q hq) _
      _ = (∏ q ∈ Q, q^(m/q))^2 := by
        rw [← prod_pow]
        exact prod_congr rfl fun q _ => by rw [← pow_mul,mul_comm, pow_mul]
      _ ≤ (m^m)^2 := Nat.pow_le_pow_left (hprod.trans (Nat.factorial_le_pow m)) _
      _ = _ := (pow_mul _ _ _).symm
  have hh : (m:ℝ)*load Q ≤ 2*∑ q ∈ Q, ((m/q : ℕ):ℝ) := by
    unfold load
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro q hq
    have hq0 := (hp q hq).pos
    have hlow := Nat.mul_le_mul_right q ((Nat.le_div_iff_mul_le hq0).mpr
      (by simpa using hle q hq : 1*q ≤ m))
    rw [one_mul] at hlow
    have hhi := Nat.lt_div_mul_add (a := m) hq0
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact_mod_cast (show m ≤ 2*(m/q)*q by rw [mul_assoc]; omega)
  have hcast : ∑ q ∈ Q, ((m/q : ℕ):ℝ) ≤ (m:ℝ)*2 := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)
  linarith only [hh,hcast]


/-- Covering labels by a power interval and its lower fringe costs
at most eight units. The fringe protects every neighbor up to twice q. -/
def fringe (Q : Finset ℕ) (x : ℕ) := Q.filter fun q => x ≤ 2*q ∧ q ≤ x^2

theorem fringe_bound {Q : Finset ℕ} (hp : ∀ p ∈ Q, p.Prime) (x : ℕ) :
    load (fringe Q x) ≤ 8 := by
  let L := (fringe Q x).filter fun p => p < x
  let H := (fringe Q x).filter fun p => x ≤ p
  have hsub : fringe Q x ⊆ L ∪ H := by
    intro q h
    rcases lt_or_ge q x with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hh⟩)
  have hl : load L ≤ 4 := by
    apply square_window (fun q h => hp q (mem_filter.mp (mem_filter.mp h).1).1)
    intro p h q k
    obtain ⟨hq,hu,_⟩ := mem_filter.mp (mem_filter.mp k).1
    exact (mem_filter.mp h).2.le.trans (hu.trans (by
      rw [pow_two]; exact Nat.mul_le_mul_right _ (hp q hq).two_le))
  have hh : load H ≤ 4 := by
    apply square_window (fun q h => hp q (mem_filter.mp (mem_filter.mp h).1).1)
    intro p h q k
    exact (mem_filter.mp (mem_filter.mp h).1).2.2.trans
      (Nat.pow_le_pow_left (mem_filter.mp k).2 _)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((load_union L H).trans (by linarith))

/-- A finite set of labels escaping all the specified windows, with a
factor-two margin on the lower side of every window. -/
def beyondWindows (Q X : Finset ℕ) := Q \ X.biUnion (fringe Q)

theorem outside_cost {Q : Finset ℕ} (hp : ∀ p ∈ Q, p.Prime) (X : Finset ℕ) :
    load Q ≤ 8*X.card + load (beyondWindows Q X) := by
  have h : load (X.biUnion (fringe Q)) ≤ 8*X.card := by
    induction X using Finset.induction_on with
    | empty => simp [load]
    | @insert x X hx ih =>
      rw [biUnion_insert,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      exact (load_union _ _).trans (by linarith [fringe_bound hp x])
  have hs : Q ⊆ X.biUnion (fringe Q) ∪ beyondWindows Q X := by
    intro p hp
    by_cases he : p ∈ X.biUnion (fringe Q)
    · exact mem_union_left _ he
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,he⟩)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((load_union _ _).trans (add_le_add h le_rfl))

theorem outside_interval {Q X : Finset ℕ} {q : ℕ} (h : q ∈ beyondWindows Q X) :
    ∀ x ∈ X, ∀ p ∈ Icc q (2*q), p ∉ Icc x (x^2) := by
  intro x hx p hp he
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp he
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
    ⟨(mem_sdiff.mp h).1,ha.trans hu,hl.trans hb⟩⟩)


private theorem power_cover (n J : ℕ) :
    ∃ X : Finset ℕ, X.card ≤ J ∧
      ∀ p : ℕ, p < n → n ≤ p^(2^J) → ∃ x ∈ X, p ∈ Icc x (x^2) := by
  induction J with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro p h hp
    simp only [pow_zero,pow_one] at hp
    omega
  | succ J ih =>
    obtain ⟨X,hX,hcov⟩ := ih
    have hn : ∃ x : ℕ, n ≤ x^(2^(J+1)) :=
      ⟨n,Nat.le_self_pow (by positivity) _⟩
    let x := Nat.find hn
    refine ⟨insert x X,(card_insert_le _ _).trans (by omega),?_⟩
    intro p hp he
    by_cases h : n ≤ p^(2^J)
    · obtain ⟨y,hy,hm⟩ := hcov p hp h
      exact ⟨y,mem_insert_of_mem hy,hm⟩
    refine ⟨x,mem_insert_self _ _,mem_Icc.mpr ⟨Nat.find_min' hn he,?_⟩⟩
    have hh : n ≤ x^(2^(J+1)) := Nat.find_spec hn
    rw [pow_succ',pow_mul] at hh
    by_contra! hlt
    exact h (hh.trans (Nat.pow_le_pow_left hlt.le _))

/-- Even after seeing the routing, deleting every label at or above
n^(1/2^J) and any R further square windows leaves large critical mass.
The factor-two margin keeps the entire forward cluster outside. -/
theorem multiscale_escape (B M A h d D T J R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, n ≤ 2^K ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d
        ∀ f g : ℕ → ℕ, routing n G f g →
        ∀ X : Finset ℕ, X.card ≤ R →
        ∃ S ⊆ critical U G f g A h d D T, (M:ℝ) < load S ∧
          ∀ q ∈ S, ∀ p ∈ Icc q (2*q), p^(2^J) < n ∧
            ∀ x ∈ X, p ∉ Icc x (x^2) := by
  obtain ⟨N,hN⟩ := robust_escape B (M+8*(J+R)) A h d D T
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,hk,hh⟩ := hN n hn
  refine ⟨K,hk,?_⟩
  intro G hg hb U f g hf X hx
  let Q := critical U G f g A h d D T
  have hp : ∀ q ∈ Q, q.Prime ∧ 2*q < n := by
    intro q hq
    obtain ⟨c,_,a,ha,hfa,hga,hpr,_,_⟩ := critical_spec hf hq
    have hm : a ∈ misses n G := (mem_filter.mp ha).1
    obtain ⟨_,hlt,_,hd,hd'⟩ := hf a hm
    have h4 := (mem_filter.mp (mem_sdiff.mp hm).1).2
    have han := mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
    rw [hga] at hd hd'
    have hdif := Nat.dvd_sub hd hd'
    rw [show n-f a-(n-a) = a-f a by omega] at hdif
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdif
    have := hpr.two_le
    refine ⟨hpr,lt_of_le_of_lt ?_ h4⟩
    exact (Nat.mul_le_mul (by omega : 2 ≤ a) (by omega : q ≤ a)).trans
      (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨Y,hy,hcov⟩ := power_cover n J
  refine ⟨beyondWindows Q (Y ∪ X),sdiff_subset,?_,?_⟩
  · have hl : ((M+8*(J+R):ℕ):ℝ) < load Q := (hh G hg hb).2.2 f g hf
    have hc : ((Y ∪ X).card:ℝ) ≤ (J:ℝ)+R := by
      exact_mod_cast (card_union_le Y X).trans (Nat.add_le_add hy hx)
    have hu := outside_cost (Q := Q) (fun q h => (hp q h).1) (Y ∪ X)
    push_cast at hl
    linarith
  intro q hq p hpm
  have haway := outside_interval hq
  refine ⟨?_,fun x h => haway x (mem_union_right _ h) p hpm⟩
  by_contra! he
  have hlt := (mem_Icc.mp hpm).2.trans_lt (hp q (mem_sdiff.mp hq).1).2
  obtain ⟨x,hx,hm⟩ := hcov p hlt he
  exact haway x (mem_union_left _ hx) p hpm hm


private theorem large_slice {Q : Finset ℕ} (hp : ∀ q ∈ Q, q.Prime) (hl : 1 < load Q) :
    ∃ j : ℕ, 0 < j ∧ 2^j < (j+1)*(j*(Q ∩ band j).card) := by
  by_contra! hn
  have aux : ∀ i : ℕ, load (Q.filter fun q => q < 2^(i+1)) + 1/((i:ℝ)+1) ≤ 1 := by
    intro i
    induction i with
    | zero =>
      have he : (Q.filter fun q => q < 2^(0+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q h
        obtain ⟨h,h'⟩ := mem_filter.mp h
        exact (hp q h).two_le.not_gt (by simpa using h')
      rw [he]; simp [load]
    | succ i ih =>
      let j := i+1
      let S := Q ∩ band j
      have hu : load S ≤ (S.card:ℝ)/((2:ℝ)^j) := by
        calc
          _ ≤ ∑ _q ∈ S, (1:ℝ)/2^j := by
            apply sum_le_sum
            intro q h
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (mem_Ico.mp (mem_inter.mp h).2).1
          _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      have hj : 0 < (j:ℝ) := by unfold j; positivity
      have hc : ((j:ℝ)+1)*(j*S.card) ≤ (2:ℝ)^j := by exact_mod_cast hn j (Nat.succ_pos _)
      have hs : load S + 1/((j:ℝ)+1) ≤ 1/(j:ℝ) := by
        refine (add_le_add hu le_rfl).trans ?_
        field_simp
        linarith only [hc]
      have hsub : (Q.filter fun q => q < 2^(j+1)) ⊆ (Q.filter fun q => q < 2^j) ∪ S := by
        intro q h
        obtain ⟨hq,hlt⟩ := mem_filter.mp h
        rcases lt_or_ge q (2^j) with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨hq,mem_Ico.mpr ⟨h,hlt⟩⟩)
      have ht : load (Q.filter fun q => q < 2^(j+1)) ≤
          load (Q.filter fun q => q < 2^j) + load S :=
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (load_union _ _)
      unfold j at hs ht
      push_cast at hs ⊢
      linarith
  have hh := aux (Q.sup id)
  have he : (Q.filter fun q => q < 2^(Q.sup id+1)) = Q := by
    apply filter_true_of_mem
    intro q h
    have hu : q ≤ Q.sup id := le_sup (f := id) h
    exact (Nat.lt_succ_of_le hu).trans (Nat.lt_pow_self (by decide))
  rw [he] at hh
  exact hl.not_ge (le_trans (le_add_of_nonneg_right (by positivity)) hh)

private theorem distinct_owners {n K j : ℕ} {G Q : Finset ℕ} {c : ℕ → ℕ}
    (hg : Anchored n G) (hn : n ≤ 2^K) (hs : Q ⊆ band j)
    (hp : ∀ q ∈ Q, q.Prime ∧ c q ∈ G ∧ q ∣ n-c q) :
    j*Q.card ≤ K*(Q.image c).card := by
  let H := Q.image c
  have hH : H ⊆ G := by
    intro a h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (hp q hq).2.1
  let P := ∏ a ∈ H, (n-a)
  have hpos : 0 < P := by
    have h : (∏ _a ∈ H, (1:ℕ)) ≤ P :=
      prod_le_prod fun a ha => Nat.sub_pos_of_lt (hg.bound _ (hH ha))
    simp only [prod_const_one] at h
    exact h
  have hsub : Q ⊆ P.primeFactors := by
    intro q h
    exact Nat.mem_primeFactors.mpr ⟨(hp q h).1,(hp q h).2.2.trans
      (dvd_prod_of_mem (fun a => n-a) (mem_image_of_mem c h)),hpos.ne'⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _q ∈ Q, 2^j := by rw [prod_const,pow_mul]
    _ ≤ ∏ q ∈ Q, q := prod_le_prod fun q h => (mem_Ico.mp (hs h)).1
    _ ≤ P := Nat.le_of_dvd hpos ((prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
      (Nat.prod_primeFactors_dvd _))
    _ ≤ ∏ _a ∈ H, 2^K := prod_le_prod fun a _ => (Nat.sub_le n a).trans hn
    _ = _ := by rw [prod_const,pow_mul]

set_option maxHeartbeats 1200000 in
/-- A bounded scan would require many different overloaded owners in
a single dyadic band of labels, all delayed or all clustered. The band
lies above any prescribed power of the bit cutoff and below any fixed
positive power of n. Additional windows may be chosen after routing. -/
theorem owner_population (B A h d D T J L R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, n ≤ 2^K ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d
        ∀ f g : ℕ → ℕ, routing n G f g →
        ∀ X : Finset ℕ, X.card ≤ R →
        ∃ j : ℕ, ∃ W ⊆ band j, ∃ c : ℕ → ℕ,
          0 < j ∧ 2^j < (j+1)*(K*(W.image c).card) ∧
          (∀ q ∈ W, q.Prime ∧ K^(2^L) ≤ q ∧ c q ∈ intense U G f g D T ∧
            q ∈ labelsAt U f g (c q) ∧ q ∣ n-c q ∧
            ∀ p ∈ Icc q (2*q), p^(2^J) < n ∧ ∀ x ∈ X, p ∉ Icc x (x^2)) ∧
          ((∀ q ∈ W, A*q < c q) ∨
           (∀ q ∈ W, c q ≤ A*q ∧ d ≤ (neighbors (labelsAt U f g (c q)) h q).card)) := by
  obtain ⟨N,hN⟩ := multiscale_escape B 2 A h d D T J (L+R)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,hk,hh⟩ := hN n hn
  refine ⟨K,hk,?_⟩
  intro G hg hb U f g hf X hx
  obtain ⟨Y,hy,hcov⟩ := power_cover (K^(2^L)) L
  obtain ⟨S,hs,hl,hw⟩ := hh G hg hb f g hf (Y ∪ X)
    ((card_union_le _ _).trans (Nat.add_le_add hy hx))
  have ho : ∀ q ∈ S, ∃ b ∈ intense U G f g D T, q ∈ retained U f g A h d b :=
    fun _ h => mem_biUnion.mp (hs h)
  choose! c hc using ho
  have hu : U ⊆ misses n G := filter_subset _ _
  have hv : ∀ q ∈ S, q.Prime ∧ K^(2^L) ≤ q ∧ c q ∈ G ∧ q ∣ n-c q := by
    intro q hq
    have hm := (mem_sdiff.mp (hc q hq).2).1
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    obtain ⟨ha,hfa⟩ := mem_filter.mp ha
    obtain ⟨hb,hlt,hp,hd,hd'⟩ := hf a (hu ha)
    rw [hfa] at hb hlt hd
    rw [he] at hp hd hd'
    have hnear := remaining_constrained hg (Subset.refl (exceptions n G A h d))
      ha (c q) hb hlt q hp hd hd'
    have hqk := hnear.2.1 q hp hd
    refine ⟨hp,?_,hb,hd⟩
    by_contra! hl
    obtain ⟨x,hx',hm⟩ := hcov q hl (Nat.pow_le_pow_left hqk.le _)
    exact (hw q hq q (mem_Icc.mpr ⟨le_rfl,by omega⟩)).2 x (mem_union_left _ hx') hm
  let F := S.filter fun q => A*q < c q
  have hsplit : ∃ Z ⊆ S, 1 < load Z ∧
      ((∀ q ∈ Z, A*q < c q) ∨ ∀ q ∈ Z, c q ≤ A*q) := by
    by_cases he : 1 < load F
    · exact ⟨F,filter_subset _ _,he,.inl (fun _ h => (mem_filter.mp h).2)⟩
    have hsum : load (S \ F) + load F = load S := sum_sdiff (filter_subset _ _)
    refine ⟨S \ F,sdiff_subset,by push_cast at hl; linarith,.inr ?_⟩
    intro q h
    exact le_of_not_gt fun he => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)
  obtain ⟨Z,hz,hlz,hor⟩ := hsplit
  obtain ⟨j,hj,hsize⟩ := large_slice (fun q h => (hv q (hz h)).1) hlz
  let W := Z ∩ band j
  have hW : W ⊆ S := inter_subset_left.trans hz
  have hcard := distinct_owners (c := c) (Q := W) hg hk inter_subset_right (fun q h =>
    ⟨(hv q (hW h)).1,(hv q (hW h)).2.2⟩)
  refine ⟨j,W,inter_subset_right,c,hj,hsize.trans_le (Nat.mul_le_mul_left _ hcard),?_,?_⟩
  · intro q hq
    obtain ⟨hp,hlo,_,hd⟩ := hv q (hW hq)
    obtain ⟨hi,hr⟩ := hc q (hW hq)
    refine ⟨hp,hlo,hi,(mem_sdiff.mp hr).1,hd,?_⟩
    intro p hpm
    have ht := hw q (hW hq) p hpm
    exact ⟨ht.1,fun x h => ht.2 x (mem_union_right _ h)⟩
  rcases hor with hor|hor
  · exact .inl (fun q h => hor q (mem_inter.mp h).1)
  right
  intro q hq
  have hle := hor q (mem_inter.mp hq).1
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (hc q (hW hq)).2
  exact ⟨hle,le_of_not_gt fun h => hb (mem_filter.mpr ⟨ha,hle,h⟩)⟩


#print axioms polynomial_cluster
#print axioms square_window
#print axioms fringe_bound
#print axioms outside_cost
#print axioms outside_interval
#print axioms multiscale_escape
#print axioms owner_population

/-! ## Simultaneous realization at one endpoint

First force overload inside a short prefix. For a prescribed subset of
its labels, write the later translate as their product times a quotient
avoiding the prefix sieve. This controls the entire prefix incidence
pattern, including blockers outside the band. Sum over unordered pairs
after discarding pairs belonging to a single owner. -/

/-- A row with prescribed step, allowing composite steps without an owner.
The quotient must avoid the entire forbidden prime set. -/
def cleanRow (n p : ℕ) (P : Finset ℕ) :=
  (range n).filter fun a => ∃ u, n-a = u*p ∧ ∀ q ∈ P, ¬ q ∣ u

private theorem clean_strip {n p k j : ℕ} {P : Finset ℕ}
    (hp : 0 < p) (hk : 2*k*p ≤ n) (hP : ∀ q ∈ P, q.Prime)
    (hj : 0 < j) (hr : P.card+1 ≤ 2^j) (hl : 2^depthScale j ≤ k) :
    1 ≤ 32*(depthScale j:ℝ)*p*load ((cleanRow n p P).filter fun a => k*p ≤ a ∧ a < 2*k*p) := by
  let y := n/p-k
  let x := n/p-2*k
  let S := (cleanRow n p P).filter fun a => k*p ≤ a ∧ a < 2*k*p
  have hn := (Nat.le_div_iff_mul_le hp).mpr hk
  have he : y-x = k := by unfold x y; omega
  have hmul := Nat.div_mul_le_self n p
  have hrem := Nat.lt_div_mul_add (a := n) hp
  have hb : ∀ u ∈ freeWindow P x y, u*p ≤ n := fun u h =>
    (Nat.mul_le_mul_right p ((window_mem.mp h).2.1.trans (Nat.sub_le _ _))).trans hmul
  have hs : (freeWindow P x y).card ≤ S.card := by
    apply card_le_card_of_injOn (fun u => n-u*p)
    · intro u h
      have ht := hb u h
      obtain ⟨h1,h2,h3⟩ := window_mem.mp h
      have h4 := Nat.mul_le_mul_right p (show u+k ≤ n/p by unfold y at h2; omega)
      have h5 := Nat.mul_le_mul_right p (show n/p+1 ≤ u+2*k by unfold x at h1; omega)
      rw [add_mul] at h4
      rw [add_mul,add_mul,one_mul] at h5
      change n-u*p ∈ S
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
        u,Nat.sub_sub_self ht,h3⟩,by omega,by omega⟩
    · intro u h v h' huv
      have := hb u h
      have := hb v h'
      exact Nat.eq_of_mul_eq_mul_right hp (by dsimp at huv; omega)
  have hw := depth_window (x := x) (y := y) hP hj hr (he.symm ▸ hl : 2^depthScale j ≤ y-x)
  rw [he] at hw
  have hc : (k:ℝ) ≤ 16*(depthScale j:ℝ)*S.card := by
    exact_mod_cast hw.trans (Nat.mul_le_mul_left _ hs)
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hl
  have hm := load_lb (T := S) (x := 2*k*p) (by
    intro a ha
    obtain ⟨_,h1,h2⟩ := mem_filter.mp ha
    exact ⟨(Nat.mul_pos hkp hp).trans_le h1,h2.le⟩)
  push_cast at hm
  change 1 ≤ 32*(depthScale j:ℝ)*p*load S
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  linarith only [hc,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 16*depthScale j)]

theorem clean_mass {n p m C j : ℕ} {P : Finset ℕ} (hp : 0 < p)
    (hk : 2^(5*m)*p ≤ n) (hc : 0 < C) (hP : ∀ q ∈ P, q.Prime)
    (hj : 0 < j) (hr : P.card+1 ≤ 2^j) (hm : 32*depthScale j*C ≤ m) :
    (C:ℝ)/p ≤ load ((cleanRow n p P).filter fun a => 2^(4*m)*p ≤ a ∧ a < 2^(5*m)*p) := by
  let k := fun i : ℕ => 2^(4*m+i)
  have hu : ∀ i < m, 2*k i*p ≤ 2^(5*m)*p := by
    intro i hi
    apply Nat.mul_le_mul_right
    unfold k
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : ∀ i, 2^depthScale j ≤ k i := by
    intro i
    have h := Nat.le_mul_of_pos_right (32*depthScale j) hc
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let S := fun i => (cleanRow n p P).filter fun a => k i*p ≤ a ∧ a < 2*k i*p
  let V := (cleanRow n p P).filter fun a => 2^(4*m)*p ≤ a ∧ a < 2^(5*m)*p
  have hsub : ∀ i < m, S i ⊆ V := by
    intro i hi a ha
    obtain ⟨he,h1,h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨he,(Nat.mul_le_mul_right p (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_add_right (4*m) i))).trans h1,h2.trans_le (hu i hi)⟩
  have hs := sum_load_le hsub (by
    intro i _ j _ hij a ha c hc
    have he : 2*k i ≤ k j := by
      unfold k
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (mem_filter.mp ha).2.2.trans_le
      ((Nat.mul_le_mul_right p he).trans (mem_filter.mp hc).2.1))
  have ha := sum_le_sum (s := range m) (fun i hi =>
    clean_strip hp ((hu i (mem_range.mp hi)).trans hk) hP hj hr (hl i))
  rw [← mul_sum] at ha
  have hw : (m:ℝ) ≤ 32*(depthScale j:ℝ)*p*load V := by
    simpa using ha.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hJ : 0 < depthScale j := by unfold depthScale; positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 32*depthScale j)
  have he : 32*(depthScale j:ℝ)*C ≤ m := by exact_mod_cast hm
  change _ ≤ _ * (load V * (p:ℝ))
  linarith only [he,hw]


def prefixSieve (n s : ℕ) (G : Finset ℕ) :=
  blockerPrimes n (G ∩ range (2^s)) ∪ (range (2^s)).filter Nat.Prime

/-- Later rejections with exactly the prescribed prime support in the sieve. -/
def patternHits (n s : ℕ) (G T : Finset ℕ) :=
  (misses n G).filter fun a => 2^s ≤ a ∧
    ∀ p ∈ prefixSieve n s G, p ∣ n-a ↔ p ∈ T

theorem pattern_owners {n s a : ℕ} {G T : Finset ℕ} {c : ℕ → ℕ}
    (hg : Anchored n G) (hc : ∀ q ∈ T, q.Prime ∧ c q ∈ G ∧ q ∣ n-c q)
    (ha : a ∈ patternHits n s G T) (b : ℕ) (hb : b ∈ G) (hl : b < 2^s) :
    serves n b a ↔ b ∈ T.image c := by
  have aux : ∀ p : ℕ, p.Prime → p ∣ n-b → (p ∣ n-a ↔ p ∈ T) := by
    intro p hp hd
    exact (mem_filter.mp ha).2.2 p (mem_union_left _ (mem_biUnion.mpr
      ⟨b,mem_inter.mpr ⟨hb,mem_range.mpr hl⟩,Nat.mem_primeFactors.mpr
        ⟨hp,hd,(Nat.sub_pos_of_lt (hg.bound b hb)).ne'⟩⟩))
  constructor
  · intro he
    obtain ⟨p,hp,hd,hb'⟩ := Nat.Prime.not_coprime_iff_dvd.mp he.2
    have ht := (aux p hp hb').mp hd
    obtain ⟨_,hc',hd'⟩ := hc p ht
    refine mem_image.mpr ⟨p,ht,?_⟩
    by_contra h
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd',hb'⟩ (hg.pair _ hc' _ hb h)
  intro h
  obtain ⟨p,ht,rfl⟩ := mem_image.mp h
  obtain ⟨hp,_,hd⟩ := hc p ht
  exact ⟨hl.trans_le (mem_filter.mp ha).2.1,
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(aux p hp hd).mpr ht,hd⟩⟩

set_option maxHeartbeats 900000 in
theorem pattern_mass {n K s : ℕ} {G T : Finset ℕ}
    (hg : Anchored n G) (hn : n ≤ 2^K) (hk : K ≤ 2^s)
    (hs : 1000000 ≤ s) (hroom : (2^(s^8))^4 ≤ n)
    (ht : T.Nonempty) (hsize : T.card ≤ s)
    (ho : ∀ q ∈ T, q.Prime ∧ q < 2^s ∧ ∃ b ∈ G, b < 2^s ∧ q ∣ n-b) :
    (s:ℝ)^5 / ((∏ q ∈ T, q : ℕ) : ℝ) ≤ load (patternHits n s G T) := by
  let P := prefixSieve n s G
  let p := ∏ q ∈ T, q
  let m := 51200*s^7
  have hp : 0 < p := by
    have h : (∏ _q ∈ T, (1:ℕ)) ≤ p := prod_le_prod fun q h => (ho q h).1.pos
    simp only [prod_const_one] at h
    exact h
  have hu : p ≤ 2^(s^2) := by
    calc
      _ ≤ ∏ _q ∈ T, 2^s := prod_le_prod fun q h => (ho q h).2.1.le
      _ ≤ _ := by rw [prod_const,pow_two]; exact (Nat.pow_le_pow_right
        (by positivity : 0 < 2^s) hsize).trans_eq (pow_mul 2 s s).symm
  have hP : ∀ q ∈ P, q.Prime := by
    intro q h
    rcases mem_union.mp h with h|h
    · obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
      exact Nat.prime_of_mem_primeFactors hh
    exact (mem_filter.mp h).2
  have hr : P.card+1 ≤ 2^(4*s) := by
    have ht := pool_bits (H := G ∩ range (2^s)) (L := 1) (m := K)
      hg inter_subset_left (by simpa)
    rw [one_mul] at ht
    have hc : (G ∩ range (2^s)).card ≤ 2^s := (card_le_card inter_subset_right).trans_eq
      (card_range _)
    have h1 : P.card ≤ 2^s*2^s+2^s := (card_union_le _ _).trans
      (Nat.add_le_add (ht.trans (Nat.mul_le_mul hk hc))
        ((card_filter_le _ _).trans_eq (card_range _)))
    have h2 : 2 ≤ 2^s := Nat.le_self_pow (by omega) _
    rw [mul_comm 4 s,pow_mul]
    nlinarith [Nat.mul_le_mul_left (2^s*2^s) h2,
      Nat.pow_le_pow_right (i := 3) (j := 4) (by positivity : 0 < 2^s) (by decide)]
  have hm : 32*depthScale (4*s)*s^5 ≤ m := by unfold depthScale m; exact le_of_eq (by ring)
  have hh : 2^(5*m)*p ≤ 2^(s^8) := by
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold m
    linarith only [Nat.mul_le_mul_right (s^7) hs,
      Nat.pow_le_pow_right (i := 2) (j := 7) (by omega : 0 < s) (by decide),Nat.zero_le (s^7)]
  have hx := (Nat.le_self_pow (by decide : 4 ≠ 0) (2^(s^8))).trans hroom
  have hmass := clean_mass hp (hh.trans hx) (by positivity : 0 < s^5) hP
    (by omega : 0 < 4*s) hr hm
  rw [Nat.cast_pow] at hmass
  refine hmass.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro a ha
  obtain ⟨ha,h1,h2⟩ := mem_filter.mp ha
  obtain ⟨han,u,he,hfree⟩ := mem_filter.mp ha
  have hlow : 2^s ≤ a := by
    have hsm : s ≤ 4*m := by unfold m; have := Nat.le_self_pow (by decide : 7 ≠ 0) s; omega
    exact (Nat.pow_le_pow_right (by decide) hsm).trans ((Nat.le_mul_of_pos_right _ hp).trans h1)
  have h4 := (Nat.pow_lt_pow_left (h2.trans_le hh) (by decide : 4 ≠ 0)).trans_le hroom
  have hpat : ∀ q ∈ P, q ∣ n-a ↔ q ∈ T := by
    intro q hq
    rw [he]
    exact ⟨fun h => in_prime_product (hP q hq) (fun q h => (ho q h).1)
        (((hP q hq).dvd_mul.mp h).resolve_left (hfree q hq)),
      fun h => dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q) h) _⟩
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨han,h4⟩,?_⟩,hlow,hpat⟩
  intro h
  obtain ⟨q,hq⟩ := ht
  obtain ⟨hq',hl,b,hb,hb',hd⟩ := ho q hq
  have hd' := (hpat q (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hl,hq'⟩))).mpr hq
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq',hd',hd⟩ (hg.pair a h b hb (by omega))


def crossPairs (W : Finset ℕ) (c : ℕ → ℕ) :=
  (W ×ˢ W).filter fun z => z.1 < z.2 ∧ c z.1 ≠ c z.2

def pairHits (n s : ℕ) (G W : Finset ℕ) (c : ℕ → ℕ) :=
  (crossPairs W c).biUnion fun z => patternHits n s G {z.1,z.2}

private theorem cross_count {n K j : ℕ} {G W : Finset ℕ} {c : ℕ → ℕ}
    (hg : Anchored n G) (hn : n ≤ 2^K) (hj : 0 < j) (hs : W ⊆ band j)
    (hp : ∀ q ∈ W, q.Prime ∧ c q ∈ G ∧ q ∣ n-c q)
    (hl : 2*K ≤ W.card) : W.card^2 ≤ 4*(crossPairs W c).card := by
  let E := (W ×ˢ W).filter fun z => c z.1 = c z.2
  let D := crossPairs W c
  have he : E.card ≤ K*W.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun a h => (mem_product.mp (mem_filter.mp h).1).1) _ ?_
    intro q hq
    let V := W.filter fun p => c p = c q
    have hv : V ⊆ W := filter_subset _ _
    have hc := distinct_owners (c := c) hg hn (hv.trans hs) (fun p h => hp p (hv h))
    have hsub : V.image c ⊆ {c q} := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (mem_filter.mp hp).2
    have hu := card_le_card hsub
    rw [card_singleton] at hu
    have hb := (Nat.le_mul_of_pos_left _ hj).trans (hc.trans (Nat.mul_le_mul_left K hu))
    rw [mul_one] at hb
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) hb
    · intro z hz
      obtain ⟨h,hz⟩ := mem_filter.mp hz
      obtain ⟨h,he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_product.mp h).2,he.symm.trans (congrArg c hz)⟩
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hsub : W ×ˢ W ⊆ E ∪ (D ∪ D.image Prod.swap) := by
    rintro ⟨p,q⟩ h
    by_cases he : c p = c q
    · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
    apply mem_union_right
    rcases lt_or_ge p q with hlt|hle
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hlt,he⟩)
    have hlt : q < p := lt_of_le_of_ne hle (fun e => he (congrArg c e.symm))
    exact mem_union_right _ (mem_image.mpr ⟨(q,p),mem_filter.mpr
      ⟨mem_product.mpr (mem_product.mp h).symm,hlt,Ne.symm he⟩,rfl⟩)
  have hh := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add he ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))
  rw [card_product] at hh
  change W.card^2 ≤ 4*D.card
  linarith only [hh,Nat.mul_le_mul_right W.card hl]

theorem pair_exact {n s : ℕ} {G W : Finset ℕ} {c : ℕ → ℕ} (hg : Anchored n G)
    (hp : ∀ q ∈ W, q.Prime ∧ c q ∈ G ∧ q ∣ n-c q)
    {a : ℕ} (ha : a ∈ pairHits n s G W c) :
    a ∈ misses n G ∧ 2^s ≤ a ∧ ∃ p ∈ W, ∃ q ∈ W, p < q ∧ c p ≠ c q ∧
      (∀ r ∈ prefixSieve n s G, r ∣ n-a ↔ r = p ∨ r = q) ∧
      ∀ b ∈ G, b < 2^s → (serves n b a ↔ b = c p ∨ b = c q) := by
  obtain ⟨⟨p,q⟩,h,hh⟩ := mem_biUnion.mp ha
  obtain ⟨h,hl,he⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_product.mp h
  change a ∈ patternHits n s G {p,q} at hh
  obtain ⟨hm,hd,hr⟩ := mem_filter.mp hh
  refine ⟨hm,hd,p,h1,q,h2,hl,he,?_,?_⟩
  · simpa only [mem_insert,mem_singleton] using hr
  intro b hb hlt
  have hsub : ({p,q} : Finset ℕ) ⊆ W := insert_subset h1 (singleton_subset_iff.mpr h2)
  simpa only [image_insert,image_singleton,mem_insert,mem_singleton] using
    pattern_owners (c := c) hg (fun r h => hp r (hsub h)) hh b hb hlt

private theorem pair_sum {n s : ℕ} {G W : Finset ℕ} {c : ℕ → ℕ}
    (hp : ∀ q ∈ W, q.Prime ∧ q < 2^s) :
    load (pairHits n s G W c) =
      ∑ z ∈ crossPairs W c, load (patternHits n s G {z.1,z.2}) := by
  let F := fun z : ℕ × ℕ => patternHits n s G {z.1,z.2}
  have hdis : (↑(crossPairs W c) : Set (ℕ × ℕ)).PairwiseDisjoint F := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hx,hx',_⟩ := mem_filter.mp hx
    obtain ⟨hy,hy',_⟩ := mem_filter.mp hy
    have hiff : ∀ r ∈ W, r = x.1 ∨ r = x.2 ↔ r = y.1 ∨ r = y.2 := by
      intro r h
      have hr : r ∈ prefixSieve n s G := mem_union_right _
        (mem_filter.mpr ⟨mem_range.mpr (hp r h).2,(hp r h).1⟩)
      simpa only [mem_insert,mem_singleton] using
        ((mem_filter.mp ha).2.2 r hr).symm.trans ((mem_filter.mp hb).2.2 r hr)
    have h1 := (hiff x.1 (mem_product.mp hx).1).mp (.inl rfl)
    have h2 := (hiff x.2 (mem_product.mp hx).2).mp (.inr rfl)
    exact hne (Prod.ext (by omega) (by omega))
  exact sum_biUnion hdis


/-- Distinct pairs of labels give disjoint families, even when one owner
occurs with several labels. Same-owner pairs are removed before charging. -/
theorem pair_mass {n K s j : ℕ} {G W : Finset ℕ} {c : ℕ → ℕ}
    (hg : Anchored n G) (hn : n ≤ 2^K) (hk : K ≤ 2^s)
    (hs : 1000000 ≤ s) (hroom : (2^(s^8))^4 ≤ n)
    (hj : 0 < j) (hband : W ⊆ band j) (hlarge : 2^j < (j+1)*(j*W.card))
    (hpop : 2*K ≤ W.card)
    (hp : ∀ q ∈ W, q.Prime ∧ q < 2^s ∧ c q ∈ G ∧ c q < 2^s ∧ q ∣ n-c q) :
    (s:ℝ) ≤ 64 * load (pairHits n s G W c) := by
  have hne : W.Nonempty := card_pos.mp (by
    by_contra! h
    simp [show W.card = 0 by omega] at hlarge)
  obtain ⟨q,hq⟩ := hne
  have hjs : j < s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((mem_Ico.mp (hband hq)).1.trans_lt (hp q hq).2.1)
  let D := crossPairs W c
  let Y := (2:ℕ)^(j+1)
  have h1 : Y ≤ 2*(s*(s*W.card)) := by
    unfold Y
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (hlarge.le.trans (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_right _ hjs.le)))
  have h2 : W.card^2 ≤ 4*D.card := cross_count hg hn hj hband (fun p h =>
    ⟨(hp p h).1,(hp p h).2.2.1,(hp p h).2.2.2.2⟩) hpop
  have h3 : Y^2 ≤ 16*s^4*D.card := by
    refine (Nat.pow_le_pow_left h1 2).trans ?_
    linarith only [Nat.mul_le_mul_left (4*s^4) h2]
  have h4 : (D.card:ℝ)*((s:ℝ)^5/(Y:ℝ)^2) ≤ load (pairHits n s G W c) := by
    rw [pair_sum (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,hlt,_⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have ht : ({z.1,z.2} : Finset ℕ) ⊆ W := insert_subset h1 (singleton_subset_iff.mpr h2)
    have hm := pattern_mass (T := {z.1,z.2}) hg hn hk hs hroom (by simp)
      (by rw [card_pair hlt.ne]; omega) (by
        intro p h
        obtain ⟨hp,hu,hg,hl,hd⟩ := hp p (ht h)
        exact ⟨hp,hu,c p,hg,hl,hd⟩)
    rw [prod_pair hlt.ne] at hm
    have hle : z.1*z.2 ≤ Y^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (mem_Ico.mp (hband h1)).2.le (mem_Ico.mp (hband h2)).2.le
    have hp1 := (hp _ h1).1.pos
    have hp2 := (hp _ h2).1.pos
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast hle)) hm
  have hh : (Y:ℝ)^2 ≤ 16*(s:ℝ)^4*D.card := by exact_mod_cast h3
  have hy : 0 < (Y:ℝ) := by unfold Y; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) s),
    show (0:ℝ) ≤ (s:ℝ)^5*D.card by positivity]


set_option maxHeartbeats 1600000 in
/-- Every bounded scan would force unbounded later reciprocal mass
with exactly two prefix owners from one overloaded band. Both the
routing and the delay / cluster split refer to the same endpoint. -/
theorem simultaneous_pairs (B M A h d D T : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ K s : ℕ, n ≤ 2^K ∧ K ≤ 2^s ∧
      1000000 ≤ s ∧ (2^(s^8))^4 ≤ n ∧
      ∀ G : Finset ℕ, Anchored n G → load G ≤ B →
        let U := hardSet n G K A h d ∩ range (2^s)
        ∀ f g : ℕ → ℕ, routing n G f g →
        ∃ j : ℕ, ∃ W ⊆ band j, ∃ c : ℕ → ℕ,
          0 < j ∧ 2^j < (j+1)*(K*(W.image c).card) ∧
          (∀ q ∈ W, q.Prime ∧ K^8 ≤ q ∧ q < 2^s ∧ c q ∈ G ∧ c q < 2^s ∧
            q ∣ n-c q ∧ c q ∈ intense U G f g D T ∧ q ∈ labelsAt U f g (c q)) ∧
          ((∀ q ∈ W, A*q < c q) ∨
            (∀ q ∈ W, c q ≤ A*q ∧ d ≤ (neighbors (labelsAt U f g (c q)) h q).card)) ∧
          (M:ℝ) < load (pairHits n s G W c) := by
  obtain ⟨N,hN⟩ := early_robust_escape B 26 A h d D T (1000000+64*M)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨K,s,hk,hks,hs,hroom,hh⟩ := hN n hn
  refine ⟨K,s,hk,hks,by omega,hroom,?_⟩
  intro G hg hb U f g hf
  obtain ⟨_,hcon,hload⟩ := hh G hg hb
  let Q := critical U G f g A h d D T
  have ho : ∀ q ∈ Q, ∃ b ∈ intense U G f g D T, q ∈ retained U f g A h d b :=
    fun _ h => mem_biUnion.mp h
  choose! c hc using ho
  have hv : ∀ q ∈ Q, q.Prime ∧ K < q ∧ q < 2^s ∧ c q ∈ G ∧ c q < 2^s ∧ q ∣ n-c q := by
    intro q hq
    obtain ⟨a,ha,he⟩ := mem_image.mp (mem_sdiff.mp (hc q hq).2).1
    obtain ⟨ha,hfa⟩ := mem_filter.mp ha
    have hm : a ∈ misses n G := (mem_filter.mp (mem_inter.mp ha).1).1
    have hu := mem_range.mp (mem_inter.mp ha).2
    obtain ⟨hb,hlt,hp,hd,hd'⟩ := hf a hm
    rw [hfa] at hb hlt hd
    rw [he] at hp hd hd'
    have hqk := (hcon a ha (c q) hb hlt q hp hd hd').2.1 q hp hd
    have han := mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
    have hdiff := Nat.dvd_sub hd hd'
    rw [show n-c q-(n-a) = a-c q by omega] at hdiff
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiff
    exact ⟨hp,hqk,by omega,hb,hlt.trans hu,hd⟩
  obtain ⟨Y,hy,hcov⟩ := power_cover (K^8) 3
  let S := beyondWindows Q Y
  have hsQ : S ⊆ Q := sdiff_subset
  have hlo : ∀ q ∈ S, K^8 ≤ q := by
    intro q h
    by_contra! hl
    have hqk := (hv q (hsQ h)).2.1
    obtain ⟨x,hx,hm⟩ := hcov q hl (Nat.pow_le_pow_left hqk.le 8)
    exact outside_interval h x hx q (mem_Icc.mpr ⟨le_rfl,by omega⟩) hm
  have hl : 2 < load S := by
    have ht : ((26:ℕ):ℝ) < load Q := hload f g hf
    have hcost := outside_cost (Q := Q) (fun q h => (hv q h).1) Y
    have hle : (Y.card:ℝ) ≤ 3 := by exact_mod_cast hy
    change 2 < load (beyondWindows Q Y)
    push_cast at ht
    linarith
  let F := S.filter fun q => A*q < c q
  have hsplit : ∃ Z ⊆ S, 1 < load Z ∧
      ((∀ q ∈ Z, A*q < c q) ∨ ∀ q ∈ Z, c q ≤ A*q) := by
    by_cases he : 1 < load F
    · exact ⟨F,filter_subset _ _,he,.inl (fun _ h => (mem_filter.mp h).2)⟩
    have hsum : load (S \ F) + load F = load S := sum_sdiff (filter_subset _ _)
    refine ⟨S \ F,sdiff_subset,by linarith,.inr ?_⟩
    intro q h
    exact le_of_not_gt fun he => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)
  obtain ⟨Z,hz,hlz,hor⟩ := hsplit
  obtain ⟨j,hj,hsize⟩ := large_slice (fun q h => (hv q (hsQ (hz h))).1) hlz
  let W := Z ∩ band j
  have hW : W ⊆ S := inter_subset_left.trans hz
  have hp : ∀ q ∈ W, q.Prime ∧ q < 2^s ∧ c q ∈ G ∧ c q < 2^s ∧ q ∣ n-c q := by
    intro q hq
    obtain ⟨hp,_,hh⟩ := hv q (hsQ (hW hq))
    exact ⟨hp,hh⟩
  have hcard := distinct_owners (c := c) (Q := W) hg hk inter_subset_right (fun q h =>
    ⟨(hp q h).1,(hp q h).2.2.1,(hp q h).2.2.2.2⟩)
  have hpop : 2*K ≤ W.card := by
    have hne : W.Nonempty := card_pos.mp (by
      by_contra! h
      change 2^j < (j+1)*(j*W.card) at hsize
      simp [show W.card = 0 by omega] at hsize)
    obtain ⟨q,hq⟩ := hne
    obtain ⟨ho1,ho2⟩ := mem_Ico.mp (mem_inter.mp hq).2
    have hkn : 2^s ≤ 2^K := by
      have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (by decide : 8 ≠ 0) s)
      exact hl.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (hroom.trans hk))
    have hsk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hkn
    have hjk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (ho1.trans_lt ((hp q hq).2.1.trans_le hkn))
    by_contra! hbad
    have hh := Nat.mul_le_mul (show j+1 ≤ K by omega) (Nat.mul_le_mul hjk.le hbad.le)
    have h8 := (hlo q (hW hq)).trans_lt ho2
    rw [pow_succ 2 j] at h8
    have h3 := Nat.pow_le_pow_right (i := 4) (j := 8) (by omega : 0 < K) (by decide)
    change 2^j < (j+1)*(j*W.card) at hsize
    linarith only [h3,h8,hsize,hh,Nat.mul_le_mul_right (K^3) (by omega : 4 ≤ K)]
  refine ⟨j,W,inter_subset_right,c,hj,hsize.trans_le (Nat.mul_le_mul_left _ hcard),?_,?_,?_⟩
  · intro q hq
    obtain ⟨hp,hu,hb,hl,hd⟩ := hp q hq
    obtain ⟨hi,hr⟩ := hc q (hsQ (hW hq))
    exact ⟨hp,hlo q (hW hq),hu,hb,hl,hd,hi,(mem_sdiff.mp hr).1⟩
  · rcases hor with hor|hor
    · exact .inl (fun q h => hor q (mem_inter.mp h).1)
    right
    intro q hq
    have hle := hor q (mem_inter.mp hq).1
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (hc q (hsQ (hW hq))).2
    exact ⟨hle,le_of_not_gt fun h => hb (mem_filter.mpr ⟨ha,hle,h⟩)⟩
  have hm := pair_mass hg hk hks (by omega) hroom hj inter_subset_right hsize hpop hp
  have hs' : 64*(M:ℝ) < s := by exact_mod_cast (show 64*M < s by omega)
  linarith only [hm,hs']

#print axioms early_mixed_escape
#print axioms early_robust_escape
#print axioms critical_mono
#print axioms clean_mass
#print axioms pattern_owners
#print axioms pattern_mass
#print axioms pair_exact
#print axioms pair_mass
#print axioms simultaneous_pairs

/-! ## Simultaneous reuse on disjoint exact-incidence families

Replay the seed up to a selected c. Give c every prime larger than c
through the test window. Subsequent selected offsets differ from c
by smooth numbers. Congruence classes realize all prescribed traces
simultaneously, with no other blockers on the pair families. -/

private theorem mask_conflict {n N a b c : ℕ} (ha : a ≤ c) (hb : b < a)
    (hn : c < n) (hN : c < N) (hr : agrees c n N)
    (h : ¬ Nat.Coprime (n-a) (n-b)) : ¬ Nat.Coprime (N-a) (N-b) := by
  obtain ⟨p,hp,h1,h2⟩ := conflict (by omega : a ≤ n) (by omega : b ≤ n) h
  have hd := (Nat.modEq_iff_dvd' hb.le).mp (h2.trans h1.symm)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) hd
  have he := (hr p hp (by omega)).symm
  exact same_prime hp (by omega) (by omega) (h1.trans he) (h2.trans he)

private theorem replay_scan {n N c : ℕ} {G H : Finset ℕ} (hg : Anchored n G)
    (hh : Anchored N H) (hn : c < n) (hN : c < N) (hr : agrees c n N) :
    ∀ a ≤ c, a ∈ G ↔ a ∈ H := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    constructor
    · intro h
      by_contra he
      obtain ⟨b,hb,hlt,hbad⟩ := hh.reject a (by omega) he
      exact mask_conflict ha hlt hN hn (fun p hp h => (hr p hp h).symm) hbad
        (hg.pair a h b ((ih b hlt (by omega)).mpr hb) hlt.ne')
    intro h
    by_contra he
    obtain ⟨b,hb,hlt,hbad⟩ := hg.reject a (by omega) he
    exact mask_conflict ha hlt hn hN hr hbad
      (hh.pair a h b ((ih b hlt (by omega)).mp hb) hlt.ne')

private def friable (c X : ℕ) :=
  (Icc 1 X).filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ≤ c

private theorem friable_bound (X c : ℕ) : load (friable (c+1) X) ≤ (c:ℝ)+1 := by
  induction c with
  | zero =>
    have hs : friable 1 X ⊆ {1} := by
      intro a ha
      rw [mem_singleton]
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      exact hp.one_lt.not_ge ((mem_filter.mp ha).2 p hp hd)
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (by simp)
  | succ c ih =>
    let S := friable (c+2) X
    let U := S.image fun a => (c+2)*a
    have hs : S ⊆ friable (c+1) X ∪ U := by
      intro a ha
      by_cases h : a ∈ friable (c+1) X
      · exact mem_union_left _ h
      obtain ⟨hl,hf⟩ := mem_filter.mp ha
      have hh : ¬ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ c+1 :=
        fun he => h (mem_filter.mpr ⟨hl,he⟩)
      push Not at hh
      obtain ⟨p,hp,hd,hgt⟩ := hh
      have := hf p hp hd
      obtain ⟨b,rfl⟩ := hd
      obtain ⟨ha,hu⟩ := mem_Icc.mp hl
      apply mem_union_right
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_mul_pos_left ha,(Nat.le_mul_of_pos_left _ hp.pos).trans hu⟩,
        fun q hq hd => hf q hq (dvd_mul_of_dvd_right hd _)⟩,by rw [show c+2=p by omega]⟩
    have he : ((c:ℝ)+2)*load U = load S := by
      have hi : Set.InjOn (fun a : ℕ => (c+2)*a) ↑S :=
        fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e
      unfold load U
      rw [sum_image hi,mul_sum]
      apply sum_congr rfl
      intro a ha
      have := (mem_Icc.mp (mem_filter.mp ha).1).1
      push_cast
      field_simp
    have hh : load S ≤ ((c:ℝ)+1) + load U :=
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((load_union _ _).trans (add_le_add ih le_rfl))
    change load S ≤ _
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < c+1)
    linarith only [he,mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ c+2)]


private theorem replay_budget {N X c : ℕ} {H : Finset ℕ}
    (hh : Anchored N H) (hc : c ∈ H)
    (hr : ∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p]) :
    load (H ∩ Icc 1 X) ≤ 2*(c:ℝ)+1 := by
  let V := H ∩ Ioc c X
  let F := fun a : ℕ => a-c
  have hsub : V.image F ⊆ friable (c+1) X := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hi⟩ := mem_inter.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    unfold F
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro p hp hd
    by_contra! h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
    have hm := (hr p hp (by omega) (by omega)).symm
    exact same_prime hp (hh.bound a ha).le (hh.bound c hc).le
      (((Nat.modEq_iff_dvd' hl.le).mpr hd).symm.trans hm) hm (hh.pair a ha c hc hl.ne')
  have hv : load V ≤ load (V.image F) := by
    have hi : Set.InjOn F ↑V := by
      intro a ha b hb he
      have := mem_Ioc.mp (mem_inter.mp ha).2
      have := mem_Ioc.mp (mem_inter.mp hb).2
      unfold F at he
      omega
    unfold load
    rw [sum_image hi]
    apply sum_le_sum
    intro a ha
    have := (mem_Ioc.mp (mem_inter.mp ha).2).1
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.sub_pos_of_lt this)
      (by exact_mod_cast Nat.sub_le a c)
  have hpre : load (Icc 1 c) ≤ (c:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ Icc 1 c, (1:ℝ) := by
        apply sum_le_sum
        intro a ha
        exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
          (by exact_mod_cast (mem_Icc.mp ha).1) |>.trans (by simp)
      _ = _ := by simp [Nat.card_Icc]
  have hs : H ∩ Icc 1 X ⊆ Icc 1 c ∪ V := by
    intro a ha
    obtain ⟨ha,hi⟩ := mem_inter.mp ha
    have := mem_Icc.mp hi
    rcases le_or_gt a c with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨this.1,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨ha,mem_Ioc.mpr ⟨h,this.2⟩⟩)
  have hut : load (V.image F) ≤ load (friable (c+1) X) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((load_union _ _).trans (by linarith [friable_bound X c]))

private theorem progression_load {x D : ℕ} (hx : x < D) (a M : ℕ) (ha : 1 ≤ a) :
    (M:ℝ) ≤ load ((Ico a (2^(4*D*M)*a)).image fun i => x+i*D) := by
  let I := Ico a (2^(4*D*M)*a)
  have hd : 0 < D := by omega
  have hi : Set.InjOn (fun i => x+i*D) ↑I :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have h : load I ≤ 2*(D:ℝ)*load (I.image fun i => x+i*D) := by
    unfold load
    rw [sum_image hi,mul_sum]
    apply sum_le_sum
    intro i hi
    have hp := ha.trans (mem_Ico.mp hi).1
    have hh := Nat.le_mul_of_pos_left D hp
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show x+i*D ≤ 2*D*i by rw [mul_assoc,mul_comm D i]; omega)
  have hh : ((4*D*M:ℕ):ℝ)/2 ≤ load I := harmonic_block _ _ ha
  push_cast at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*D)
  change _ ≤ _ * load (I.image fun i => x+i*D)
  linarith only [hh,h]


/-- The trace is taken against every earlier selected blocker. -/
def sharedTrace (N c X : ℕ) (H T : Finset ℕ) :=
  (Ioc c X).filter fun a => a ∈ misses N H ∧
    (∀ p : ℕ, p.Prime → p ≤ c → (p ∣ N-a ↔ p ∈ T)) ∧
    ∀ b ∈ H, serves N b a ↔ b < a ∧ (b = c ∨ ∃ p ∈ T, p ∣ N-b)

private theorem shared_trace_mem {N c X a : ℕ} {H T : Finset ℕ}
    (hh : Anchored N H) (hc : c ∈ H) (hx : X^4 < N)
    (hr : ∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p])
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p ≤ c)
    (ha : c < a) (hu : a ≤ X) (hb : serves N c a)
    (hm : ∀ p : ℕ, p.Prime → p ≤ c → (p ∣ N-a ↔ p ∈ T)) :
    a ∈ sharedTrace N c X H T := by
  have h4 := (Nat.pow_le_pow_left hu 4).trans_lt hx
  have han := (Nat.le_self_pow (by decide : 4 ≠ 0) a).trans_lt h4
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hu⟩,mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr han,h4⟩,fun h => hb.2 (hh.pair a h c hc ha.ne')⟩,hm,?_⟩
  intro b h
  constructor
  · rintro ⟨hl,hbad⟩
    obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    refine ⟨hl,?_⟩
    by_cases he : p ≤ c
    · exact .inr ⟨p,(hm p hp he).mp hd,hd'⟩
    have hdif := Nat.dvd_sub hd' hd
    rw [show N-b-(N-a) = a-b by omega] at hdif
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hdif
    left
    by_contra hn
    have hv := (Nat.modEq_iff_dvd' (hh.bound _ hc).le).mp (hr p hp (by omega) (by omega)).symm
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd',hv⟩ (hh.pair b h c hc hn)
  rintro ⟨hl,rfl|⟨p,hp,hd⟩⟩
  · exact hb
  obtain ⟨hp',hle⟩ := ht p hp
  exact ⟨hl,Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',(hm p hp' hle).mpr hp,hd⟩⟩

set_option maxHeartbeats 1200000 in
/-- Replay any anchored seed through a selected offset c. At one later
endpoint every small-prime trace carries the requested mass, with c
serving all of them. The selected bound holds only through X. -/
theorem shared_replay {n c : ℕ} {G : Finset ℕ} (hg : Anchored n G)
    (hc : c ∈ G) (M L : ℕ) :
    ∃ N X : ℕ, ∃ H : Finset ℕ, L < X ∧ X^4 < N ∧ Anchored N H ∧
      (∀ a ≤ c, a ∈ G ↔ a ∈ H) ∧
      (∀ p : ℕ, p.Prime → p ≤ c → N ≡ n [MOD p]) ∧
      (∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p]) ∧
      load (H ∩ Icc 1 X) ≤ 2*(c:ℝ)+1 ∧
      ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p ∧ p ≤ c) →
        (M:ℝ) ≤ load (sharedTrace N c X H T) := by
  obtain ⟨r,hr,hpr⟩ := Nat.exists_infinite_primes (c+1)
  let P := smallPrimes r
  let D := ∏ p ∈ P, p
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hd : 0 < D := by
    have h : (∏ _p ∈ P, (1:ℕ)) ≤ D := prod_le_prod fun p h => (hp p h).pos
    simp only [prod_const_one] at h
    exact h
  let B := 2^(4*D*M)*(r+1)
  let X := B*D + r + L + 1
  have hrx : r ≤ X := by unfold X; omega
  have hxx := Nat.le_self_pow (by decide : 4 ≠ 0) X
  obtain ⟨N,hN,_,hmod⟩ := largeCRT (X^4) (fun p => if p ≤ c then n else c)
  have hold : agrees c n N := by
    intro p hp he
    simpa [he] using hmod p hp (by omega)
  have hnew : ∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p] := by
    intro p hp he hu
    simpa [he.not_ge] using hmod p hp (by omega)
  let H := actual N (N-1)
  have hh : Anchored N H := anchored_of_scan (by omega) (actual N) rfl (fun t => by rw [actual])
  have he := replay_scan hg hh (hg.bound _ hc) (by omega) hold
  have hc' := (he c le_rfl).mp hc
  refine ⟨N,X,H,by unfold X; omega,hN,hh,he,hold,hnew,replay_budget hh hc' hnew,?_⟩
  intro T ht
  obtain ⟨x,hx,hres⟩ := primeCRT P hp (fun p => if p ≤ c then
    (if p ∈ T then N else N+1) else c)
  change x < D at hx
  refine (progression_load hx (r+1) M (by omega)).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  change i < B at hu
  have h1 := Nat.le_mul_of_pos_right i hd
  have h2 := Nat.mul_le_mul_right D (show i+1 ≤ B by omega)
  rw [add_mul,one_mul] at h2
  have hle : x+i*D ≤ X := by unfold X; omega
  have hcon : ∀ p : ℕ, p.Prime → p ≤ r → x+i*D ≡
      (if p ≤ c then (if p ∈ T then N else N+1) else c) [MOD p] := by
    intro p hp he
    have h : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    have heq : x+i*D ≡ x [MOD D] := Nat.add_mul_mod_self_right _ _ _
    exact (heq.of_dvd (dvd_prod_of_mem (fun q => q) h)).trans (hres p h)
  have hcmod : x+i*D ≡ c [MOD r] := by
    simpa [show ¬ r ≤ c by omega] using hcon r hpr le_rfl
  have hb : serves N c (x+i*D) := ⟨by omega,same_prime hpr (by omega) (by omega)
    (hcmod.trans (hnew r hpr hr hrx).symm) (hnew r hpr hr hrx).symm⟩
  apply shared_trace_mem hh hc' hN hnew ht (by omega) hle hb
  intro p hp' he'
  rw [← Nat.modEq_iff_dvd' (by omega : x+i*D ≤ N)]
  have h := hcon p hp' (by omega)
  rw [ite_eq_left he'] at h
  by_cases hh : p ∈ T
  · rw [ite_eq_left hh] at h
    exact iff_of_true h hh
  rw [ite_eq_right hh] at h
  exact iff_of_false (avoid_shift h hp'.not_dvd_one) hh


theorem trace_pattern {N c X s a : ℕ} {H T : Finset ℕ}
    (hh : Anchored N H) (hc : c ∈ H) (hs : 2^s ≤ c)
    (hr : ∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p])
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p ≤ c)
    (ha : a ∈ sharedTrace N c X H T) : a ∈ patternHits N s H T := by
  obtain ⟨hi,hm,hp,_⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  refine mem_filter.mpr ⟨hm,by omega,?_⟩
  intro p h
  rcases mem_union.mp h with h|h
  · obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp h
    obtain ⟨hb,hlb⟩ := mem_inter.mp hb
    have hlt := mem_range.mp hlb
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hb'
    by_cases he : p ≤ c
    · exact hp p hpr he
    refine iff_of_false ?_ (fun h => he (ht p h).2)
    intro h
    have hn := mem_range.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
    have hv := Nat.dvd_sub hd h
    rw [show N-b-(N-a) = a-b by omega] at hv
    have := Nat.le_of_dvd (by omega : 0 < a-b) hv
    have hd' := (Nat.modEq_iff_dvd' (hh.bound _ hc).le).mp (hr p hpr (by omega) (by omega)).symm
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hd,hd'⟩ (hh.pair b hb c hc (by omega))
  obtain ⟨hi,hpr⟩ := mem_filter.mp h
  exact hp p hpr ((mem_range.mp hi).le.trans hs)

/-- Every replayed trace has precisely the prescribed owners and c,
including when the blocker search runs all the way up to the hit. -/
theorem trace_full {N c X a : ℕ} {H T : Finset ℕ} {u : ℕ → ℕ}
    (hh : Anchored N H) (ho : ∀ p ∈ T, p.Prime ∧ u p ∈ H ∧ u p < c ∧ p ∣ N-u p)
    (ha : a ∈ sharedTrace N c X H T) (b : ℕ) (hb : b ∈ H) :
    serves N b a ↔ b = c ∨ b ∈ T.image u := by
  obtain ⟨hi,_,_,hs⟩ := mem_filter.mp ha
  have hl := (mem_Ioc.mp hi).1
  rw [hs b hb]
  constructor
  · rintro ⟨_,he|⟨p,hp,hd⟩⟩
    · exact .inl he
    obtain ⟨hpr,hu,_,hd'⟩ := ho p hp
    refine .inr (mem_image.mpr ⟨p,hp,?_⟩)
    by_contra h
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hd',hd⟩ (hh.pair _ hu _ hb h)
  rintro (rfl|he)
  · exact ⟨hl,.inl rfl⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨_,_,hu,hd⟩ := ho p hp
  exact ⟨hu.trans hl,.inr ⟨p,hp,hd⟩⟩

/-- A common additional blocker can pay arbitrarily much on every edge
of a finite owner graph. The bound on the replayed prefix depends on c,
but is independent of the requested mass and the number of edges. -/
theorem pair_replay {n c s : ℕ} {G W : Finset ℕ} {u : ℕ → ℕ}
    (hg : Anchored n G) (hc : c ∈ G) (hs : 2^s ≤ c)
    (ho : ∀ p ∈ W, p.Prime ∧ p < 2^s ∧ u p ∈ G ∧ u p < 2^s ∧ p ∣ n-u p)
    (M L : ℕ) :
    ∃ N X : ℕ, ∃ H : Finset ℕ, L < X ∧ X^4 < N ∧ Anchored N H ∧
      (∀ a ≤ c, a ∈ G ↔ a ∈ H) ∧ (∀ p : ℕ, p.Prime → p ≤ c → N ≡ n [MOD p]) ∧ c ∈ H ∧
      (∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p]) ∧
      load (H ∩ Icc 1 X) ≤ 2*(c:ℝ)+1 ∧
      ∃ F : ℕ × ℕ → Finset ℕ,
        (↑(crossPairs W u) : Set (ℕ × ℕ)).PairwiseDisjoint F ∧
        (∀ z ∈ crossPairs W u, (M:ℝ) ≤ load (F z) ∧
          ∀ a ∈ F z, c < a ∧ a ≤ X ∧ a ∈ patternHits N s H {z.1,z.2} ∧
            ∀ b ∈ H, serves N b a ↔ b = c ∨ b = u z.1 ∨ b = u z.2) ∧
        (M:ℝ)*(crossPairs W u).card ≤
          load ((pairHits N s H W u ∩ Ioc c X).filter (serves N c)) := by
  obtain ⟨N,X,H,hl,hx,hh,he,hold,hnew,hcost,hall⟩ := shared_replay hg hc M L
  let F := fun z : ℕ × ℕ => sharedTrace N c X H {z.1,z.2}
  have hc' := (he c le_rfl).mp hc
  have ht : ∀ z ∈ crossPairs W u, ({z.1,z.2} : Finset ℕ) ⊆ W := by
    intro z h
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp h).1
    exact insert_subset h1 (singleton_subset_iff.mpr h2)
  have hp : ∀ p ∈ W, Nat.Prime p ∧ p ≤ c :=
    fun p h => ⟨(ho p h).1,(ho p h).2.1.le.trans hs⟩
  have hd : (↑(crossPairs W u) : Set (ℕ × ℕ)).PairwiseDisjoint F := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro a ha hb
    have hiff : ∀ r ∈ W, r = x.1 ∨ r = x.2 ↔ r = y.1 ∨ r = y.2 := by
      intro r h
      obtain ⟨h1,h2⟩ := hp r h
      simpa only [mem_insert,mem_singleton] using
        ((mem_filter.mp ha).2.2.1 r h1 h2).symm.trans ((mem_filter.mp hb).2.2.1 r h1 h2)
    obtain ⟨hx,hx',_⟩ := mem_filter.mp hx
    obtain ⟨_,hy',_⟩ := mem_filter.mp hy
    have h1 := (hiff x.1 (mem_product.mp hx).1).mp (.inl rfl)
    have h2 := (hiff x.2 (mem_product.mp hx).2).mp (.inr rfl)
    exact hne (Prod.ext (by omega) (by omega))
  have hm : ∀ z ∈ crossPairs W u, (M:ℝ) ≤ load (F z) :=
    fun z hz => hall _ (fun p h => hp p (ht z hz h))
  have hpat : ∀ z ∈ crossPairs W u, ∀ a ∈ F z, a ∈ patternHits N s H {z.1,z.2} :=
    fun z hz _ ha => trace_pattern hh hc' hs hnew (fun p h => hp p (ht z hz h)) ha
  refine ⟨N,X,H,hl,hx,hh,he,hold,hc',hnew,hcost,F,hd,?_,?_⟩
  · intro z hz
    refine ⟨hm z hz,?_⟩
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    refine ⟨hl,hu,hpat z hz a ha,?_⟩
    have hv : ∀ p ∈ W, Nat.Prime p ∧ u p ∈ H ∧ u p < c ∧ p ∣ N-u p := by
      intro p h
      obtain ⟨hpr,hlt,hu,hub,hd⟩ := ho p h
      have hb := (he _ (hub.le.trans hs)).mp hu
      have hh' := (Nat.modEq_iff_dvd' (hg.bound _ hu).le).mpr hd
      exact ⟨hpr,hb,hub.trans_le hs,(Nat.modEq_iff_dvd' (hh.bound _ hb).le).mp
        (hh'.trans (hold p hpr (hlt.le.trans hs)).symm)⟩
    intro b hb
    simpa only [image_insert,image_singleton,mem_insert,mem_singleton] using
      trace_full (u := u) hh (fun p h => hv p (ht z hz h)) ha b hb
  have hsub : (crossPairs W u).biUnion F ⊆
      (pairHits N s H W u ∩ Ioc c X).filter (serves N c) := by
    intro a h
    obtain ⟨z,hz,ha⟩ := mem_biUnion.mp h
    obtain ⟨hi,_,_,hserv⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨z,hz,hpat z hz a ha⟩,hi⟩,
      (hserv c hc').mpr ⟨(mem_Ioc.mp hi).1,.inl rfl⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_biUnion hd,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hm


set_option maxHeartbeats 900000 in
private theorem prime_band (d : ℕ) :
    ∃ j ≥ d+4, ∃ W ⊆ band j, W.card = d ∧ ∀ q ∈ W, Nat.Prime q := by
  let t := d+64
  let N := 2^t
  let P := primesTo (N^2)
  let F := fun i => P ∩ band i
  have h : ∃ j ≥ t, d ≤ (F j).card := by
    by_contra! hn
    have hs : P ⊆ range (N+1) ∪ (Icc t (2*t)).biUnion F := by
      intro q hq
      by_cases he : q ≤ N
      · exact mem_union_left _ (mem_range.mpr (by omega))
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (lt_of_not_ge he : 2^t < q).le
      have hu := (mem_Icc.mp (mem_filter.mp hq).1).2
      have hb := Nat.pow_log_le_self 2 (mem_filter.mp hq).2.ne_zero
      have ht : Nat.log 2 q ≤ 2*t := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [mul_comm,pow_mul]
        exact hb.trans hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨hl,ht⟩,
        mem_inter.mpr ⟨hq,mem_Ico.mpr ⟨hb,Nat.lt_pow_succ_log_self (by decide) _⟩⟩⟩)
    have hf : ((Icc t (2*t)).biUnion F).card ≤ (t+1)*d := by
      refine card_biUnion_le.trans ?_
      have h := sum_le_sum (s := Icc t (2*t)) (fun i hi => (hn i (mem_Icc.mp hi).1).le)
      simpa only [sum_const,smul_eq_mul,Nat.card_Icc,show 2*t+1-t=t+1 by omega] using h
    have hh := (card_le_card hs).trans (card_union_le _ _)
    rw [card_range] at hh
    have ht : t*N < P.card := by
      simpa [N,P] using abundant (j := t) (r := 1) (by unfold t; omega) (by decide) (by decide)
    have hu : t < N := Nat.lt_two_pow_self
    have hd : d+64 = t := rfl
    nlinarith [Nat.mul_le_mul_right d hu, Nat.mul_le_mul_left N hd.le]
  obtain ⟨j,hj,hh⟩ := h
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq hh
  exact ⟨j,by unfold t at hj; omega,W,hw.trans inter_subset_right,he,
    fun _ h => (mem_filter.mp (mem_inter.mp (hw h)).1).2⟩

set_option maxHeartbeats 900000 in
private theorem seed_band {j : ℕ} {W : Finset ℕ} (hj : W.card+4 ≤ j)
    (hw : W ⊆ band j) (hp : ∀ q ∈ W, Nat.Prime q) :
    let c := 2^(j+1)+1
    ∃ n G, ∃ u : ℕ → ℕ, Anchored n G ∧ c ∈ G ∧ Set.InjOn u ↑W ∧
      ∀ p ∈ W, p.Prime ∧ p < 2^(j+1) ∧ u p ∈ G ∧ u p < 2^(j+1) ∧ p ∣ n-u p := by
  intro c
  let i := fun p => if h : p ∈ W then (W.equivFin ⟨p,h⟩).val + 1 else 1
  let u := fun p => 2^(i p)+1
  have hi : ∀ p ∈ W, 1 ≤ i p ∧ i p < j := by
    intro p h
    unfold i
    rw [dite_eq_left h]
    have := (W.equivFin ⟨p,h⟩).isLt
    omega
  have hu : ∀ p ∈ W, u p < 2^j := by
    intro p h
    have hv := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt (hi p h).2)
    rw [pow_succ] at hv
    have := Nat.le_self_pow (by have := (hi p h).1; omega : i p ≠ 0) 2
    unfold u
    omega
  have h2 : 2 < 2^j := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨n,hn,_,hr⟩ := largeCRT c (fun p => if p ∈ W then u p else if p=2 then 0 else 1)
  let G := actual n (n-1)
  have hg : Anchored n G := anchored_of_scan (by omega) (actual n) rfl (fun t => by rw [actual])
  have hmain : ∀ k : ℕ, 1 ≤ k → k < j ∨ k = j+1 → 2^k+1 ∈ G := by
    intro k hk hcase
    have hle : 2^k+1 ≤ c := Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (by omega)) _
    by_contra h
    obtain ⟨b,hb,hl,hbad⟩ := hg.reject _ (by omega) h
    obtain ⟨p,hpr,ha,hb'⟩ := conflict (by omega : 2^k+1 ≤ n) (by omega : b ≤ n) hbad
    have hd := (Nat.modEq_iff_dvd' hl.le).mp (hb'.trans ha.symm)
    have hpl := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
    have he := ha.trans (hr p hpr (by omega))
    by_cases hm : p ∈ W
    · rw [ite_eq_left hm] at he
      have hq := (mem_Ico.mp (hw hm)).1
      have hlt := hu p hm
      have heq := (he.symm : u p ≡ 2^k+1 [MOD p])
      have hlk : 2^k+1 ≤ 2^j := by
        rcases hcase with hv|hv
        · exact Nat.pow_lt_pow_right (by decide : 1 < 2) hv
        subst k
        have hi' := (hi p hm).1
        have hl' : u p ≤ 2^(j+1)+1 := by rw [pow_succ]; omega
        have hh := (Nat.modEq_iff_dvd' hl').mp heq
        unfold u at hh
        rw [Nat.add_sub_add_right,← Nat.pow_sub_mul_pow 2 (by have := (hi p hm).2; omega :
          i p ≤ j+1),← Nat.sub_one_mul] at hh
        have hnot : ¬ p ∣ 2^(i p) := fun h =>
          (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow h))
        have hd' := (hpr.dvd_mul.mp hh).resolve_right hnot
        have hv := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1-i p ≤ j)
        have hx := Nat.le_self_pow (by have := (hi p hm).2; omega : j+1-i p ≠ 0) 2
        have := Nat.le_of_dvd (by omega : 0 < 2^(j+1-i p)-1) hd'
        omega
      have hpos : 0 < u p := Nat.succ_pos _
      have htop : 2^k+1 = p := by omega
      have hd' := (Nat.modEq_iff_dvd' (by omega : u p ≤ 2^k+1)).mp heq
      have := Nat.le_of_dvd (by omega : 0 < 2^k+1-u p) hd'
      omega
    rw [ite_eq_right hm] at he
    by_cases he2 : p = 2
    · subst p
      rw [ite_eq_left rfl] at he
      have hh := Nat.modEq_zero_iff_dvd.mp he
      have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : k ≠ 0))).mp hh
      omega
    rw [ite_eq_right he2] at he
    have hh := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^k+1)).mp he.symm
    rw [Nat.add_sub_cancel] at hh
    exact he2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hh))
  refine ⟨n,G,u,hg,hmain _ (by omega) (.inr rfl),?_,?_⟩
  · intro p h q h' he
    change p ∈ W at h
    change q ∈ W at h'
    have hh := Nat.pow_right_injective (by decide : 1 < 2) (Nat.add_right_cancel he)
    unfold i at hh
    rw [dite_eq_left h,dite_eq_left h'] at hh
    exact congrArg Subtype.val (W.equivFin.injective (Fin.ext (Nat.add_right_cancel hh)))
  intro p h
  have hl := (mem_Ico.mp (hw h)).2
  have hg' := hmain _ (hi p h).1 (.inl (hi p h).2)
  have ht := hu p h
  refine ⟨hp p h,hl,hg',ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  apply (Nat.modEq_iff_dvd' (hg.bound _ hg').le).mp
  simpa [h] using (hr p (hp p h) (by unfold c at hn; omega)).symm


/-- For any finite population, fix the band and the common blocker first.
The mass on *each* distinct pair can then be made arbitrarily large while
the through-window selected mass stays bounded independently of M and L.
No control of the rest of the fourth-root window is asserted. -/
theorem simultaneous_reuse (d : ℕ) :
    ∃ j ≥ d+4, ∃ W ⊆ band j, ∃ u : ℕ → ℕ,
      W.card = d ∧ Set.InjOn u ↑W ∧
      let c := 2^(j+1)+1
      ∀ M L : ℕ, ∃ N X : ℕ, ∃ H : Finset ℕ,
        L < X ∧ X^4 < N ∧ Anchored N H ∧ c ∈ H ∧
        (∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p]) ∧
        load (H ∩ Icc 1 X) ≤ 2*(c:ℝ)+1 ∧
        (∀ p ∈ W, p.Prime ∧ u p ∈ H ∧ u p < 2^(j+1) ∧ p ∣ N-u p) ∧
        ∃ F : ℕ × ℕ → Finset ℕ,
          (↑(crossPairs W u) : Set (ℕ × ℕ)).PairwiseDisjoint F ∧
          ∀ p ∈ W, ∀ q ∈ W, p < q →
            (M:ℝ) ≤ load (F (p,q)) ∧ ∀ a ∈ F (p,q),
              c < a ∧ a ≤ X ∧ a ∈ patternHits N (j+1) H {p,q} ∧
              ∀ b ∈ H, serves N b a ↔ b = c ∨ b = u p ∨ b = u q := by
  obtain ⟨j,hj,W,hw,hcard,hp⟩ := prime_band d
  obtain ⟨n,G,u,hg,hc,hi,ho⟩ := seed_band (by omega) hw hp
  refine ⟨j,hj,W,hw,u,hcard,hi,?_⟩
  intro c M L
  obtain ⟨N,X,H,hl,hx,hh,he,hold,hc',hnew,hcost,F,hd,hf,_⟩ :=
    pair_replay hg hc (Nat.le_succ _) ho (M+1) L
  refine ⟨N,X,H,hl,hx,hh,hc',hnew,hcost,?_,F,hd,?_⟩
  · intro p h
    obtain ⟨hp,_,hu,hlt,hd⟩ := ho p h
    have hmem := (he _ (by omega : u p ≤ 2^(j+1)+1)).mp hu
    refine ⟨hp,hmem,hlt,?_⟩
    apply (Nat.modEq_iff_dvd' (hh.bound _ hmem).le).mp
    exact ((Nat.modEq_iff_dvd' (hg.bound _ hu).le).mpr hd).trans
      (hold p hp (Nat.le_succ_of_le (ho p h).2.1.le)).symm
  intro p hp q hq hlt
  have h := hf (p,q) (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hlt,
    fun he => hlt.ne (hi hp hq he)⟩)
  exact ⟨le_trans (by exact_mod_cast Nat.le_succ M) h.1,h.2⟩


/-- Cost of assigning all larger primes through X to one selected offset.
For fixed c the replay cannot fill a polynomial-sized window. -/
theorem replay_scale {N X c J K : ℕ} {H : Finset ℕ} (hh : Anchored N H)
    (hc : c ∈ H) (hn : N ≤ 2^K) (hj : 2 ≤ J) (hx : 2^J ≤ X)
    (hr : ∀ p : ℕ, p.Prime → c < p → p ≤ X → N ≡ c [MOD p]) :
    2^J ≤ 4*J*(1+c+K) := by
  let P := primesTo (2^J)
  have hs : freePrefix P (2^J) ⊆ {1} := by
    intro a ha
    obtain ⟨hi,hf⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [mem_singleton]
    by_contra he
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    exact hf q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,(Nat.le_of_dvd hl hd).trans hu⟩,hq⟩) hd
  have hsub : P ⊆ Icc 1 c ∪ blockerPrimes N {c} := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rcases le_or_gt p c with he|he
    · exact mem_union_left _ (mem_Icc.mpr ⟨hl,he⟩)
    have hd := (Nat.modEq_iff_dvd' (hh.bound c hc).le).mp (hr p hp he (hu.trans hx)).symm
    exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_singleton_self _,
      Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.sub_pos_of_lt (hh.bound c hc)).ne'⟩⟩)
  have ht := pool_bits (H := {c}) (L := 1) (m := K) hh (singleton_subset_iff.mpr hc) (by simpa)
  have h1 := card_le_card hs
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  simp only [card_singleton,Nat.card_Icc,Nat.add_sub_cancel,one_mul,mul_one] at h1 h2 ht
  exact (prime_supply (P := P) hj (fun _ h => (mem_filter.mp h).2)).trans
    (Nat.mul_le_mul_left _ (by omega))


#print axioms shared_replay
#print axioms trace_pattern
#print axioms trace_full
#print axioms pair_replay
#print axioms simultaneous_reuse
#print axioms replay_scale

end Erdos460.CoverBias
