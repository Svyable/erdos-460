/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Actual Cesàro mean of the literal FC proper-only greedy reciprocal sum.
-/
module
public import PrefixMask
open Filter FCReference.Erdos460
open scoped Topology BigOperators
@[expose] public noncomputable section
namespace FCProperMeanWheel10Certificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

/-- Existence of the actual mean, with a strictly improved bound in both conventions. -/
theorem actual_average_wheel10_strict (b : Bool) :
    (∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧ μ < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000)) ∧
    ∀ᶠ N in atTop, average b N < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) :=
  by
    have hS : wheel10Primes ⊆ (Finset.range (_root_.Erdos460.ElementaryDyadic.bandBase (1+1))).filter Nat.Prime := by decide
    obtain ⟨μ,hμ,hbound⟩ := actualProperMean_limit_le_of_owner_tariff b wheel10Primes 1
      (by decide) hS (wheel10Majorant b) (wheel10AverageRat b:ℝ)
      (wheel10Majorant_ge b) (wheel10Majorant_tendsto b)
    rw [wheel10_removed_limit] at hbound
    have hlt : μ < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) := by
      cases b <;> rw [wheel10AverageRat_eval] at hbound <;> norm_num at hbound ⊢ <;> linarith
    exact ⟨⟨μ,hμ,hlt⟩,hμ.eventually_lt_const hlt⟩

end FCProperMeanWheel10Certificate
#print axioms FCProperMeanWheel10Certificate.actual_average_wheel10_strict

open Finset Filter
open scoped Topology
noncomputable section
namespace AverageTransfers

/-- Absorb all finitely many small arguments in an additive constant. -/
lemma intercept {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, f n ≤ g n + D := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  let D := ∑ i ∈ range K, |f i-g i|
  have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨D,hd,fun n => ?_⟩
  rcases le_or_gt K n with hl|hs
  · exact (hK n hl).trans (le_add_of_nonneg_right hd)
  have hu : |f n - g n| ≤ D :=
    single_le_sum (f := fun i => |f i-g i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs)
  linarith [le_abs_self (f n - g n)]

def mean (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Icc 1 n, f i) / (n:ℝ)
def window (f : ℕ → ℝ) (m k : ℕ) := (∑ i ∈ Icc (m+1) (m+k), f i)/(k:ℝ)

lemma prefix_sum (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Icc 1 n, f i) = n * mean f n := by
  cases n with
  | zero => simp
  | succ n => unfold mean; rw [mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]

lemma error_id (f : ℕ → ℝ) (μ : ℝ) (m k : ℕ) (hk : 0 < k) :
    window f m k - μ =
      (((m+k:ℕ):ℝ) * (mean f (m+k)-μ) - (m:ℝ)*(mean f m-μ)) / k := by
  have he : (∑ i ∈ Icc (m+1) (m+k),f i) =
      (∑ i ∈ Icc 1 (m+k),f i) - (∑ i ∈ Icc 1 m,f i) := by
    simp only [show ∀ a b : ℕ, Icc a b = Ico a (b+1) from
      fun a b => by ext; simp]
    rw [sum_Ico_eq_sub _ (by omega : m+1 ≤ m+k+1),sum_Ico_eq_sub _ (by omega : 1 ≤ m+k+1),
      sum_Ico_eq_sub _ (by omega : 1 ≤ m+1)]
    ring
  unfold window
  rw [he,prefix_sum,prefix_sum]
  field_simp
  push_cast
  ring

/-- Uniform Cesàro convergence over every window of width k whose starting
offset is at most Ck. Early offsets are included. -/
theorem uniform_windows {f : ℕ → ℝ} {μ : ℝ} (h : Tendsto (mean f) atTop (𝓝 μ))
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → |window f m k - μ| < ε := by
  let η := ε/(2*(2*C+1))
  have hp : 0 < η := by unfold η; positivity
  have heq : η*(2*C+1) = ε/2 := by unfold η; field_simp
  have hh : ∀ᶠ n : ℕ in atTop, |(n:ℝ)*(mean f n-μ)| ≤ n*η := by
    filter_upwards [(Metric.tendsto_nhds.mp h) η hp] with n hn
    rw [Real.dist_eq] at hn
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg _)
  obtain ⟨D,_,hD⟩ := intercept hh
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (4*D/ε))]
    with k hk hK m hm
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  rw [error_id f μ m k hk,abs_div,abs_of_pos hkp,div_lt_iff₀ hkp]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  have hu := hD (m+k)
  push_cast at hu ⊢
  linarith only [hu,hD m,mul_le_mul_of_nonneg_right hm hp.le,
    (div_lt_iff₀ he).mp hK,congrArg (fun x : ℝ => x*k) heq]

theorem cap_windows {f : ℕ → ℝ} {L : ℝ}
    (h : ∃ μ, Tendsto (mean f) atTop (𝓝 μ) ∧ μ < L)
    {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → window f m k < L := by
  obtain ⟨μ,hm,hl⟩ := h
  filter_upwards [uniform_windows hm hc (sub_pos.mpr hl)] with k hk m hmk
  linarith [(abs_lt.mp (hk m hmk)).2]

/-- A large weighted mean block length suffices. There is no lower bound
on individual lengths and the weights need not be normalized. -/
theorem weighted_blocks {F : ℕ → ℕ}
    (h : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, (F n:ℝ)^3 ≤ (7/2+δ)*n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, m i ≤ F (n i)) →
      L * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*n i →
      ∑ i ∈ s, w i*(m i:ℝ)^3 ≤ (7/2+ε)*∑ i ∈ s, w i*n i := by
  obtain ⟨D,hd,hD⟩ := intercept (h (show 0 < ε/2 by linarith))
  refine ⟨D/(ε/2),by positivity,?_⟩
  intro ι s n m w hw hm hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < ε/2)] at hl
  calc
    _ ≤ ∑ i ∈ s, ((7/2+ε/2)*(w i*n i) + D*w i) := by
      apply sum_le_sum
      intro i hi
      have hu := (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le (α:=ℝ) |>.mpr (hm i hi)) 3).trans (hD (n i))
      exact (mul_le_mul_of_nonneg_left hu (hw i hi)).trans (le_of_eq (by ring))
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith

#print axioms uniform_windows
#print axioms cap_windows
#print axioms weighted_blocks
end AverageTransfers

end
namespace FCReference.Erdos460
open Finset
def small (n a : ℕ) : Prop :=
  (2 ≤ a ∧ 2 ∣ n-a) ∨ (3 ≤ a ∧ 3 ∣ n-a) ∨ (5 ≤ a ∧ 5 ∣ n-a)
instance (n a : ℕ) : Decidable (small n a) := by unfold small; infer_instance
def marks (b : Bool) (n : ℕ) := (greedyPrefix b n 6).filter (fun a => 0 < a ∧ small n a)
def ticket (b : Bool) (n : ℕ) := ∑ a ∈ marks b n, 60 / a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wheel (b : Bool) : ∑ i ∈ range 60, ticket b (7+i) = if b then 96 else 1228 := by
  cases b <;> decide +kernel

lemma bounded {b : Bool} {n a t : ℕ} (h : a ∈ greedyPrefix b n t) : a ≤ t := by
  induction t with
  | zero => cases b <;> simp_all [greedyPrefix]
  | succ t ih =>
    rw [greedyPrefix] at h
    split at h
    · rcases mem_insert.mp h with rfl|ha
      · exact le_rfl
      · exact Nat.le.step (ih ha)
    · exact Nat.le.step (ih h)

lemma cp {n a j : ℕ} (hn : 7 ≤ n) (ha : a ≤ 6) (hj : j < a) :
    Nat.Coprime (n-a) (n-j) ↔ Nat.Coprime (a-j) (n-a) := by
  rw [← Nat.coprime_sub_self_right (show n-a ≤ n-j by omega),
      show n-j-(n-a) = a-j by omega, Nat.coprime_comm]

lemma periodic (b : Bool) {n : ℕ} (hn : 7 ≤ n) (t : ℕ) (ht : t ≤ 6) :
    greedyPrefix b (n+60) t = greedyPrefix b n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : (∀ j ∈ greedyPrefix b n t, Nat.Coprime (n+60-(t+1)) (n+60-j)) ↔
        (∀ j ∈ greedyPrefix b n t, Nat.Coprime (n-(t+1)) (n-j)) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      have hj' := Nat.lt_succ_of_le (bounded hj)
      rw [cp (by omega) ht hj', cp hn ht hj', show n+60-(t+1) = n-(t+1)+60 by omega]
      have hd : t+1-j ∣ 60 := by
        have e : t+1-j = 1 ∨ t+1-j = 2 ∨ t+1-j = 3 ∨ t+1-j = 4 ∨ t+1-j = 5 ∨ t+1-j = 6 := by omega
        rcases e with e|e|e|e|e|e <;> rw [e] <;> decide
      obtain ⟨k,hk⟩ := hd
      rw [hk, Nat.mul_comm _ k, Nat.coprime_add_mul_right_right]
    simp only [greedyPrefix, ih (by omega), he]

attribute [local irreducible] greedyPrefix
lemma ticket_period (b : Bool) {n : ℕ} (hn : 7 ≤ n) : ticket b (n+60) = ticket b n := by
  have hm : marks b (n+60) = marks b n := by
    unfold marks
    rw [periodic b hn 6 le_rfl]
    ext a
    simp only [mem_filter]
    apply and_congr_right
    intro h
    have := @bounded b n a 6 h
    unfold small
    omega
  simp only [ticket, hm]

lemma paid (b : Bool) {n : ℕ} (hn : 7 ≤ n) : (ticket b n : ℝ) ≤ 60 * properSum b n := by
  classical
  have sub : marks b n ⊆ (selected b n).filter (Proper n) := by
    intro a ha
    obtain ⟨h,ha,hs⟩ := (show a ∈ greedyPrefix b n 6 ∧ 0 < a ∧ small n a from mem_filter.mp ha)
    have := @bounded b n a 6 h
    have hm : ∀ t, 6 ≤ t → a ∈ greedyPrefix b n t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact h
      | succ t ht ih =>
        rw [greedyPrefix]
        split
        · exact mem_insert_of_mem ih
        · exact ih
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm (n-1) (by omega),ha,by omega⟩,?_⟩
    rcases hs with h2|h3|h5
    · exact ⟨2,by decide,h2⟩
    · exact ⟨3,by decide,h3⟩
    · exact ⟨5,by decide,h5⟩
  unfold ticket properSum
  rw [Nat.cast_sum, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro a ha
  have hp : 0 < a := (show a ∈ greedyPrefix b n 6 ∧ 0 < a ∧ small n a from mem_filter.mp ha).2.1
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < (a:ℝ))]
  exact_mod_cast Nat.div_mul_le_self 60 a

lemma sliding (b : Bool) {n : ℕ} (hn : 7 ≤ n) :
    ∑ i ∈ range 60, ticket b (n+i) = if b then 96 else 1228 := by
  induction n, hn using Nat.le_induction with
  | base => exact wheel b
  | succ n hn ih =>
    have h := sum_range_succ' (fun i => ticket b (n+i)) 60
    rw [sum_range_succ, ticket_period b hn, Nat.add_zero, ih] at h
    simpa only [Nat.add_assoc, Nat.add_comm 1] using (Nat.add_right_cancel h).symm

theorem proper_floor (b : Bool) {n : ℕ} (hn : 7 ≤ n) (q : ℕ) :
    (q : ℝ) * (if b then 96 else 1228) ≤
      60 * ∑ i ∈ range (60*q), properSum b (n+i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, mul_add, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add ih ?_
    have h := congrArg (fun x : ℕ => (x:ℝ)) (sliding b (n := n+60*q) (by omega))
    simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_ofNat] at h
    rw [← h, mul_sum]
    apply sum_le_sum
    intro i _
    rw [Nat.add_assoc]
    exact paid b (by omega)
#print axioms proper_floor
end FCReference.Erdos460

open Filter AverageTransfers FCReference.Erdos460 FCProperMeanWheel10Certificate
theorem proper_window_cap (b : Bool) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → window (properSum b) m k <
      (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) :=
  cap_windows (f := properSum b) (actual_average_wheel10_strict b).1 hc
#print axioms proper_window_cap

