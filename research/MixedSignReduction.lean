module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

open Finset

namespace Erdos460.MixedSign

/-!
# Erdős 460, mixed covariance `M_D` sign — REDUCTION, not a solution

**Status: REDUCTION / sign decomposition.** This file does NOT prove
Erdős 460, does NOT prove rough pointwise divergence `R(n) → ∞`, and does
NOT determine the sign of `M_D = Cov(P_D, C_D)` in the profinite model
(`research/MixedPrimeComposite.md`). It proves, with zero `sorry`:

1. `twinH_ge_half`: the twin-prime factor
   `H(t) = ∏_{2<q≤t} (1 - 1/(q-1)^2)` satisfies `H(t) ≥ 1/2` for all `t`
   (elementary telescoping over all integers, primes are a subset).
   Consequence used in the written note: for same-parity offsets the pair
   ratio `ρ = 2·H(min)·corr ≥ 1` whenever `corr ≥ 1`, so same-parity pair
   covariances are nonnegative; opposite-parity pairs have joint mean `0`,
   hence covariance exactly `-a_p·a_d ≤ 0`. The sign of `M_D` is therefore
   a genuine cancellation between an explicit positive block and an
   explicit negative block, not a termwise fact.
2. `pair_cov_nonneg_of_ratio_ge_one` / `pair_cov_eq_neg_of_joint_zero`:
   the two pair-sign facts in abstract form.
3. `mixed_neg_of_row_sign`: the exact reduction of `M_D < 0` to the
   **row-sign missing lemma**
   `∀ p, p.Prime → p ≠ 2 → p ≤ D → row p D ≤ 0`
   plus one finite quantitative bound. Here `row p D` is an abstract
   row-sum function; in the model
   `row p D = ∑_{d≤D, d composite} Cov(I_p, I_d)/d` and
   `M_D = ∑_{p≤D, p prime} row p D / p`.
   The row-sign lemma is stated as a named hypothesis, never as an
   axiom or sorry. Numerically (exact pair formula, `research/mixed-sign-search.c`,
   see `research/MixedSignRowSign.md`) every odd-prime row is `≤ 0`
   for all `p ≤ D ≤ 30000`, with `row_p(D)/a_p ≤ -1/12` for `D ≥ 4`;
   the `p = 2` row is the only positive row and is the adversary in
   the constraint loop. The written note reduces RS for `D ≥ p` to
   the core case `D ≤ p` by a block lemma; the core is open.
-/

/-- Twin-prime factor `H(t) = ∏_{2<q≤t} (1 - 1/(q-1)^2)`. -/
noncomputable def twinH (t : ℕ) : ℝ :=
  ∏ q ∈ (Finset.Icc 3 t).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1) ^ 2)

/-- Telescoping product over all integers: `∏_{k=3}^{t} (1 - 1/(k-1)^2)
= t / (2(t-1))` for `t ≥ 2`. -/
theorem prod_all_eq {t : ℕ} (ht : 2 ≤ t) :
    ∏ k ∈ Finset.Icc 3 t, (1 - 1 / ((k : ℝ) - 1) ^ 2)
      = (t : ℝ) / (2 * ((t : ℝ) - 1)) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ t + 1), ih]
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h1 : ((t : ℝ) - 1) ≠ 0 := by positivity
    have h2 : (t : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `H(t) ≥ 1/2` for every `t`: the prime product dominates the product
over all integers `k ≥ 3`, which telescopes to `t/(2(t-1)) > 1/2`. -/
theorem twinH_ge_half (t : ℕ) : 1 / 2 ≤ twinH t := by
  rcases le_or_lt t 2 with ht | ht
  · interval_cases t <;> simp [twinH] <;> norm_num
  · have hsub : (Finset.Icc 3 t).filter Nat.Prime ⊆ Finset.Icc 3 t :=
      Finset.filter_subset _ _
    have hle : ∏ k ∈ Finset.Icc 3 t, (1 - 1 / ((k : ℝ) - 1) ^ 2)
        ≤ twinH t := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk.1
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
        have hle1 : 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        linarith
      · intro k hk _
        rw [Finset.mem_Icc] at hk
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
        linarith
    rw [prod_all_eq (by omega : 2 ≤ t)] at hle
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have : (1 : ℝ) / 2 ≤ (t : ℝ) / (2 * ((t : ℝ) - 1)) := by
      rw [div_le_div_iff (by norm_num) (by linarith)]
      nlinarith
    linarith

/-- Same-parity pair sign, abstract form: if the joint mean dominates the
product of the means (in the model this is `ρ = 2·H(min)·corr ≥ 1`,
using `twinH_ge_half` and `corr ≥ 1`), the pair covariance is
nonnegative. -/
theorem pair_cov_nonneg_of_joint_ge {joint ap ad : ℝ}
    (h : ap * ad ≤ joint) : 0 ≤ joint - ap * ad := by linarith

/-- Opposite-parity pair sign, abstract form: joint mean `0` gives
covariance exactly `-ap·ad`, nonpositive when the means are nonnegative. -/
theorem pair_cov_eq_neg_of_joint_zero {ap ad : ℝ}
    (hap : 0 ≤ ap) (had : 0 ≤ ad) :
    (0 : ℝ) - ap * ad = -(ap * ad) ∧ (0 : ℝ) - ap * ad ≤ 0 := by
  constructor <;> nlinarith [mul_nonneg hap had]

/-- **The reduction.** Let `row p` be the prime-row sums and
`M = ∑_{p≤D, p prime} row p / p`. If every odd-prime row is
nonpositive (the row-sign missing lemma, exact quantifiers in the
hypothesis) and the finite part consisting of the `p = 2` row plus a
chosen finite set `S` of odd primes already beats zero, then `M < 0`.
The adversary is exactly the `p = 2` row: it is the only positive row
numerically, so any proof of `M_D < 0` must quantify how much of it the
small odd-prime rows repay. -/
theorem mixed_neg_of_row_sign {D : ℕ} {row : ℕ → ℝ} {S : Finset ℕ}
    (hS : S ⊆ (Finset.Icc 2 D).filter Nat.Prime)
    (h2S : 2 ∉ S)
    (hrow : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ D → row p ≤ 0)
    (hfin : row 2 / 2 + ∑ p ∈ S, row p / p < 0)
    (hD : 2 ≤ D) :
    ∑ p ∈ (Finset.Icc 2 D).filter Nat.Prime, row p / p < 0 := by
  classical
  set P := (Finset.Icc 2 D).filter Nat.Prime with hP
  have h2P : 2 ∈ P := by
    rw [hP]
    simp [Finset.mem_filter, Finset.mem_Icc, hD]
  have hsplit : ∑ p ∈ P, row p / p
      = row 2 / 2 + ∑ p ∈ P.erase 2, row p / p := by
    rw [← Finset.add_sum_erase P (fun p => row p / p) h2P]
    norm_num
  have hSsub : S ⊆ P.erase 2 := by
    intro p hp
    rw [Finset.mem_erase]
    exact ⟨fun h => h2S (h ▸ hp), hS hp⟩
  have htail : ∑ p ∈ P.erase 2, row p / p ≤ ∑ p ∈ S, row p / p := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hSsub
    intro p hp _
    rw [hP] at hp
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨hp2, ⟨-, hpD⟩, hpprime⟩ := hp
    exact div_nonpos_of_nonpos_of_nonneg
      (hrow p hpprime hp2 hpD) (by positivity)
  linarith

end Erdos460.MixedSign

#print axioms Erdos460.MixedSign.twinH_ge_half
#print axioms Erdos460.MixedSign.pair_cov_nonneg_of_joint_ge
#print axioms Erdos460.MixedSign.pair_cov_eq_neg_of_joint_zero
#print axioms Erdos460.MixedSign.mixed_neg_of_row_sign
