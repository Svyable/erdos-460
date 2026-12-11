module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

open Finset

namespace Erdos460.MixedSignSmallP

/-!
# Erdős 460, mixed covariance `M_D` sign — REDUCTION, not a solution

**Status: REDUCTION / quantitative assembly.** This file does NOT prove
Erdős 460, does NOT prove `R(n) → ∞`, and does NOT by itself prove
`M_D < 0` in Lean. It formalizes, with zero `sorry`, the elementary
lemmas and the exact quantitative assembly used in the written note
`research/MixedSignSmallP.md`:

1. `prime_tail_sum_le`: the telescoping prime-tail bound
   `∑_{prime ℓ ∈ (D₀,D]} a ℓ / ℓ ≤ a D₀` (drops `a (ℓ-1) - a ℓ`
   dominate `a ℓ / ℓ`). This bounds the `p = 2` row tail.
2. `bracket_le_of_segments`: a bracket increment split into a first
   segment `≤ w₀`, full blocks `≤ 0`, and a final segment `≤ 0` is
   `≤ w₀` (the block argument of the note, assembly step).
3. `all_increment_le`: if the parity increment is `≤ 0` and every
   expansion bracket increment is `≤ w₀` with nonnegative coefficients
   `c s`, the all-`d` increment is `≤ (∑ c s) * w₀`.
4. `uniform_row_le`: dropping the nonnegative prime part, a row
   increment is at most the all-`d` increment, hence
   `r D ≤ r D₀ + C * w₀` — the uniform-in-`D` small-`p` row bound.
5. `cp_eq`: the coefficient identity
   `2H * (1 / (2aH) - 1) = 1 / a - 2H`, i.e.
   `C_p = 2H(p) * (∑_{s>1} c_s) = 1 / a_p - 2H(p)`.
6. `row2_le_of_parity_tail`: `row₂(D)/2 = -parity_C(D)/4` and
   `parity_C(D) ≥ parity_C(D₀) - a D₀ - 2w₀` give the uniform
   `p = 2` bound.
7. `tail_contrib_le`: rows with `r p ≤ -1/12` (the strong core bound
   of `MixedSignCoreBound.md`, written plus computation) contribute
   at most `-(1/12) * ∑ a p / p`.
8. `mixed_neg_of_small_p`: the quantitative assembly. The note computes
   (long double, `mixed-sign-smallp.c`, margin `2.5e-5` against the
   rounded threshold, dwarfing rounding error)
   `row₂(D)/2 ≤ 0.09219`, finite rows `p ≤ 43` contribute
   `≤ -0.08826`, and the tail `p > 43` contributes `≤ -0.00854`,
   for `D ≥ 2000001`; hence `M_D ≤ -0.0046 < 0` at the
   written-plus-computation level. The three numeric inputs are
   hypotheses here, not Lean-certified facts.

The headline uniform bounds are for `p ∈ {3,5,7,11,13}`; the same
method applied to the auxiliary primes `17 ≤ p ≤ 43` is what closes
the crude assembly (five primes alone give `+0.0101`, see the note's
adversarial ledger). `M_D < 0` is a statement about the profinite
model, not about Erdős 460 itself.
-/

/-- Telescoping prime-tail bound: if `a` is antitone, nonnegative at
`D`, and the drop at each prime dominates `a ℓ / ℓ` (in the model
`a (ℓ-1) - a ℓ = a (ℓ-1) / ℓ ≥ a ℓ / ℓ`), then
`∑_{prime ℓ ∈ (D₀,D]} a ℓ / ℓ ≤ a D₀`. -/
theorem prime_tail_sum_le {a : ℕ → ℝ} (ha : Antitone a)
    {D₀ D : ℕ} (hD : D₀ ≤ D) (haD : 0 ≤ a D)
    (hdrop : ∀ ℓ : ℕ, ℓ.Prime → D₀ < ℓ → ℓ ≤ D →
      a ℓ / ℓ ≤ a (ℓ - 1) - a ℓ) :
    ∑ ℓ ∈ (Finset.Icc (D₀ + 1) D).filter Nat.Prime, a ℓ / ℓ ≤ a D₀ := by
  have hsub : (Finset.Icc (D₀ + 1) D).filter Nat.Prime
      ⊆ Finset.Icc (D₀ + 1) D := Finset.filter_subset _ _
  have hnonneg : ∀ ℓ ∈ Finset.Icc (D₀ + 1) D, 0 ≤ a (ℓ - 1) - a ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have : a ℓ ≤ a (ℓ - 1) := ha (by omega)
    linarith
  have h1 : ∑ ℓ ∈ (Finset.Icc (D₀ + 1) D).filter Nat.Prime, a ℓ / ℓ
      ≤ ∑ ℓ ∈ (Finset.Icc (D₀ + 1) D).filter Nat.Prime,
          (a (ℓ - 1) - a ℓ) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
    exact hdrop ℓ hℓ.2 (by omega) hℓ.1.2
  have h2 : ∑ ℓ ∈ (Finset.Icc (D₀ + 1) D).filter Nat.Prime,
        (a (ℓ - 1) - a ℓ)
      ≤ ∑ ℓ ∈ Finset.Icc (D₀ + 1) D, (a (ℓ - 1) - a ℓ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ℓ hℓ _ => hnonneg ℓ hℓ)
  have htel : ∀ D, D₀ ≤ D →
      ∑ ℓ ∈ Finset.Icc (D₀ + 1) D, (a (ℓ - 1) - a ℓ) = a D₀ - a D := by
    intro D hD
    induction D, hD using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    | succ D hD ih =>
      rw [Finset.sum_Icc_succ_top (by omega : D₀ + 1 ≤ D + 1), ih]
      have : D + 1 - 1 = D := by omega
      rw [this]
      ring
  have htel := htel D hD
  linarith

/-- Bracket segment assembly: first segment `≤ w₀`, full blocks and
final segment `≤ 0`, hence the bracket increment is `≤ w₀`. -/
theorem bracket_le_of_segments {first blocks last w₀ : ℝ}
    (hfirst : first ≤ w₀) (hblocks : blocks ≤ 0) (hlast : last ≤ 0) :
    first + blocks + last ≤ w₀ := by linarith

/-- All-`d` increment bound: parity increment `≤ 0` (pairing
`(2k, 2k+1)` from an odd cutoff) plus expansion brackets each `≤ w₀`
with nonnegative coefficients gives the coefficient-sum bound. -/
theorem all_increment_le {ι : Type*} {S : Finset ι} {c B : ι → ℝ}
    {parity w₀ : ℝ} (hparity : parity ≤ 0)
    (hc : ∀ s ∈ S, 0 ≤ c s) (hB : ∀ s ∈ S, B s ≤ w₀) :
    parity + ∑ s ∈ S, c s * B s ≤ (∑ s ∈ S, c s) * w₀ := by
  have hsum : ∑ s ∈ S, c s * B s ≤ ∑ s ∈ S, c s * w₀ :=
    Finset.sum_le_sum (fun s hs =>
      mul_le_mul_of_nonneg_left (hB s hs) (hc s hs))
  rw [Finset.sum_mul] at *
  linarith

/-- Uniform row bound: the composite increment is the all-`d`
increment minus the nonnegative prime part, so
`r D ≤ r D₀ + C * w₀` whenever the all-`d` increment is `≤ C * w₀`. -/
theorem uniform_row_le {rD rD₀ allInc primeInc C w₀ : ℝ}
    (hdecomp : rD - rD₀ = allInc - primeInc)
    (hprime : 0 ≤ primeInc) (hall : allInc ≤ C * w₀) :
    rD ≤ rD₀ + C * w₀ := by linarith

/-- Coefficient identity: with `∑_s c_s = 1 / (2 a H)`,
`C = 2H * (∑_{s>1} c_s) = 1 / a - 2H`. -/
theorem cp_eq {a H : ℝ} (ha : a ≠ 0) (hH : H ≠ 0) :
    2 * H * (1 / (2 * a * H) - 1) = 1 / a - 2 * H := by
  field_simp
  ring

/-- Uniform `p = 2` bound from the parity tail bound. -/
theorem row2_le_of_parity_tail {parityD parityD₀ aD₀ w₀ : ℝ}
    (htail : parityD₀ - aD₀ - 2 * w₀ ≤ parityD) :
    -parityD / 4 ≤ -parityD₀ / 4 + aD₀ / 4 + w₀ / 2 := by linarith

/-- Tail contribution: rows satisfying the strong bound
`r p ≤ -1/12` contribute at most `-(1/12) * ∑ a p / p`. -/
theorem tail_contrib_le {S : Finset ℕ} {a r : ℕ → ℝ}
    (ha : ∀ p ∈ S, 0 ≤ a p / p)
    (hr : ∀ p ∈ S, r p ≤ -1 / 12) :
    ∑ p ∈ S, (a p / p) * r p ≤ -(1 / 12) * ∑ p ∈ S, a p / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have := mul_le_mul_of_nonneg_left (hr p hp) (ha p hp)
  linarith [this]

/-- Quantitative assembly: the three numeric inputs computed in the
note (hypotheses here) give `M_D ≤ -0.0046 < 0` for large `D`, at the
written-plus-computation level. -/
theorem mixed_neg_of_small_p {row2 finite tail : ℝ}
    (hrow2 : row2 ≤ 9219 / 100000)
    (hfinite : finite ≤ -8826 / 100000)
    (htail : tail ≤ -854 / 100000) :
    row2 + finite + tail ≤ -46 / 10000 ∧ row2 + finite + tail < 0 := by
  constructor <;> norm_num at hrow2 hfinite htail ⊢ <;> linarith

end Erdos460.MixedSignSmallP

#print axioms Erdos460.MixedSignSmallP.prime_tail_sum_le
#print axioms Erdos460.MixedSignSmallP.bracket_le_of_segments
#print axioms Erdos460.MixedSignSmallP.all_increment_le
#print axioms Erdos460.MixedSignSmallP.uniform_row_le
#print axioms Erdos460.MixedSignSmallP.cp_eq
#print axioms Erdos460.MixedSignSmallP.row2_le_of_parity_tail
#print axioms Erdos460.MixedSignSmallP.tail_contrib_le
#print axioms Erdos460.MixedSignSmallP.mixed_neg_of_small_p
