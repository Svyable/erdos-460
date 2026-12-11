module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

open Finset

namespace Erdos460.MixedSignCore

/-!
# Erdős 460, mixed covariance core — REDUCTION, not a solution

**Status: REDUCTION / quantitative core bound.** This file does NOT prove
Erdős 460, does NOT prove `R(n) → ∞`, does NOT determine the sign of
`M_D`, and does NOT by itself prove the row-sign conjecture RS or
`E_C ≤ 0` in Lean. It formalizes, with zero `sorry`, the elementary
lemmas and the exact quantitative assembly used in the written note
`research/MixedSignCoreBound.md`:

1. `pair_nonpos`: a parity pair `-w(2k) + w(2k+1)` (or `-w(2k)` when
   `2k+1` is prime, i.e. the odd term is absent) is nonpositive for
   antitone nonnegative `w`. This is why `parity_C(D) ≤ parity_C(99)`
   for `D ≥ 99` in the note.
2. `prime_drop_sum_le`: the telescoping prime-drop bound. If `a` is
   antitone and `a l / l ≤ a (l-1) - a l` at primes (in the model
   `a_d = ∏_{q≤d}(1-1/q)`, the drop at a prime `l` is `a_{l-1}/l`),
   then `∑_{prime l ∈ (N,M]} a l / l ≤ a N`. This makes the prime
   `u_l`-sums in the note converge elementarily, with no PNT input.
3. `block_nonpos`: a full block contribution
   `u T - (1/s) ∑_{d ∈ B} u d ≤ 0` when `|B| = s` and `u T ≤ u d`
   on the block (the class element is last in its block).
4. `bottom_le_bottom_of_le`: the bottom-block excess
   `u T - (1/s) ∑_{odd d ∈ [L,T]} u d` is maximized at the smallest
   admissible `T`, for antitone nonnegative `u`.
5. `corr_le_corr_max`: a subproduct of factors `≥ 1` is at most the
   full product (the `corr_d ≤ corr_max(d)` step for `D ≤ 100`).
6. `grouped_bottom_le`: the grouped-by-largest-prime-factor tail
   algebra `1/(2aH) · 3a/(2(L+2)(L-2)) ≤ 3/(2(L+2)(L-2))` for
   `a > 0`, `H ≥ 1/2`, `L > 2` (the `a_{L-1}` cancellation).
7. `core_le_of_parity_add_ec`: the quantitative assembly. The note
   computes `parity_C(D) ≤ -0.247` for `D > 100` (exact rational
   `parity_C(99) = -0.247903…` plus `pair_nonpos`) and
   `E_C(D) ≤ 0.148` for `D > 100` (expansion bound, computation in
   `research/mixed-sign-ec-bound.py`, value `0.147078…`); hence
   `core = parity_C + E_C ≤ -1/12`. The two numeric inputs are
   hypotheses here, not Lean-certified facts: the computation is
   floating-point with margin `0.017` against the `-1/12` threshold,
   dwarfing rounding error, but it is not a Lean proof.
8. `row_le_of_core`: assembly of the strong row bound from the core
   bound for `D < p` and the previously written reduction
   `row_p(D)/a_p ≤ core_p` for `D ≥ p` (hypothesis here).

`E_C ≤ 0` itself remains unproved (and is not needed: the parity
margin absorbs the proved bound `E_C ≤ 0.148`). RS and the sign of
`M_D` remain unproved in Lean; see the note for the exact residual.
-/

/-- Parity pair: `-w(2k)` plus at most `w(2k+1)` is nonpositive when
`w` is antitone and nonnegative. -/
theorem pair_nonpos {w : ℕ → ℝ} (hw : Antitone w)
    (hw0 : ∀ n, 0 ≤ w n) (k : ℕ) (c : ℝ)
    (hc : c = 0 ∨ c = w (2 * k + 1)) :
    -w (2 * k) + c ≤ 0 := by
  have hle : w (2 * k + 1) ≤ w (2 * k) := hw (by omega)
  rcases hc with rfl | rfl
  · have := hw0 (2 * k); linarith
  · linarith

/-- Telescoping prime-drop bound: for antitone `a`, the sum of the
drops `a (l-1) - a l` over primes `l ∈ (N, M]` is at most `a N`,
provided `a M ≥ 0`. In the model this bounds
`∑_{prime l > N} a_l / l ≤ a_N`. -/
theorem prime_drop_sum_le {a : ℕ → ℝ} (ha : Antitone a)
    {N M : ℕ} (hNM : N ≤ M) (haM : 0 ≤ a M) :
    ∑ l ∈ (Finset.Icc (N + 1) M).filter Nat.Prime, (a (l - 1) - a l)
      ≤ a N := by
  have hsub : (Finset.Icc (N + 1) M).filter Nat.Prime
      ⊆ Finset.Icc (N + 1) M := Finset.filter_subset _ _
  have hnonneg : ∀ l ∈ Finset.Icc (N + 1) M, 0 ≤ a (l - 1) - a l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have : a l ≤ a (l - 1) := ha (by omega)
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun l hl hl' => hnonneg l hl)
  have htel : ∀ M, N ≤ M →
      ∑ l ∈ Finset.Icc (N + 1) M, (a (l - 1) - a l) = a N - a M := by
    intro M hNM
    induction M, hNM using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    | succ M hNM ih =>
      rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ M + 1), ih]
      have : M + 1 - 1 = M := by omega
      rw [this]
      ring
  have htel := htel M hNM
  linarith

/-- Full block contribution is nonpositive: the class element `T`
has the smallest `u`-value in a block `B` of size `s`. -/
theorem block_nonpos {u : ℕ → ℝ} {B : Finset ℕ} {s T : ℕ}
    (hs : 0 < s) (hcard : B.card = s)
    (hmin : ∀ d ∈ B, u T ≤ u d) :
    u T - (1 / (s : ℝ)) * ∑ d ∈ B, u d ≤ 0 := by
  have hsum : (s : ℝ) * u T ≤ ∑ d ∈ B, u d := by
    rw [← hcard]
    have h := Finset.card_nsmul_le_sum B (fun d => u d) (u T) hmin
    simpa [nsmul_eq_mul] using h
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [sub_nonpos, div_mul_eq_mul_div, one_mul, le_div_iff₀ hs']
  linarith [hsum]

/-- Bottom-block excess is maximized at the smallest admissible
endpoint: for antitone nonnegative `u`, `Tmin ≤ T` implies the
excess at `T` is at most the excess at `Tmin`. -/
theorem bottom_le_bottom_of_le {u : ℕ → ℝ} (hu : Antitone u)
    (hu0 : ∀ n, 0 ≤ u n) {s L Tmin T : ℕ} (hs : 0 < s)
    (hT : Tmin ≤ T) :
    u T - (1 / (s : ℝ)) * ∑ d ∈ (Finset.Icc L T).filter Odd, u d
      ≤ u Tmin
        - (1 / (s : ℝ)) * ∑ d ∈ (Finset.Icc L Tmin).filter Odd, u d := by
  have hsub : (Finset.Icc L Tmin).filter Odd
      ⊆ (Finset.Icc L T).filter Odd := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨hd.1.1, le_trans hd.1.2 hT⟩, hd.2⟩
  have hsum : ∑ d ∈ (Finset.Icc L Tmin).filter Odd, u d
      ≤ ∑ d ∈ (Finset.Icc L T).filter Odd, u d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => hu0 d)
  have huT : u T ≤ u Tmin := hu hT
  have hs' : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsum hs'
  linarith

/-- Subproduct bound: `corr_d`, a product over a subset of the
admissible prime factors (each `≥ 1`), is at most `corr_max(d)`,
the product over all of them. -/
theorem corr_le_corr_max {ι : Type*} {S T : Finset ι} {f : ι → ℝ}
    (hST : S ⊆ T) (hf : ∀ i ∈ T, 1 ≤ f i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ T, f i :=
  Finset.prod_le_prod_of_subset_of_one_le₀ hST
    (fun i hi => zero_le_one.trans (hf i (hST hi)))
    (fun i hi _ => hf i hi)

/-- Grouped tail algebra: summing `c_s` over `s` with largest prime
factor `L` gives `1/(2aH)` with `a = a_{L-1}`, `H = H(L-1) ≥ 1/2`;
against the bottom bound `(3/2)a/(L+2)/(L-2)` the `a` cancels. -/
theorem grouped_bottom_le {a H L : ℝ} (ha : 0 < a)
    (hH : 1 / 2 ≤ H) (hL : 2 < L) :
    (1 / (2 * a * H)) * (3 * a / (2 * (L + 2) * (L - 2)))
      ≤ 3 / (2 * (L + 2) * (L - 2)) := by
  have hHpos : (0 : ℝ) < H := by linarith
  have hL2 : (0 : ℝ) < L - 2 := by linarith
  have hL2' : (0 : ℝ) < L + 2 := by linarith
  have heq : (1 / (2 * a * H)) * (3 * a / (2 * (L + 2) * (L - 2)))
      = (1 / H) * (3 / (4 * (L + 2) * (L - 2))) := by
    field_simp
    ring
  rw [heq]
  have h1 : 1 / H ≤ 2 := by
    rw [div_le_iff₀ hHpos]
    linarith
  have h2 : (0 : ℝ) ≤ 3 / (4 * (L + 2) * (L - 2)) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have heq2 : (2 : ℝ) * (3 / (4 * (L + 2) * (L - 2)))
      = 3 / (2 * (L + 2) * (L - 2)) := by
    field_simp
    ring
  linarith [h3]

/-- Quantitative assembly: parity margin `-0.247` absorbs the
expansion bound `E_C ≤ 0.148`, giving the strong core bound
`core ≤ -1/12`. Both numeric inputs are hypotheses (see header). -/
theorem core_le_of_parity_add_ec {parityC EC : ℝ}
    (hpar : parityC ≤ -247 / 1000) (hEC : EC ≤ 148 / 1000) :
    parityC + EC ≤ -1 / 12 := by
  norm_num at hpar hEC ⊢
  linarith

/-- Strong row assembly: core bound for `D < p` plus the written
reduction `row D ≤ core (p-1)` for `D ≥ p` gives `row D ≤ -1/12`
for every `D ≥ 4` (with `p ≥ 5`, so `p - 1 ≥ 4`). -/
theorem row_le_of_core {row core : ℕ → ℝ} {p : ℕ} (hp : 5 ≤ p)
    (hcore : ∀ D, 4 ≤ D → D < p → core D ≤ -1 / 12)
    (hred : ∀ D, p ≤ D → row D ≤ core (p - 1))
    (hrow : ∀ D, D < p → row D = core D)
    {D : ℕ} (hD : 4 ≤ D) :
    row D ≤ -1 / 12 := by
  by_cases h : D < p
  · rw [hrow D h]
    exact hcore D hD h
  · have hle := hred D (by omega)
    have hcore' := hcore (p - 1) (by omega) (by omega)
    linarith

end Erdos460.MixedSignCore

#print axioms Erdos460.MixedSignCore.pair_nonpos
#print axioms Erdos460.MixedSignCore.prime_drop_sum_le
#print axioms Erdos460.MixedSignCore.block_nonpos
#print axioms Erdos460.MixedSignCore.bottom_le_bottom_of_le
#print axioms Erdos460.MixedSignCore.corr_le_corr_max
#print axioms Erdos460.MixedSignCore.grouped_bottom_le
#print axioms Erdos460.MixedSignCore.core_le_of_parity_add_ec
#print axioms Erdos460.MixedSignCore.row_le_of_core
