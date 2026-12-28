import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős 460, Lemma L: single-rail accumulation

Sven's height-filtered causal incidence complex (#335) prices a rung by
capacity and separation. This file pins and tests the next proposed
charging step, **Lemma L**, in the form in which it was posed:

> For rungs `R` on a single rail inside one dyadic shell, is the
> accumulation `M(R)` bounded by `C * (1 + W(R))` for a universal `C`,
> where `W(R) = ∑ a ∈ R, 1 / a` is the Erdős 460 reciprocal weight?

The answer depends on what `M` is, and the single-rail arithmetic
progression decides both readings:

* **FALSIFIER (raw count).** With `M(R) = R.card` there is no universal
  `C`, even inside one dyadic shell and on the single prime rail `2`:
  the progression `K^2, K^2 + 2, …, K^2 + 2(K-1)` has `K` rungs and
  weight at most `1` (`not_exists_count_bound`). Count cannot be
  charged to reciprocal weight; shell height must enter.
* **THEOREM (repaired, weighted).** With `M(R) = W(R)` the accumulation
  is priced by the rail label itself: separation forces
  `R.card ≤ X / p + 1` in the shell `[X, 2X)`
  (`card_le_of_single_rail`), hence
  `W(R) ≤ 1 / p + 1 / X` (`weight_le_of_single_rail`), in particular
  `W(R) ≤ 1 + 1 / p` (`weight_le_one_add_label`), the `C = 1` form of
  Lemma L with `W` read as the label weight `1 / p`.
* **WALL (owner price).** The label price `1 / p` is not an owner
  price: an owner at offset `b` on rail `2` can have `1 / b` smaller
  than `1 / 2` by an arbitrarily large factor
  (`owner_price_ratio_unbounded`). Charging shell mass to actual owner
  weights across shells — the cross-shell step for Erdős 460 (i), and
  all of (iii) — remains open. Nothing here closes (i) or (iii), and
  no novelty or priority claim is made: separation spacing is
  elementary and already used in `research/BlockerCapacity.lean` for
  prime offsets; the new content is the pinned Lemma L, its AP
  falsifier, and the exact label/owner price separation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.SingleRail

/-- Rungs `R` on the single rail `p` at endpoint `n`, inside the dyadic
shell `[X, 2X)`: every offset lies in the shell, below the endpoint,
and on the rail (`p ∣ n - a`, as in `CausalIncidenceComplex.Rung`). -/
def RailSet (n p X : ℕ) (R : Finset ℕ) : Prop :=
  ∀ a ∈ R, X ≤ a ∧ a < 2 * X ∧ a < n ∧ p ∣ n - a

/-- The Erdős 460 reciprocal weight of a set of offsets. -/
noncomputable def weight (R : Finset ℕ) : ℝ :=
  ∑ a ∈ R, 1 / (a : ℝ)

/-- Separation on one rail: two rungs on rail `p` differ by a multiple
of `p` (the singleton case of `CausalIncidenceComplex.separation`). -/
theorem dvd_sub_of_rail {n p a b : ℕ} (_ha : a ≤ n) (hb : b ≤ n)
    (hpa : p ∣ n - a) (hpb : p ∣ n - b) (hab : a ≤ b) : p ∣ b - a := by
  have h := Nat.dvd_sub hpa hpb
  rwa [show (n - a) - (n - b) = b - a by omega] at h

/-- **Separation capacity.** Distinct rungs on one rail inside one
dyadic shell are `p`-separated, so there are at most `X / p + 1` of
them. This is the counting form of the repaired Lemma L: accumulation
is priced by shell height over rail height, not by reciprocal weight. -/
theorem card_le_of_single_rail {n p X : ℕ} {R : Finset ℕ}
    (_hp : 0 < p) (hR : RailSet n p X R) : R.card ≤ X / p + 1 := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp
  · classical
    set r0 := R.min' hne with hr0def
    have hr0R : r0 ∈ R := R.min'_mem hne
    obtain ⟨hr0X, _hr02X, hr0n, hr0p⟩ := hR r0 hr0R
    -- Inject `R` into `range ((X - 1) / p + 1)` by `a ↦ (a - r0) / p`.
    have hinj : Set.InjOn (fun a => (a - r0) / p) R := by
      intro a ha b hb hab
      obtain ⟨_haX, -, han, hap⟩ := hR a ha
      obtain ⟨_hbX, -, hbn, hbp⟩ := hR b hb
      have ha0 : r0 ≤ a := R.min'_le a ha
      have hb0 : r0 ≤ b := R.min'_le b hb
      have hda : p ∣ a - r0 :=
        dvd_sub_of_rail hr0n.le han.le hr0p hap ha0
      have hdb : p ∣ b - r0 :=
        dvd_sub_of_rail hr0n.le hbn.le hr0p hbp hb0
      have hmul := congrArg (fun t => t * p) hab
      simp only [Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] at hmul
      omega
    have hrange : ∀ a ∈ R, (a - r0) / p < (X - 1) / p + 1 := by
      intro a ha
      obtain ⟨_haX, ha2X, -, -⟩ := hR a ha
      have hspan : a - r0 ≤ X - 1 := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hspan)
    have hcard : R.card ≤ (X - 1) / p + 1 := by
      have himg : R.image (fun a => (a - r0) / p)
          ⊆ Finset.range ((X - 1) / p + 1) := by
        intro k hk
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (hrange a ha)
      have h := Finset.card_le_card himg
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h
    exact hcard.trans (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.sub_le X 1)) 1)

/-- Weight is at most cardinality over shell height: every rung in the
shell contributes at most `1 / X`. -/
theorem weight_le_card_div {X : ℕ} {R : Finset ℕ} (hX : 0 < X)
    (hR : ∀ a ∈ R, X ≤ a) : weight R ≤ R.card / (X : ℝ) := by
  unfold weight
  calc ∑ a ∈ R, 1 / (a : ℝ)
      ≤ ∑ _a ∈ R, 1 / (X : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        have haX : (X : ℝ) ≤ a := by exact_mod_cast hR a ha
        have hX' : (0 : ℝ) < X := by exact_mod_cast hX
        exact one_div_le_one_div_of_le hX' haX
    _ = R.card / (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- **THEOREM (repaired Lemma L, weighted).** The reciprocal weight of
single-rail rungs in one dyadic shell is priced by the rail label:
`W(R) ≤ 1 / p + 1 / X`. The `1 / X` term is the boundary rung; the
`1 / p` term is separation capacity. -/
theorem weight_le_of_single_rail {n p X : ℕ} {R : Finset ℕ}
    (hp : 0 < p) (hX : 0 < X) (hR : RailSet n p X R) :
    weight R ≤ 1 / (p : ℝ) + 1 / (X : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hcard : (R.card : ℝ) ≤ X / p + 1 := by
    have h1 : R.card ≤ X / p + 1 := card_le_of_single_rail hp hR
    have h2 : ((X / p : ℕ) : ℝ) ≤ X / p := Nat.cast_div_le
    have h3 : (R.card : ℝ) ≤ ((X / p + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [Nat.cast_add, Nat.cast_one] at h3
    linarith
  calc weight R ≤ R.card / (X : ℝ) :=
        weight_le_card_div hX (fun a ha => (hR a ha).1)
    _ ≤ (X / p + 1) / X := by
        exact div_le_div_of_nonneg_right hcard hX'.le
    _ = 1 / (p : ℝ) + 1 / (X : ℝ) := by
        field_simp

/-- The `C = 1` form of Lemma L for weighted accumulation, with `W`
read as the label weight `1 / p`: `M(R) ≤ 1 + W(label)`. -/
theorem weight_le_one_add_label {n p X : ℕ} {R : Finset ℕ}
    (hp : 0 < p) (hX : 0 < X) (hR : RailSet n p X R) :
    weight R ≤ 1 + 1 / (p : ℝ) := by
  have h := weight_le_of_single_rail hp hX hR
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hle : 1 / (X : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hX : (0 : ℝ) < X)]
    exact hX1
  linarith

/-- Weight of a set of positive offsets is nonnegative. -/
theorem weight_nonneg {R : Finset ℕ} : 0 ≤ weight R := by
  unfold weight
  apply Finset.sum_nonneg
  intro a _
  positivity

/-- **FALSIFIER (raw Lemma L).** No universal constant prices the raw
count of single-rail rungs in a dyadic shell by reciprocal weight:
`M(R) = R.card ≤ C * (1 + W(R))` is false for every real `C`, already
on the prime rail `2`. The falsifying family is the arithmetic
progression `K^2 + 2j` (`j < K`) in the shell `[K^2, 2K^2)`: `K`
rungs, weight at most `1`, `K` arbitrary. Shell height is load-bearing;
count accumulation cannot be charged to `W(R)` alone. -/
theorem not_exists_count_bound :
    ¬ ∃ C : ℝ, ∀ n p X : ℕ, ∀ R : Finset ℕ,
      p.Prime → 0 < X → RailSet n p X R →
      (R.card : ℝ) ≤ C * (1 + weight R) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * C) 2)
  have hK2 : 2 < K := by
    have : (2 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
    exact_mod_cast this
  have hKC : 2 * C < K :=
    lt_of_le_of_lt (le_max_left _ _) hK
  -- The falsifying progression on rail `2`, shell `[K^2, 2K^2)`.
  set R : Finset ℕ := (Finset.range K).image (fun j => K * K + 2 * j) with hRdef
  have hinj : Set.InjOn (fun j => K * K + 2 * j) (Finset.range K) := by
    intro i _ j _ hij
    simp only at hij
    omega
  have hcard : R.card = K := by
    rw [hRdef, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hrail : RailSet (K * K + 2 * K) 2 (K * K) R := by
    intro a ha
    rw [hRdef] at ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hjK : j < K := Finset.mem_range.mp hj
    have hKK : 2 * K ≤ K * K := by
      have h := Nat.mul_le_mul_left K (show 2 ≤ K by omega)
      rwa [mul_comm K 2] at h
    refine ⟨by omega, by omega, by omega, ?_⟩
    use K - j
    omega
  have hweight : weight R ≤ 1 := by
    have hX : 0 < K * K := Nat.mul_pos (by omega) (by omega)
    have h1 : weight R ≤ R.card / ((K * K : ℕ) : ℝ) :=
      weight_le_card_div hX (fun a ha => (hrail a ha).1)
    rw [hcard] at h1
    have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h2 : (K : ℝ) / ((K * K : ℕ) : ℝ) ≤ 1 := by
      simp only [Nat.cast_mul]
      rw [div_le_one (by positivity : (0:ℝ) < K * K)]
      exact le_mul_of_one_le_right hK'.le (by exact_mod_cast (by omega : 1 ≤ K))
    exact h1.trans h2
  have hbound := hC (K * K + 2 * K) 2 (K * K) R Nat.prime_two
    (Nat.mul_pos (by omega) (by omega)) hrail
  rw [hcard] at hbound
  by_cases hC0 : 0 ≤ C
  · have hle : C * (1 + weight R) ≤ 2 * C := by
      have : 1 + weight R ≤ 2 := by linarith
      calc C * (1 + weight R) ≤ C * 2 :=
            mul_le_mul_of_nonneg_left this hC0
        _ = 2 * C := by ring
    linarith
  · have hle : C * (1 + weight R) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0)
      have := weight_nonneg (R := R)
      linarith
    have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    linarith

/-- **WALL (label price ≠ owner price).** An owner on rail `2` at
offset `b` pays weight `1 / b`, while the shell mass its rail can
carry is priced at `1 / 2` by `weight_le_of_single_rail`. The ratio
is unbounded: for every `K` there are an endpoint `n` and an owner
offset `b < n` on rail `2` with `K * (1 / b) < 1 / 2`. So the
repaired Lemma L does **not** charge shell mass to actual owner
weights; that cross-shell charging step remains the exact wall for
Erdős 460 (i), and (iii) is untouched. -/
theorem owner_price_ratio_unbounded :
    ∀ K : ℕ, ∃ n b : ℕ, b < n ∧ 2 ∣ n - b ∧
      (K : ℝ) * (1 / (b : ℝ)) < 1 / 2 := by
  intro K
  refine ⟨2 * K + 4, 2 * K + 2, by omega, by use 1; omega, ?_⟩
  have hb : (0 : ℝ) < 2 * K + 2 := by positivity
  rw [show ((2 * K + 2 : ℕ) : ℝ) = 2 * K + 2 by simp]
  rw [mul_one_div, div_lt_iff₀ hb]
  linarith

/-- Controls: empty and singleton rung sets, and the boundary case
`p > X` where separation allows at most one rung per shell. -/
theorem controls :
    weight (∅ : Finset ℕ) = 0 ∧
    (∀ n p X : ℕ, RailSet n p X (∅ : Finset ℕ)) ∧
    (∀ {n p X : ℕ} {R : Finset ℕ}, X < p → RailSet n p X R →
      R.card ≤ 1) := by
  refine ⟨by simp [weight], fun n p X a ha => by simp at ha, ?_⟩
  intro n p X R hpX hR
  have h := card_le_of_single_rail (p := p) (X := X) (R := R)
    (by omega) hR
  have hdiv : X / p = 0 := Nat.div_eq_of_lt hpX
  omega

#print axioms dvd_sub_of_rail
#print axioms card_le_of_single_rail
#print axioms weight_le_card_div
#print axioms weight_le_of_single_rail
#print axioms weight_le_one_add_label
#print axioms not_exists_count_bound
#print axioms owner_price_ratio_unbounded
#print axioms controls

end Erdos460.SingleRail
