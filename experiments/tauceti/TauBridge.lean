module
public import TauCeti.NumberTheory.Mertens
public import TauCeti.NumberTheory.Chebyshev.Mertens
public import TauCeti.NumberTheory.Chebyshev.PrimeTail
public import TauCeti.NumberTheory.PrimeCounting.Asymptotics
public import TauCeti.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.SelbergSieve.Bounds
public import TauCeti.NumberTheory.SelbergSieve.LambdaSquared
public import TauCeti.Data.Int.ChineseRemainder
public import TauCeti.NumberTheory.SmoothNumbers

@[expose] public section

open scoped BigOperators
namespace Erdos460TauBridge

/-- Inclusive finite prime product used in the rough-prefix and
conditional zero-liminf arguments. -/
noncomputable def V (x : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)

/-- Two-sided conditional survival estimate with constants uniform in
both cutoffs. The estimate is for V(x)/V(y); identifying this quotient
with the conditional CRT survival probability is a separate finite step. -/
theorem conditional_survival_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      c * (Real.log y / Real.log x) ≤ V x / V y ∧
      V x / V y ≤ C * (Real.log y / Real.log x) := by
  obtain ⟨a,b,ha,hb,h⟩ := TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds
  refine ⟨a/b,b/a,div_pos ha hb,div_pos hb ha,?_⟩
  intro y x hy hyx
  have hx : 2 ≤ x := hy.trans hyx
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hY : a/Real.log y ≤ V y ∧ V y ≤ b/Real.log y := h y hy
  have hX : a/Real.log x ≤ V x ∧ V x ≤ b/Real.log x := h x hx
  have hvy : 0 < V y := (div_pos ha hly).trans_le hY.1
  constructor
  · calc
      (a/b)*(Real.log y/Real.log x) = (a/Real.log x)/(b/Real.log y) := by
        field_simp
        <;> ring
      _ ≤ (a/Real.log x)/V y :=
        div_le_div_of_nonneg_left (div_pos ha hlx).le hvy hY.2
      _ ≤ V x/V y := div_le_div_of_nonneg_right hX.1 hvy.le
  · calc
      V x/V y ≤ (b/Real.log x)/V y :=
        div_le_div_of_nonneg_right hX.2 hvy.le
      _ ≤ (b/Real.log x)/(a/Real.log y) :=
        div_le_div_of_nonneg_left (div_pos hb hlx).le (div_pos ha hly) hY.1
      _ = (b/a)*(Real.log y/Real.log x) := by
        field_simp
        <;> ring

/-- Uniform interval mass for distinct primes. Used for blocker bands
rather than the much weaker bound by all integer reciprocals. -/
theorem prime_band_mass_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      (∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹)
      ≤ Real.log (Real.log x / Real.log y) + C / Real.log y := by
  obtain ⟨c,hc⟩ := TauCeti.exists_abs_sum_sdiff_primesLE_inv_sub_log_div_le
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro y x hy hyx
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (hc y x hy hyx)).2
  have h2 := div_le_div_of_nonneg_right (le_max_left c 0) hly.le
  linarith

/-- A finite logarithmic prime-square tail, directly reusable in
two-prime collision estimates. -/
theorem collision_prime_square_tail {S : Finset ℕ} {y : ℝ}
    (hy : 0 < y) (hp : ∀ p ∈ S, p.Prime)
    (hlarge : ∀ p ∈ S, y ≤ (p : ℝ)) :
    ∑ p ∈ S, Real.log p / (p : ℝ)^2 ≤ 2 * Real.log 4 / y :=
  TauCeti.sum_log_div_sq_le_of_prime hy hp hlarge

end Erdos460TauBridge
