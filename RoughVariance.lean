module
public import Mathlib

@[expose] public section

/-! # Erdős 460 review: Abel-summation lemma for the rough-sum variance bound

ProofBot artifact (see review/almost-all/ALMOST-ALL.md, step <2>3). For a
nonnegative nonincreasing weight F and q ≥ 1, the partial sums of
F(h)·(1[q ∣ h] − 1/q) over h ∈ (0, M] lie in [−F 1, 0]. -/

open scoped BigOperators
open Finset

namespace Erdos460.RoughVariance

/-- Centered divisibility indicator. -/
noncomputable def e (q h : ℕ) : ℝ := (if q ∣ h then 1 else 0) - 1 / (q : ℝ)

theorem sum_e_eq (q M : ℕ) (hq : 0 < q) :
    ∑ h ∈ Ioc 0 M, e q h = ((M / q : ℕ) : ℝ) - M / q := by
  unfold e
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.card_Ioc]
  simp [nsmul_eq_mul]; ring

theorem sum_e_bounds (q M : ℕ) (hq : 0 < q) :
    -1 < ∑ h ∈ Ioc 0 M, e q h ∧ ∑ h ∈ Ioc 0 M, e q h ≤ 0 := by
  rw [sum_e_eq q M hq]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · have hdm := Nat.div_add_mod M q
    have hmod := Nat.mod_lt M hq
    have h1 : (M : ℝ) = q * ((M / q : ℕ) : ℝ) + ((M % q : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have h2 : ((M % q : ℕ) : ℝ) < q := by exact_mod_cast hmod
    have : (M : ℝ) / q < ((M / q : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hqR]; nlinarith
    linarith
  · have := Nat.cast_div_le (m := M) (n := q) (α := ℝ); linarith

/-- Abel summation bound: −F 1 ≤ ∑_{h ∈ (0,M]} F h · e q h ≤ 0. -/
theorem abel_bound (F : ℕ → ℝ) (q M : ℕ) (hq : 0 < q)
    (hanti : ∀ h, 1 ≤ h → F (h + 1) ≤ F h) (hnn : ∀ h, 0 ≤ F h) :
    -F 1 ≤ ∑ h ∈ Ioc 0 M, F h * e q h ∧ ∑ h ∈ Ioc 0 M, F h * e q h ≤ 0 := by
  -- invariant on T(M) = E(M) - S(M) F(M), for M ≥ 1
  have key : ∀ M, 1 ≤ M →
      -(F 1 - F M) ≤ (∑ h ∈ Ioc 0 M, F h * e q h) - (∑ h ∈ Ioc 0 M, e q h) * F M ∧
      (∑ h ∈ Ioc 0 M, F h * e q h) - (∑ h ∈ Ioc 0 M, e q h) * F M ≤ 0 := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp; constructor <;> linarith [mul_comm (e q 1) (F 1)]
      have ih' := ih hk
      rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega)]
      have hS := sum_e_bounds q k hq
      have hdec := hanti k hk
      set S := ∑ h ∈ Ioc 0 k, e q h
      set E := ∑ h ∈ Ioc 0 k, F h * e q h
      -- T(k+1) = T(k) + S (F k - F (k+1))
      have hT : E + F (k+1) * e q (k+1) - (S + e q (k+1)) * F (k+1)
          = (E - S * F k) + S * (F k - F (k+1)) := by ring
      rw [hT]
      constructor <;> nlinarith [ih'.1, ih'.2, hS.1, hS.2, hdec]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; exact hnn 1
  have hk := key M hM
  have hS := sum_e_bounds q M hq
  have hFM := hnn M
  constructor <;> nlinarith [hk.1, hk.2, hS.1, hS.2]

/-- Absolute-value form. -/
theorem abs_abel_bound (F : ℕ → ℝ) (q M : ℕ) (hq : 0 < q)
    (hanti : ∀ h, 1 ≤ h → F (h + 1) ≤ F h) (hnn : ∀ h, 0 ≤ F h) :
    |∑ h ∈ Ioc 0 M, F h * e q h| ≤ F 1 := by
  have := abel_bound F q M hq hanti hnn
  rw [abs_le]; constructor <;> linarith [hnn 1]

/-- Local factors of the two-point correlation at an odd prime p (see ALMOST-ALL.md):
α = (1-2/p)/(1-1/p)^2, β = p/(p-1)^2. Complete-period mean α + β/p = 1. -/
theorem local_mean_one (p : ℝ) (hp : 2 < p) :
    (1 - 2 / p) / (1 - 1 / p) ^ 2 + p / (p - 1) ^ 2 / p = 1 := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  have : (1 - 1 / p) = (p - 1) / p := by field_simp
  rw [this]; field_simp; ring

/-- Total mass α + β = p/(p-1) = (1 - 1/p)⁻¹ (the p | h factor). -/
theorem local_total (p : ℝ) (hp : 2 < p) :
    (1 - 2 / p) / (1 - 1 / p) ^ 2 + p / (p - 1) ^ 2 = (1 - 1 / p)⁻¹ := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  have : (1 - 1 / p) = (p - 1) / p := by field_simp
  rw [this]; field_simp; ring

/-- At p = 2: α = 0 and β = 2, so mean α + β/2 = 1 and total α + β = 2 = (1-1/2)⁻¹. -/
theorem local_two : (1 - 2 / (2:ℝ)) / (1 - 1 / 2) ^ 2 = 0 ∧
    (1 - 1 / (2:ℝ)) / (1 - 1 / 2) ^ 2 = 2 := by norm_num

end Erdos460.RoughVariance
