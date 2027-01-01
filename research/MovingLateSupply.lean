/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.FixedWheelUpper
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SumPrimeReciprocals
open Finset Filter
open scoped Topology
namespace Erdos460.MovingLate
noncomputable section
open Classical

lemma theta_lower_eventually : ∃ M : ℕ, ∀ n : ℕ, M≤n →
    Real.log 2 / 2 * (n:ℝ) ≤ Chebyshev.theta n := by
  have h := Chebyshev.isLittleO_psi_sub_theta_id.bound
    (by positivity : 0<Real.log 2/2)
  rw [Filter.eventually_atTop] at h
  obtain ⟨X,hX⟩ := h
  obtain ⟨M,hM⟩ := exists_nat_ge X
  refine ⟨max 7 M,?_⟩
  intro n hn
  have hXn : X≤(n:ℝ) := hM.trans (by exact_mod_cast (show M≤n by omega))
  have hsmall := hX n hXn
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n by positivity)] at hsmall
  have hpsi := Chebyshev.psi_ge_of_seven_le (show 7≤n by omega)
  have := (abs_le.mp hsmall).2
  linarith

def primeBand (j : ℕ) : Finset ℕ := (Ioc (16^j) (16^(j+1))).filter Nat.Prime

/-- A constant-ratio Chebyshev band contains reciprocal mass of order 1/j. -/
theorem prime_band_mass : ∃ J : ℕ, ∀ j≥J,
    1/(16*((j:ℝ)+1)) ≤ ∑ p∈primeBand j, 1/(p:ℝ) := by
  obtain ⟨M,hM⟩ := theta_lower_eventually
  refine ⟨M,?_⟩
  intro j hj
  let x : ℕ := 16^j
  have hx : 0<x := by positivity
  have hpow (t : ℕ) : t≤(16:ℕ)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ']
      have : 0<(16:ℕ)^t := by positivity
      omega
  have hjx : j≤x := hpow j
  have hxM : M≤16*x := by omega
  have hl := hM (16*x) hxM
  have hu := Chebyshev.theta_le_log4_mul_x (show (0:ℝ)≤x by positivity)
  have hlog : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [hlog] at hu
  have hsum : Chebyshev.theta (16*x:ℕ) - Chebyshev.theta x =
      ∑ p∈primeBand j, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : Nat.primesLE x⊆Nat.primesLE (16*x) := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (by omega),hp.2⟩
    have hs : Nat.primesLE (16*x) \ Nat.primesLE x = primeBand j := by
      ext p
      simp only [Finset.mem_sdiff,Nat.mem_primesLE,primeBand,mem_filter,mem_Ioc]
      change (p≤16*x ∧ Nat.Prime p) ∧ ¬(p≤x ∧ Nat.Prime p) ↔
        (16^j<p ∧ p≤16^(j+1)) ∧ Nat.Prime p
      rw [pow_succ']
      change (p≤16*x ∧ Nat.Prime p) ∧ ¬(p≤x ∧ Nat.Prime p) ↔
        (x<p ∧ p≤16*x) ∧ Nat.Prime p
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨lt_of_not_ge (fun he=>h3 ⟨he,h2⟩),h1⟩,h2⟩
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨h2,h3⟩,fun h=> (not_le.mpr h1) h.1⟩
    have hh := sum_sdiff (f:=fun p : ℕ=>Real.log p) hsub
    rw [hs] at hh
    linarith
  have hmass : 6 * Real.log 2 * (x:ℝ) ≤ ∑ p∈primeBand j, Real.log p := by
    rw [← hsum]
    have hl' : Real.log 2 / 2 * (16*(x:ℝ)) ≤ Chebyshev.theta (16*x:ℕ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hl
    linarith
  have hpbound : ∀ p∈primeBand j, (p:ℝ)≤16*x := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
    rw [pow_succ'] at h
    exact_mod_cast h
  have hlog16 : Real.log (16:ℝ)=4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hlogx : Real.log (16*(x:ℝ)) = 4*((j:ℝ)+1)*Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    unfold x
    push_cast
    rw [Real.log_pow,hlog16]
    ring
  have hlog2 : 0<Real.log 2 := by positivity
  have hbound : (∑ p∈primeBand j, Real.log p) ≤
      (16*(x:ℝ)* (4*((j:ℝ)+1)*Real.log 2)) * (∑ p∈primeBand j,1/(p:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpos : 0<(p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hlogp := Real.log_le_log hpos (hpbound p hp)
    rw [hlogx] at hlogp
    have hlpos : 0≤4*((j:ℝ)+1)*Real.log 2 := by positivity
    apply hlogp.trans
    rw [mul_one_div,le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right (hpbound p hp) hlpos]
  have hh : 6*Real.log 2*(x:ℝ) ≤ _ := hmass.trans hbound
  have hx' : 0<(x:ℝ) := by positivity
  have hcancel : 6 ≤ 64*((j:ℝ)+1)*(∑ p∈primeBand j,1/(p:ℝ)) := by
    apply (le_of_mul_le_mul_left ?_ (show 0<Real.log 2*(x:ℝ) by positivity))
    convert hh using 1 <;> ring
  apply (div_le_iff₀ (by positivity : 0<16*((j:ℝ)+1))).mpr
  nlinarith
#print axioms prime_band_mass
end
end Erdos460.MovingLate
