/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.FixedWheelUpper
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SumPrimeReciprocals
open Finset
namespace Erdos460.MovingLate
noncomputable section
open Classical

lemma wheel_primeFactors (P : Finset ℕ) (hP : ∀ p∈P,Nat.Prime p) :
    (wheel P).primeFactors=P := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    by_contra hnot
    have hc := wheel_good P hP p (by
      intro q hq hqd
      have he : q=p := (hp.eq_one_or_self_of_dvd q hqd).resolve_left (hP q hq).ne_one
      exact hnot (he ▸ hq))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_refl p) hd hc
  · intro hp
    exact ⟨hP p hp,dvd_prod_of_mem _ hp,(wheel_pos P hP).ne'⟩

lemma wheelUnits_card (D : ℕ) : (wheelUnits D).card=Nat.totient D := by
  rw [Nat.totient_eq_card_coprime]
  unfold wheelUnits
  congr 1
  ext p
  simp [Nat.coprime_comm]

theorem exists_sparse_wheel (ε : ℝ) (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀ p∈P,Nat.Prime p) ∧
      ((wheelUnits (wheel P)).card:ℝ)/(wheel P:ℝ)<ε := by
  have hlarge : ∃ P : Finset ℕ, (∀ p∈P,Nat.Prime p) ∧
      -Real.log ε < ∑ p∈P,1/(p:ℝ) := by
    by_contra! h
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (fun p=>Set.indicator_nonneg (fun _ _=>by positivity) p)
    intro P
    specialize h (P.filter Nat.Prime) (fun p hp=>(mem_filter.mp hp).2)
    rw [sum_filter] at h
    simpa [Set.indicator] using h
  obtain ⟨P,hP,hlarge⟩ := hlarge
  refine ⟨P,hP,?_⟩
  have hD := wheel_pos P hP
  have he := Nat.totient_eq_mul_prod_factors (wheel P)
  rw [wheel_primeFactors P hP] at he
  have he' : (Nat.totient (wheel P):ℝ)=(wheel P:ℝ)*∏ p∈P,(1-(p:ℝ)⁻¹) := by
    have hh := congrArg (fun q : ℚ => (q:ℝ)) he
    simpa using hh
  rw [wheelUnits_card,he',mul_div_cancel_left₀ _ (by positivity : (wheel P:ℝ)≠0)]
  calc
    _ ≤ ∏ p∈P,Real.exp (-(p:ℝ)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp' : 1≤(p:ℝ) := by exact_mod_cast (hP p hp).one_lt.le
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
      · intro p hp
        simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(p:ℝ)⁻¹)
    _ = Real.exp (-(∑ p∈P,1/(p:ℝ))) := by rw [← Real.exp_sum,Finset.sum_neg_distrib]; simp [one_div]
    _ < ε := by rw [← Real.exp_log hε] at ⊢; apply Real.exp_lt_exp.mpr; linarith

theorem full_mass_uniform_log (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, ∀ n : ℕ, recipMass (positiveSelected n) ≤ K+ε*(1+Real.log n) := by
  obtain ⟨P,hP,hρ⟩ := exists_sparse_wheel ε hε
  refine ⟨P.card+wheel P,?_⟩
  intro n
  have h := full_fixed_wheel_upper n P hP
  have hd : 0<(wheel P:ℝ) := by exact_mod_cast wheel_pos P hP
  have he : (∑ j∈Icc 1 n,1/((wheel P:ℝ)*(j:ℝ))) =
      (wheel P:ℝ)⁻¹ * (harmonic n:ℝ) := by
    simp [harmonic_eq_sum_Icc, one_div, Finset.mul_sum, mul_comm]
  rw [he] at h
  have hH := harmonic_le_one_add_log n
  have hn : 0≤1+Real.log n := by
    cases n with
    | zero => simp
    | succ n => exact add_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hcoeff : 0≤((wheelUnits (wheel P)).card:ℝ)/(wheel P:ℝ) := by positivity
  have h' := mul_le_mul_of_nonneg_left hH hcoeff
  have h'' := mul_le_mul_of_nonneg_right hρ.le hn
  rw [div_eq_mul_inv] at h' h''
  nlinarith
#print axioms exists_sparse_wheel
#print axioms full_mass_uniform_log
end
end Erdos460.MovingLate
