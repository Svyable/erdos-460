import research.ExceptionBand

/-! The actual pointwise combined-mass divergence, without a prime number
theorem. This is not full or rough divergence individually. -/

open Finset
namespace Erdos460.ExceptionPincer

noncomputable def combinedMass (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n A + SixReturns.mass (n%2) (SixReturns.distant n (n%2) (n-n%2-1) A)

/-- Every sufficiently late endpoint pays arbitrarily much in either
selected mass or distant source mass. The centre is the even anchor
at that endpoint, and the cutoff is the whole allowed positive range. -/
theorem combined_diverges :
    ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ, Greedy true n A →
      C < combinedMass n A := by
  intro C
  let E := Real.exp (400*(C+102)+4)
  have Epos : 0 < E := Real.exp_pos _
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k0,hk0⟩ := exists_nat_gt (8*E/(Real.log 2)^2+7)
  have k0big : (7:ℝ) < k0 := by
    have z : 0 ≤ 8*E/(Real.log 2)^2 := by positivity
    linarith
  have k0nat : 7 ≤ k0 := by exact_mod_cast k0big.le
  refine ⟨2^k0+2,?_⟩
  intro n hn A G
  let s := n%2
  let m := n-s
  let D := m-1
  let k := Nat.log 2 m
  let Y := k+6
  let K := k+1
  have hs : s ≤ 1 := by unfold s; omega
  have powpos : 0 < 2^k0 := by positivity
  have pm : 2^k0 ≤ m := by unfold m; omega
  have mpos : 0 < m := lt_of_lt_of_le powpos pm
  have kb : k0 ≤ k := Nat.le_log_of_pow_le (by decide) pm
  have k7 : 7 ≤ k := k0nat.trans kb
  have klo : 0 < k := by omega
  have dy : D+1=m := by unfold D; omega
  have lo : 3 ≤ D := by
    have p : 2^7 ≤ 2^k0 := Nat.pow_le_pow_right (by decide) k0nat
    have : 128 ≤ m := p.trans pm
    unfold D
    omega
  have hi : s+D<n := by unfold m D at *; omega
  have hy : 5 ≤ Y := by unfold Y; omega
  have hK : K ≤ Y := by unfold K Y; omega
  have height : n-s ≤ Y^K := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    change m < 2^K at h
    exact h.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y) _)
  have harm : (k:ℝ)*Real.log 2 ≤ ∑ a ∈ Icc 1 D, 1/(a:ℝ) := by
    have hpow : 2^k ≤ m := Nat.pow_log_le_self 2 mpos.ne'
    have hlog : Real.log ((2^k : ℕ):ℝ) ≤ Real.log (m:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    push_cast at hlog
    rw [Real.log_pow] at hlog
    have hH := log_add_one_le_harmonic D
    rw [dy,harmonic_eq_sum_Icc] at hH
    push_cast at hH
    simpa only [one_div] using hlog.trans hH
  by_contra! fail
  change weight n A + SixReturns.mass s (SixReturns.distant n s D A) ≤ C at fail
  have p := moving_pincer G hs lo hi hy height
  have yR : 0 < (Y:ℝ) := by positivity
  have ratio : (K:ℝ)/(Y:ℝ) ≤ 1 := (div_le_one yR).mpr (by exact_mod_cast hK)
  have e : Real.exp (400*(weight n A +
      SixReturns.mass s (SixReturns.distant n s D A)+102)+4*(K:ℝ)/(Y:ℝ)) ≤ E := by
    unfold E
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    linarith
  have main := p.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have par : 4*((Y:ℝ)+1) ≤ 8*(k:ℝ) := by
    unfold Y
    push_cast
    have r : (7:ℝ) ≤ k := by exact_mod_cast k7
    linarith
  have bound := main.trans (mul_le_mul_of_nonneg_right par Epos.le)
  have kh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (k:ℝ)*Real.log 2) harm 2
  have kcancel : (k:ℝ)*(Real.log 2)^2 ≤ 8*E := by
    have q : 0 < (k:ℝ) := by exact_mod_cast klo
    apply (mul_le_mul_iff_right₀ q).mp
    nlinarith [kh.trans bound]
  have contrad : (k0:ℝ)*(Real.log 2)^2 ≤ 8*E :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast kb) (sq_nonneg _)).trans kcancel
  have z : 0 ≤ 8*E/(Real.log 2)^2 := by positivity
  have v : 8*E/(Real.log 2)^2 < (k0:ℝ) := by linarith
  exact (not_lt_of_ge contrad) ((div_lt_iff₀ (sq_pos_of_pos logpos)).mp v)

end Erdos460.ExceptionPincer
#print axioms Erdos460.ExceptionPincer.combined_diverges
