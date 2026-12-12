import OffsetEuler
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! An elementary factorial valuation bound discharges the Euler-envelope
hypothesis for every fixed polynomial cutoff. No PNT or Mertens input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators
namespace Erdos460.Acquisition.OffsetEuler

/-- The first summand in Legendre's factorial formula. -/
theorem div_le_factorial_valuation {X p : ℕ} (hp : Nat.Prime p) :
    X/p ≤ X.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p X+2) (by omega)]
  have h := Finset.single_le_sum (s := Finset.Ico 1 (Nat.log p X+2))
    (f := fun i => X/p^i) (fun _ _ => Nat.zero_le _) (a := 1)
    (by simp)
  simpa using h

/-- Rounding X/p loses at most a factor of two when p≤X. -/
theorem half_quotient {X p : ℕ} (hp : 0 < p) (hpX : p ≤ X) :
    (X : ℝ)/(2*(p : ℝ)) ≤ ((X/p : ℕ) : ℝ) := by
  have hq : 1 ≤ X/p := Nat.div_pos hpX hp
  have hmod := Nat.mod_add_div X p
  have hlt := Nat.mod_lt X hp
  have hmul : p ≤ p*(X/p) := by simpa using Nat.mul_le_mul_left p hq
  have hnat : X ≤ 2*p*(X/p) := by
    rw [Nat.mul_assoc, Nat.two_mul]
    omega
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(p:ℝ))).mpr
  have hr : (X : ℝ) ≤ 2*(p:ℝ)*((X/p:ℕ):ℝ) := by exact_mod_cast hnat
  simpa only [mul_comm] using hr

/-- The logarithmic factorial budget bounds prime reciprocal mass on
(M,X], uniformly in X and with the original prime labels. -/
theorem prime_window_harmonic {M X : ℕ} (hM : 3 ≤ M) (hMX : M ≤ X) :
    (∑ p ∈ largePrimes M X, (p : ℝ)⁻¹) ≤ 2*Real.log (X:ℝ)/Real.log (M:ℝ) := by
  have hlogM : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hlocal : ∀ p ∈ largePrimes M X,
      ((X:ℝ)*Real.log (M:ℝ)/2)*(p:ℝ)⁻¹ ≤
        (X.factorial.factorization p : ℝ)*Real.log (p:ℝ) := by
    intro p hp
    obtain ⟨hpr,hpp,hMp⟩ := Finset.mem_filter.mp hp
    have hpX : p ≤ X := by have := Finset.mem_range.mp hpr; omega
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
    have hlog : Real.log (M:ℝ) ≤ Real.log (p:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hMp.le)
    have hfactor : ((X/p:ℕ):ℝ) ≤ (X.factorial.factorization p:ℝ) := by
      exact_mod_cast div_le_factorial_valuation (X := X) hpp
    calc
      _ = (X:ℝ)/(2*(p:ℝ))*Real.log (M:ℝ) := by field_simp
      _ ≤ ((X/p:ℕ):ℝ)*Real.log (M:ℝ) :=
        mul_le_mul_of_nonneg_right (half_quotient hpp.pos hpX) hlogM.le
      _ ≤ (X.factorial.factorization p:ℝ)*Real.log (p:ℝ) :=
        mul_le_mul hfactor hlog hlogM.le (by positivity)
  have hsub : largePrimes M X ⊆ X.factorial.factorization.support := by
    intro p hp
    obtain ⟨hpr,hpp,_⟩ := Finset.mem_filter.mp hp
    have hpX : p ≤ X := by have := Finset.mem_range.mp hpr; omega
    apply Finsupp.mem_support_iff.mpr
    have hd := div_le_factorial_valuation (X := X) hpp
    have hpos := Nat.div_pos hpX hpp.pos
    omega
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum] at hsum
  have hlogfac : (∑ p ∈ largePrimes M X, (X.factorial.factorization p:ℝ)*Real.log (p:ℝ)) ≤
      Real.log (X.factorial:ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hp' := (Nat.mem_primeFactors.mp (by rwa [Nat.support_factorization] at hp)).1
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
  have hfac : Real.log (X.factorial:ℝ) ≤ (X:ℝ)*Real.log (X:ℝ) := by
    calc
      _ ≤ Real.log ((X:ℝ)^X) := Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow X)
      _ = _ := Real.log_pow _ _
  have hmain := le_trans hsum (le_trans hlogfac hfac)
  apply (le_div_iff₀ hlogM).mpr
  have hle : (X:ℝ)/2 * ((∑ p ∈ largePrimes M X, (p:ℝ)⁻¹)*Real.log (M:ℝ)) ≤
      (X:ℝ)*Real.log (X:ℝ) := by
    convert hmain using 1; ring
  have hpos : 0 < (X:ℝ)/2 := by positivity
  apply (le_of_mul_le_mul_left ?_ hpos)
  calc
    _ ≤ (X:ℝ)*Real.log (X:ℝ) := hle
    _ = _ := by ring

/-- Log of each Euler factor is at most twice its prime reciprocal. -/
theorem log_factor_le {p : ℕ} (hp : Nat.Prime p) :
    Real.log ((1-(p:ℝ)⁻¹)⁻¹) ≤ 2*(p:ℝ)⁻¹ := by
  let u : ℝ := (p:ℝ)⁻¹
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hu : u ≤ 1/2 := by
    dsimp [u]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hpos : 0 < 1-u := by linarith
  have hi : (1-u)⁻¹ ≤ 1+2*u := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hu0 (show 0 ≤ 1-2*u by linarith)]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  change Real.log ((1-u)⁻¹) ≤ 2*u
  linarith

/-- Quantitative finite envelope, via factorial rather than prime asymptotics. -/
theorem window_product_bound {M X : ℕ} (hM : 3 ≤ M) (hMX : M ≤ X) :
    factorProduct (largePrimes M X) ≤ Real.exp (4*Real.log (X:ℝ)/Real.log (M:ℝ)) := by
  have hpos : ∀ p ∈ largePrimes M X, 0 < (1-(p:ℝ)⁻¹)⁻¹ := by
    intro p hp
    exact lt_of_lt_of_le zero_lt_one (factor_ge_one (Finset.mem_filter.mp hp).2.1)
  have hprod : 0 < factorProduct (largePrimes M X) := Finset.prod_pos hpos
  apply (Real.log_le_iff_le_exp hprod).mp
  unfold factorProduct
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  calc
    _ ≤ ∑ p ∈ largePrimes M X, 2*(p:ℝ)⁻¹ :=
      Finset.sum_le_sum (fun _ hp => log_factor_le (Finset.mem_filter.mp hp).2.1)
    _ = 2*(∑ p ∈ largePrimes M X, (p:ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(2*Real.log (X:ℝ)/Real.log (M:ℝ)) :=
      mul_le_mul_of_nonneg_left (prime_window_harmonic hM hMX) (by norm_num)
    _ = _ := by ring

/-- Uniform bound for EVERY fixed polynomial scale, not only the
square-root cutoff or one fixed finite prefix. -/
theorem polynomial_product_bound {M K : ℕ} (hM : 3 ≤ M) (hK : 1 ≤ K) :
    factorProduct (largePrimes M (M^K)) ≤ Real.exp (4*(K:ℝ)) := by
  have hMX : M ≤ M^K := by
    have h := Nat.pow_le_pow_right (by omega : 0 < M) hK
    simpa using h
  have h := window_product_bound hM hMX
  have hlogM : Real.log (M:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<M by omega))).ne'
  have he : 4*Real.log ((M^K:ℕ):ℝ)/Real.log (M:ℝ) = 4*(K:ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    field_simp
  rwa [he] at h

/-- Unconditional cofinal equivalence for the original explicit family.
The remaining sum starts AFTER M^K, at the same endpoint. -/
theorem polynomial_residual_iff {K : ℕ} (hK : 1 ≤ K) :
    CofinalBound lockedCost ↔ CofinalBound (lockedResidual (fun M => M^K)) :=
  locked_cofinal_iff (B := Real.exp (4*(K:ℝ)))
    (fun _ hM => polynomial_product_bound hM hK)

/-- Exact flip: a cofinal bounded polynomial residual at one fixed
K≥1 refutes the all-endpoint divergence target, unconditionally. -/
theorem polynomial_residual_refutes_divergence {K : ℕ} (hK : 1 ≤ K)
    (h : CofinalBound (lockedResidual (fun M => M^K))) : ¬ GreedyDivergence :=
  locked_cofinal_refutes_divergence ((polynomial_residual_iff hK).mpr h)

#print axioms div_le_factorial_valuation
#print axioms half_quotient
#print axioms prime_window_harmonic
#print axioms log_factor_le
#print axioms window_product_bound
#print axioms polynomial_product_bound
#print axioms polynomial_residual_iff
#print axioms polynomial_residual_refutes_divergence
end Erdos460.Acquisition.OffsetEuler
