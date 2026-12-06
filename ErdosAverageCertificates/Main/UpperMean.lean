module
public import ErdosAverageCertificates.Main.UpperMeanIdentity
public import ErdosAverageCertificates.Main.AverageOrderAssembly
public import ErdosAverageCertificates.Analytic.RoughRecursion
public import ErdosAverageCertificates.Analytic.MertensBridge
public import Mathlib.Tactic

@[expose] public section


/-!
# Upper-mean Mertens model and assembly target

This module proves the exact finite identities, literal-cutoff normalization,
third-Mertens expansion, and a complete moving-cutoff model comparison needed
for the paper's `prop:upper`.  The sole remaining analytic input is exposed as
the finite proposition `AggregateUpperRoughSieveDiscrepancy`; it is a theorem
argument, not an ambient assumption.  Thus the final paper-facing theorem is
intentionally conditional until an upper/fundamental sieve supplies that
aggregate estimate.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- Exact rough-count sum after the finite upper change of variables. -/
noncomputable def upperRoughCountMeanSum (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 16 N,
    (1 / (r : ℝ)) * realRoughCount (N - r) (dualCutoff r)

/-- Real form of the exact finite identity behind `prop:upper`. -/
theorem upperResidualPartialSum_eq_upperRoughCountMeanSum (N : ℕ) :
    upperResidualPartialSum N = upperRoughCountMeanSum N := by
  unfold upperResidualPartialSum upperRoughCountMeanSum
  exact upperResidual_mean_exact N

/-- Natural cutoff representing the literal real cutoff exactly on primes. -/
noncomputable def dualCutoffNat (r : ℕ) : ℕ :=
  ⌊dualCutoff r⌋₊

/-- The canonical finite prime product at the moving dual cutoff. -/
noncomputable def dualPrimeProduct (r : ℕ) : ℝ :=
  primeMertensProduct (dualCutoffNat r)

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)

theorem dualCutoff_ge_two {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ dualCutoff n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_le_one]
  have hratio : (0 : ℝ) < (n : ℝ) / 16 := by positivity
  have hlogratio := Real.log_le_sub_one_of_pos hratio
  have hdecomp : Real.log (n : ℝ) =
      Real.log ((n : ℝ) / 16) + Real.log 16 := by
    rw [← Real.log_mul (by positivity : (n : ℝ) / 16 ≠ 0)
      (by norm_num : (16 : ℝ) ≠ 0)]
    congr 1
    field_simp
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
    rw [hdecomp]
    calc
      Real.log ((n : ℝ) / 16) + Real.log 16 ≤
          ((n : ℝ) / 16 - 1) + 4 := add_le_add hlogratio hlog16
      _ ≤ (n : ℝ) / 4 := by
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
  unfold dualCutoff
  rw [le_div_iff₀ (mul_pos (by norm_num) hlog)]
  linarith

theorem dualLog_pos {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (dualCutoff n) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (dualCutoff_ge_two hn))

theorem dualCutoffNat_ge_two {n : ℕ} (hn : 16 ≤ n) :
    2 ≤ dualCutoffNat n := by
  unfold dualCutoffNat
  exact Nat.le_floor (dualCutoff_ge_two hn)

theorem isRoughReal_dualCutoff_iff {m r : ℕ} (hr : 16 ≤ r) :
    IsRoughReal m (dualCutoff r) ↔ IsRough m (dualCutoffNat r) := by
  have hcut0 : 0 ≤ dualCutoff r := (dualCutoff_ge_two hr).trans' (by norm_num)
  unfold IsRoughReal IsRough dualCutoffNat
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      intro p hp hpm
      exact (Nat.floor_lt hcut0).2 (h p hp hpm)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      intro p hp hpm
      exact (Nat.floor_lt hcut0).1 (h p hp hpm)

theorem realRoughCount_dualCutoff_eq {x r : ℕ} (hr : 16 ≤ r) :
    realRoughCount x (dualCutoff r) = roughCount x (dualCutoffNat r) := by
  classical
  unfold realRoughCount roughCount
  congr 1
  ext m
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ isRoughReal_dualCutoff_iff hr

theorem dualPrimeProduct_eq_exp_error {r : ℕ} (hr : 16 ≤ r) :
    dualPrimeProduct r =
      Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (Mertens.E₃ (dualCutoff r)) /
        Real.log (dualCutoff r) := by
  unfold dualPrimeProduct dualCutoffNat
  rw [primeMertensProduct_eq_library]
  exact Mertens.prod_one_minus_div_prime_eq
    (lt_of_lt_of_le (by norm_num) (dualCutoff_ge_two hr))

/-- Exact prime-product density sum at all paper distances. -/
noncomputable def upperPrimeProductDensityModel (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 16 N, dualPrimeProduct r / (r : ℝ)

/-- Termwise third-Mertens expansion of the exact moving prime-product
density model, with no dropped endpoint. -/
theorem upperPrimeProductDensityModel_eq (N : ℕ) :
    upperPrimeProductDensityModel N =
      ∑ r ∈ Finset.Ico 16 N,
        (Real.exp (-Real.eulerMascheroniConstant) *
            Real.exp (Mertens.E₃ (dualCutoff r)) /
          Real.log (dualCutoff r)) / (r : ℝ) := by
  unfold upperPrimeProductDensityModel
  apply Finset.sum_congr rfl
  intro r hr
  rw [dualPrimeProduct_eq_exp_error (Finset.mem_Ico.mp hr).1]

/-- The exact upper rough-count sum can equivalently be written with the
canonical natural floor cutoff. -/
theorem upperRoughCountMeanSum_eq_floorModel (N : ℕ) :
    upperRoughCountMeanSum N =
      ∑ r ∈ Finset.Ico 16 N,
        (1 / (r : ℝ)) * roughCount (N - r) (dualCutoffNat r) := by
  unfold upperRoughCountMeanSum
  apply Finset.sum_congr rfl
  intro r hr
  rw [realRoughCount_dualCutoff_eq (Finset.mem_Ico.mp hr).1]

theorem dualLog_le_log {n : ℕ} (hn : 16 ≤ n) :
    Real.log (dualCutoff n) ≤ Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hden : 1 ≤ 2 * Real.log (n : ℝ) := by linarith
  apply Real.log_le_log
  · unfold dualCutoff
    positivity
  · unfold dualCutoff
    rw [div_le_iff₀ (mul_pos (by norm_num) hlog)]
    nlinarith

theorem quarter_log_le_dualLog {n : ℕ} (hn : 256 ≤ n) :
    (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (dualCutoff n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.log_le_rpow_div (x := (n : ℝ)) hn0.le
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [show (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt n by
      exact (Real.sqrt_eq_rpow (n : ℝ)).symm] at h
    norm_num at h ⊢
    linarith
  have hcut_lower : Real.sqrt (n : ℝ) / 4 ≤ dualCutoff n := by
    unfold dualCutoff
    have hden : 0 < 2 * Real.log (n : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have hsquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt hn0.le
    nlinarith
  have hsqrtdiv : 0 < Real.sqrt (n : ℝ) / 4 := by positivity
  have hlogcut := Real.log_le_log hsqrtdiv hcut_lower
  have hlog_sqrt_div :
      Real.log (Real.sqrt (n : ℝ) / 4) =
        Real.log (n : ℝ) / 2 - Real.log 4 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hn0.le]
  have hlog256 : Real.log (256 : ℝ) = 4 * Real.log 4 := by
    rw [show (256 : ℝ) = 4 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog4bound : 4 * Real.log 4 ≤ Real.log (n : ℝ) := by
    rw [← hlog256]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [hlog_sqrt_div] at hlogcut
  linarith

/-! ## A telescoping moving-cutoff density model -/

/-- Logarithmic potential attached to the literal cutoff `r/(2 log r)`. -/
noncomputable def dualLogPotential (r : ℕ) : ℝ :=
  Real.log (Real.log (dualCutoff r))

/-- A finite moving-cutoff Mertens model.  Its summand is the exact forward
difference of the logarithmic potential, so there is no asymptotic notation
hidden in the definition. -/
noncomputable def upperMovingMertensModel (N : ℕ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) *
    ∑ r ∈ Finset.Ico 16 N,
      (dualLogPotential (r + 1) - dualLogPotential r)

/-- Partial main term obtained by multiplying the moving-cutoff density by
the ambient interval length. -/
noncomputable def upperMovingMertensPartialMain (N : ℕ) : ℝ :=
  (N : ℝ) * upperMovingMertensModel N

private theorem sum_Ico_forwardDifference (f : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ih]
      ring

/-- Exact telescoping of the moving-cutoff model. -/
theorem upperMovingMertensModel_eq {N : ℕ} (hN : 16 ≤ N) :
    upperMovingMertensModel N =
      Real.exp (-Real.eulerMascheroniConstant) *
        (dualLogPotential N - dualLogPotential 16) := by
  unfold upperMovingMertensModel
  rw [sum_Ico_forwardDifference _ hN]

theorem dualLogPotential_sub_loglog_abs_le {N : ℕ} (hN : 256 ≤ N) :
    |dualLogPotential N - Real.log (Real.log (N : ℝ))| ≤
      |Real.log (1 / 4 : ℝ)| := by
  have hN16 : 16 ≤ N := by omega
  have hL : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hZ : 0 < Real.log (dualCutoff N) := dualLog_pos hN16
  have hlow := quarter_log_le_dualLog hN
  have hhigh := dualLog_le_log hN16
  have hloglow := Real.log_le_log (mul_pos (by norm_num) hL) hlow
  have hloghigh := Real.log_le_log hZ hhigh
  have hquarter :
      Real.log ((1 / 4 : ℝ) * Real.log (N : ℝ)) =
        Real.log (1 / 4 : ℝ) + Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) hL.ne']
  rw [hquarter] at hloglow
  have hlower : Real.log (1 / 4 : ℝ) ≤
      dualLogPotential N - Real.log (Real.log (N : ℝ)) := by
    unfold dualLogPotential
    linarith
  have hupper : dualLogPotential N - Real.log (Real.log (N : ℝ)) ≤ 0 := by
    unfold dualLogPotential
    linarith
  have hq : Real.log (1 / 4 : ℝ) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  rw [abs_le]
  constructor
  · rw [abs_of_nonpos hq, neg_neg]
    exact hlower
  · exact hupper.trans (abs_nonneg _)

/-- An explicit (non-numerical) constant for the finite lower endpoint and
the cutoff normalization. -/
noncomputable def upperMovingModelErrorConstant : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) *
    (|Real.log (1 / 4 : ℝ)| + |dualLogPotential 16|)

theorem upperMovingModelErrorConstant_nonneg :
    0 ≤ upperMovingModelErrorConstant := by
  unfold upperMovingModelErrorConstant
  positivity

theorem upperMovingMertensModel_loglog_bound {N : ℕ} (hN : 256 ≤ N) :
    |upperMovingMertensModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))| ≤
      upperMovingModelErrorConstant := by
  have hN16 : 16 ≤ N := by omega
  rw [upperMovingMertensModel_eq hN16]
  have hmain := dualLogPotential_sub_loglog_abs_le hN
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  unfold upperMovingModelErrorConstant
  change |c * (dualLogPotential N - dualLogPotential 16) -
      c * Real.log (Real.log (N : ℝ))| ≤
    c * (|Real.log (1 / 4 : ℝ)| + |dualLogPotential 16|)
  rw [show c * (dualLogPotential N - dualLogPotential 16) -
      c * Real.log (Real.log (N : ℝ)) =
      c * ((dualLogPotential N - Real.log (Real.log (N : ℝ))) -
        dualLogPotential 16) by ring, abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (abs_sub _ _).trans (add_le_add hmain le_rfl)

/-- The moving-cutoff density model has the paper's exact main term with a
linear error after multiplication by `N`. -/
theorem upperMovingMertensPartialMain_hasLinearError :
    HasLinearError upperMovingMertensPartialMain erdosAverageMainTerm := by
  refine ⟨upperMovingModelErrorConstant,
    upperMovingModelErrorConstant_nonneg, 256, ?_⟩
  intro N hN
  have hmodel := upperMovingMertensModel_loglog_bound hN
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold upperMovingMertensPartialMain erdosAverageMainTerm
  rw [show (N : ℝ) * upperMovingMertensModel N -
      Real.exp (-Real.eulerMascheroniConstant) * (N : ℝ) *
        Real.log (Real.log (N : ℝ)) =
      (N : ℝ) * (upperMovingMertensModel N -
        Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log (N : ℝ))) by ring,
    abs_mul, abs_of_nonneg hNR]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hmodel hNR

/-! ## Exact remaining aggregate contract and conditional assembly -/

/-- The load-bearing aggregate upper-sieve estimate, stated as an explicit
finite proposition.  The first quantity is exactly the paper's real-cutoff
rough-count mean over `16 ≤ r < N`; the second is `N` times the exact
forward-difference model for `log log (r/(2 log r))` over the same endpoints.

This proposition is not globally assumed.  A future upper
fundamental-sieve proof must construct it and pass it to the assembly theorem.
Its linear allowance also contains the summable discretization error between
the prime-product density (expanded unconditionally above) and the forward
difference model. -/
def AggregateUpperRoughSieveDiscrepancy : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |upperRoughCountMeanSum N - upperMovingMertensPartialMain N| ≤ C * N

/-- The explicit aggregate contract is exactly the linear-error bridge from
the finite upper rough-count mean to the proved moving-cutoff model. -/
theorem upperResidual_hasLinearError_movingModel_of_aggregateDiscrepancy
    (h : AggregateUpperRoughSieveDiscrepancy) :
    HasLinearError upperResidualPartialSum upperMovingMertensPartialMain := by
  rcases h with ⟨C, hC, N₀, hN⟩
  refine ⟨C, hC, N₀, fun N hN₀ ↦ ?_⟩
  rw [upperResidualPartialSum_eq_upperRoughCountMeanSum]
  exact hN N hN₀

/-- Conditional assembly target for the paper's `prop:upper`.  All finite
identities, cutoff normalizations, Mertens expansions, and model/main-term
comparisons are proved in this module; the sole argument is the named
aggregate upper-sieve discrepancy. -/
theorem upperMean_of_aggregateUpperRoughSieveDiscrepancy
    (h : AggregateUpperRoughSieveDiscrepancy) :
    HasLinearError upperResidualPartialSum erdosAverageMainTerm :=
  (upperResidual_hasLinearError_movingModel_of_aggregateDiscrepancy h).trans_main
    upperMovingMertensPartialMain_hasLinearError

end

end ErdosAverageCertificates
