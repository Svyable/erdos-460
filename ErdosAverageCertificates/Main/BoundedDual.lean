module
public import ErdosAverageCertificates.Foundations.Extremal
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic
public import PrimeNumberTheoremAnd.IEANTN.Mertens

@[expose] public section


/-!
# The bounded-cost dual certificate

This file formalizes `lem:bounded-dual`.  The paper's cutoff
`r / (2 * log r)` is kept as a real number: no floor or ceiling is inserted.
The convention `P⁻(1) = ∞` is represented by an explicit disjunct.

The analytic input is not assumed.  A finite Abel summation, combined with
the formalized first theorem of Mertens, proves that the total prime charge
`∑ₚ 1 / (p log p)` converges and is at most `54`.  The exceptional terms cost
at most `16`, giving the explicit paper-facing constant `C₀ = 70`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

/-- Roughness at a real cutoff, with the paper's convention `P⁻(1) = ∞`. -/
def IsRoughReal (m : ℕ) (y : ℝ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- The exact real cutoff in the paper's bounded-dual residual. -/
noncomputable def dualCutoff (r : ℕ) : ℝ :=
  (r : ℝ) / (2 * Real.log r)

/-- The paper's `U(n)`, with `16 ≤ r < n` and the literal real cutoff.

Writing `r = n-a`, the predicate is exactly
`P⁻(n-r) > r/(2 log r)`, including `P⁻(1)=∞`.
-/
noncomputable def upperResidual (n : ℕ) : ℝ := by
  classical
  exact ∑ r ∈ Finset.Ico 16 n,
    if IsRoughReal (n - r) (dualCutoff r) then 1 / (r : ℝ) else 0

/-- The prime charge used by the dual certificate, extended by zero away
from primes. -/
noncomputable def primeLogWeight (p : ℕ) : ℝ :=
  if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0

private noncomputable def mertensWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log p / (p : ℝ) else 0

private noncomputable def invLog (m : ℕ) : ℝ :=
  1 / Real.log m

private noncomputable def invLogSq (m : ℕ) : ℝ :=
  1 / (Real.log m) ^ 2

private theorem log_two_bounds :
    (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)

private theorem log_nat_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log m := by
  exact Real.log_pos (by exact_mod_cast (show 1 < m by omega))

private theorem mertensWeight_nonneg (m : ℕ) : 0 ≤ mertensWeight m := by
  unfold mertensWeight
  split_ifs with hm
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm.one_le)) (by positivity)
  · exact le_rfl

private theorem primeLogWeight_nonneg (m : ℕ) : 0 ≤ primeLogWeight m := by
  unfold primeLogWeight
  split_ifs with hm
  · exact one_div_nonneg.mpr <| mul_nonneg (by positivity)
        (Real.log_nonneg (by exact_mod_cast hm.one_le))
  · exact le_rfl

private theorem primeLogWeight_eq {p : ℕ} (hp : p.Prime) :
    primeLogWeight p = invLogSq p * mertensWeight p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog : Real.log (p : ℝ) ≠ 0 := (log_nat_pos hp.two_le).ne'
  simp only [primeLogWeight, mertensWeight, hp, ↓reduceIte, invLogSq]
  field_simp

private theorem mertensPartial_eq (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), mertensWeight k) =
      ∑ p ∈ Finset.Ioc 0 m with p.Prime, Real.log p / p := by
  classical
  change (∑ k ∈ Finset.range (m + 1),
      if k.Prime then Real.log k / (k : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hpm, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hpm⟩, hp⟩
    exact ⟨by omega, hp⟩

private theorem mertensPartial_nonneg (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (m + 1), mertensWeight k :=
  Finset.sum_nonneg fun k _ ↦ mertensWeight_nonneg k

private theorem mertensPartial_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (m + 1), mertensWeight k) ≤ Real.log m + 6 := by
  rw [mertensPartial_eq]
  have hM := Mertens.sum_log_prime_div_eq_log (x := (m : ℝ)) (by exact_mod_cast hm)
  rw [Nat.floor_natCast] at hM
  have hupper := (abs_le.mp hM).2
  have hlog4 : Real.log 4 ≤ 2 := by
    calc
      Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      _ ≤ 2 := by nlinarith [log_two_bounds.2]
  linarith

private theorem invLogSq_nonneg (m : ℕ) : 0 ≤ invLogSq m := by
  exact one_div_nonneg.mpr (sq_nonneg _)

private theorem invLogSq_antitone_step {m : ℕ} (hm : 2 ≤ m) :
    invLogSq (m + 1) ≤ invLogSq m := by
  have hlogm := log_nat_pos hm
  have hlogs : 0 < Real.log (m + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (log_nat_pos (m := m + 1) (by omega))
  have hlog_le : Real.log m ≤ Real.log (m + 1) := by
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
  unfold invLogSq
  apply one_div_le_one_div_of_le (sq_pos_of_pos hlogm)
  norm_num only [Nat.cast_add, Nat.cast_one] at *
  exact (sq_le_sq₀ hlogm.le hlogs.le).2 hlog_le

private theorem invLogSq_diff_mul_log_le {m : ℕ} (hm : 2 ≤ m) :
    (invLogSq m - invLogSq (m + 1)) * Real.log m ≤
      2 * (invLog m - invLog (m + 1)) := by
  have hLm : 0 < Real.log m := log_nat_pos hm
  have hLs : 0 < Real.log (m + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (log_nat_pos (m := m + 1) (by omega))
  have hle : Real.log m ≤ Real.log (m + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
  unfold invLogSq invLog
  have hLm0 := hLm.ne'
  have hLs0 := hLs.ne'
  norm_num only [Nat.cast_add, Nat.cast_one] at *
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp
  nlinarith

private theorem invLog_two_le_two : invLog 2 ≤ 2 := by
  unfold invLog
  calc
    1 / Real.log 2 ≤ 1 / (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) log_two_bounds.1.le
    _ = 2 := by norm_num

private theorem invLogSq_two_le_four : invLogSq 2 ≤ 4 := by
  unfold invLogSq
  calc
    1 / Real.log 2 ^ 2 ≤ 1 / (1 / 2 : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2)
        log_two_bounds.1.le]
    _ = 4 := by norm_num

private theorem primeLogWeight_sum_Ioc_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Finset.Ioc 1 N, primeLogWeight p ≤ 54 := by
  classical
  let G : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, mertensWeight j
  have hparts := Finset.sum_Ioc_by_parts invLogSq mertensWeight (show 1 < N by omega)
  have hconvert :
      (∑ p ∈ Finset.Ioc 1 N, primeLogWeight p) =
        ∑ p ∈ Finset.Ioc 1 N, invLogSq p * mertensWeight p := by
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hprime : p.Prime
    · exact primeLogWeight_eq hprime
    · simp [primeLogWeight, mertensWeight, hprime]
  rw [hconvert]
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  have hG2 : G 2 = 0 := by
    change ∑ p ∈ Finset.range 2, mertensWeight p = 0
    apply Finset.sum_eq_zero
    intro p hp
    have hp_lt : p < 2 := Finset.mem_range.mp hp
    have hnot : ¬p.Prime := by
      interval_cases p <;> decide
    simp [mertensWeight, hnot]
  change invLogSq N * G (N + 1) - invLogSq 2 * G 2 -
      ∑ i ∈ Finset.Ioc 1 (N - 1),
        (invLogSq (i + 1) - invLogSq i) * G (i + 1) ≤ 54
  rw [hG2, mul_zero, sub_zero]
  have hGN0 : 0 ≤ G (N + 1) := by
    exact Finset.sum_nonneg fun k _ ↦ mertensWeight_nonneg k
  have hGN : G (N + 1) ≤ Real.log N + 6 := by
    exact mertensPartial_le N (by omega)
  have hlogN : 0 < Real.log N := log_nat_pos hN
  have hlog2pos : 0 < Real.log (2 : ℕ) := log_nat_pos (by norm_num)
  have hlog2N : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hboundary : invLogSq N * G (N + 1) ≤ 26 := by
    calc
      invLogSq N * G (N + 1) ≤ invLogSq N * (Real.log N + 6) := by
        exact mul_le_mul_of_nonneg_left hGN (invLogSq_nonneg N)
      _ = invLog N + 6 * invLogSq N := by
        unfold invLog invLogSq
        field_simp
      _ ≤ invLog 2 + 6 * invLogSq 2 := by
        have hi1 : invLog N ≤ invLog 2 := by
          unfold invLog
          exact one_div_le_one_div_of_le hlog2pos hlog2N
        have hi2 : invLogSq N ≤ invLogSq 2 := by
          unfold invLogSq
          apply one_div_le_one_div_of_le (sq_pos_of_pos hlog2pos)
          exact (sq_le_sq₀ hlog2pos.le hlogN.le).2 hlog2N
        linarith
      _ ≤ 26 := by linarith [invLog_two_le_two, invLogSq_two_le_four]
  have hinner :
      -∑ i ∈ Finset.Ioc 1 (N - 1),
          (invLogSq (i + 1) - invLogSq i) * G (i + 1) ≤ 28 := by
    have hneg :
        -∑ i ∈ Finset.Ioc 1 (N - 1),
            (invLogSq (i + 1) - invLogSq i) * G (i + 1) =
          ∑ i ∈ Finset.Ioc 1 (N - 1),
            (invLogSq i - invLogSq (i + 1)) * G (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hneg]
    calc
      (∑ i ∈ Finset.Ioc 1 (N - 1),
          (invLogSq i - invLogSq (i + 1)) * G (i + 1)) ≤
          ∑ i ∈ Finset.Ioc 1 (N - 1),
            (2 * (invLog i - invLog (i + 1)) +
              6 * (invLogSq i - invLogSq (i + 1))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiI := Finset.mem_Ioc.mp hi
        have hi2 : 2 ≤ i := by omega
        have hdiff : 0 ≤ invLogSq i - invLogSq (i + 1) :=
          sub_nonneg.mpr (invLogSq_antitone_step hi2)
        have hGi0 : 0 ≤ G (i + 1) := by
          exact Finset.sum_nonneg fun k _ ↦ mertensWeight_nonneg k
        have hGi : G (i + 1) ≤ Real.log i + 6 := mertensPartial_le i (by omega)
        calc
          (invLogSq i - invLogSq (i + 1)) * G (i + 1) ≤
              (invLogSq i - invLogSq (i + 1)) * (Real.log i + 6) := by
                gcongr
          _ = (invLogSq i - invLogSq (i + 1)) * Real.log i +
              6 * (invLogSq i - invLogSq (i + 1)) := by ring
          _ ≤ _ := by
            linarith [invLogSq_diff_mul_log_le hi2]
      _ = 2 * (invLog 2 - invLog N) +
          6 * (invLogSq 2 - invLogSq N) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have htel1 :
            ∑ i ∈ Finset.Ioc 1 (N - 1), (invLog i - invLog (i + 1)) =
              invLog 2 - invLog N := by
          have hset : Finset.Ioc 1 (N - 1) = Finset.Ico 2 N := by
            ext i
            simp only [Finset.mem_Ioc, Finset.mem_Ico]
            omega
          rw [hset]
          calc
            (∑ i ∈ Finset.Ico 2 N, (invLog i - invLog (i + 1))) =
                -(∑ i ∈ Finset.Ico 2 N, (invLog (i + 1) - invLog i)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            _ = -(invLog N - invLog 2) := by
              rw [Finset.sum_Ico_sub (f := invLog) (show 2 ≤ N by omega)]
            _ = invLog 2 - invLog N := by ring
        have htel2 :
            ∑ i ∈ Finset.Ioc 1 (N - 1), (invLogSq i - invLogSq (i + 1)) =
              invLogSq 2 - invLogSq N := by
          have hset : Finset.Ioc 1 (N - 1) = Finset.Ico 2 N := by
            ext i
            simp only [Finset.mem_Ioc, Finset.mem_Ico]
            omega
          rw [hset]
          calc
            (∑ i ∈ Finset.Ico 2 N, (invLogSq i - invLogSq (i + 1))) =
                -(∑ i ∈ Finset.Ico 2 N, (invLogSq (i + 1) - invLogSq i)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
            _ = -(invLogSq N - invLogSq 2) := by
              rw [Finset.sum_Ico_sub (f := invLogSq) (show 2 ≤ N by omega)]
            _ = invLogSq 2 - invLogSq N := by ring
        rw [htel1, htel2]
      _ ≤ 28 := by
        have hiN : 0 ≤ invLog N := one_div_nonneg.mpr hlogN.le
        have hiNsq : 0 ≤ invLogSq N := invLogSq_nonneg N
        linarith [invLog_two_le_two, invLogSq_two_le_four]
  linarith

/-- Every initial interval of prime charges has total cost at most `54`. -/
theorem primeLogWeight_sum_range_le (N : ℕ) :
    ∑ p ∈ Finset.range N, primeLogWeight p ≤ 54 := by
  by_cases hN : N ≤ 2
  · have hz : ∑ p ∈ Finset.range N, primeLogWeight p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp_lt : p < 2 := (Finset.mem_range.mp hp).trans_le hN
      have hnot : ¬p.Prime := by
        interval_cases p <;> decide
      simp [primeLogWeight, hnot]
    rw [hz]
    norm_num
  · have htop : 2 ≤ N - 1 := by omega
    calc
      ∑ p ∈ Finset.range N, primeLogWeight p =
          ∑ p ∈ Finset.Ioc 1 (N - 1), primeLogWeight p := by
        symm
        apply Finset.sum_subset
        · intro p hp
          simp only [Finset.mem_Ioc, Finset.mem_range] at hp ⊢
          omega
        · intro p hpRange hpIoc
          simp only [Finset.mem_range, Finset.mem_Ioc, not_and_or] at hpRange hpIoc
          have hp : p = 0 ∨ p = 1 := by omega
          rcases hp with rfl | rfl <;> norm_num [primeLogWeight, Nat.not_prime_one]
      _ ≤ 54 := primeLogWeight_sum_Ioc_le (N - 1) htop

/-- The series `∑ₚ 1/(p log p)` converges, proved from a finite uniform
bound rather than postulated as an analytic axiom. -/
theorem summable_primeLogWeight : Summable primeLogWeight := by
  exact summable_of_sum_range_le primeLogWeight_nonneg primeLogWeight_sum_range_le

/-- An explicit uniform bound for every finite selection of prime charges. -/
theorem finite_primeLogWeight_le_54 (s : Finset ℕ) :
    ∑ p ∈ s, primeLogWeight p ≤ 54 := by
  calc
    ∑ p ∈ s, primeLogWeight p ≤ ∑' p : ℕ, primeLogWeight p :=
      summable_primeLogWeight.sum_le_tsum s (fun p _ ↦ primeLogWeight_nonneg p)
    _ ≤ 54 := by
      exact Real.tsum_le_of_sum_range_le primeLogWeight_nonneg primeLogWeight_sum_range_le

/-- The two bounded exceptional classes: `a=1`, and distance below `16`. -/
noncomputable def dualExceptional (n a : ℕ) : ℝ :=
  (if a = 1 then 1 else 0) + (if n - a < 16 then 1 else 0)

/-- A total version of the residual summand.  Outside `[16,n)` it is zero. -/
noncomputable def dualResidualTerm (n r : ℕ) : ℝ := by
  classical
  exact if r ∈ Finset.Ico 16 n then
    if IsRoughReal (n - r) (dualCutoff r) then 1 / (r : ℝ) else 0
  else 0

private theorem dualExceptional_nonneg (n a : ℕ) : 0 ≤ dualExceptional n a := by
  unfold dualExceptional
  positivity

private theorem dualResidualTerm_nonneg (n r : ℕ) : 0 ≤ dualResidualTerm n r := by
  classical
  unfold dualResidualTerm
  split_ifs
  · positivity
  · exact le_rfl
  · exact le_rfl

/-- The paper's elementary small-prime estimate. -/
theorem reciprocal_le_primeLogWeight_of_le_cutoff {r p : ℕ}
    (hr : 16 ≤ r) (hp : p.Prime) (hpcut : (p : ℝ) ≤ dualCutoff r) :
    1 / (r : ℝ) ≤ primeLogWeight p := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hlogr : 0 < Real.log r := log_nat_pos (by omega)
  have hlogp : 0 < Real.log p := log_nat_pos hp.two_le
  have htwoLog : 1 ≤ 2 * Real.log r := by
    have hlog2r : Real.log 2 ≤ Real.log r :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ r by omega))
    nlinarith [log_two_bounds.1]
  have hcut_le_r : dualCutoff r ≤ (r : ℝ) := by
    unfold dualCutoff
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log r)]
    nlinarith
  have hpr : (p : ℝ) ≤ r := hpcut.trans hcut_le_r
  have hlog_le : Real.log p ≤ Real.log r :=
    Real.log_le_log (by exact_mod_cast hp.pos) hpr
  have hprod : (p : ℝ) * Real.log p ≤ r := by
    calc
      (p : ℝ) * Real.log p ≤ p * Real.log r := by
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ dualCutoff r * Real.log r := by
        exact mul_le_mul_of_nonneg_right hpcut hlogr.le
      _ = (r : ℝ) / 2 := by
        unfold dualCutoff
        field_simp
      _ ≤ r := by linarith
  simp only [primeLogWeight, hp, ↓reduceIte]
  exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hp.pos) hlogp) hprod

private theorem minFac_injective_on_admissible {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : Set.InjOn Nat.minFac A := by
  intro a ha b hb hab
  by_cases ha1 : a = 1
  · subst a
    have hminb : b.minFac = 1 := by simpa using hab.symm
    exact (Nat.minFac_eq_one_iff.mp hminb).symm
  by_cases hb1 : b = 1
  · subst b
    have hmina : a.minFac = 1 := by simpa using hab
    exact Nat.minFac_eq_one_iff.mp hmina
  by_contra hne
  have hcoprime : Nat.Coprime a b := hA.2 ha hb hne
  have hp : a.minFac.Prime := Nat.minFac_prime ha1
  have hnot : ¬Nat.Coprime a b := by
    apply Nat.Prime.not_coprime_iff_dvd.mpr
    refine ⟨a.minFac, hp, Nat.minFac_dvd a, ?_⟩
    rw [hab]
    exact Nat.minFac_dvd b
  exact hnot hcoprime

private theorem shifted_sub_injective {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) : Set.InjOn (n - ·) A := by
  intro a ha b hb hab
  have ha_lt := (Finset.mem_Ico.mp (hA ha)).2
  have hb_lt := (Finset.mem_Ico.mp (hA hb)).2
  have ha_eq : n - (n - a) = a := Nat.sub_sub_self ha_lt.le
  have hb_eq : n - (n - b) = b := Nat.sub_sub_self hb_lt.le
  calc
    a = n - (n - a) := ha_eq.symm
    _ = n - (n - b) := congrArg (n - ·) hab
    _ = b := hb_eq

private theorem exceptional_sum_le_sixteen {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    ∑ a ∈ A, dualExceptional n a ≤ 16 := by
  classical
  have hone : (∑ a ∈ A, if a = 1 then (1 : ℝ) else 0) ≤ 1 := by
    simp only [Finset.sum_boole]
    norm_cast
    have hsub : A.filter (· = 1) ⊆ {1} := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      simp only [Finset.mem_singleton]
      exact ha'.2
    exact (Finset.card_le_card hsub).trans (by simp)
  let S := A.filter fun a ↦ n - a < 16
  have hinj : Set.InjOn (n - ·) S :=
    (shifted_sub_injective hA).mono (Finset.filter_subset _ _)
  have himage : S.image (n - ·) ⊆ Finset.Ico 1 16 := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    have haS := Finset.mem_filter.mp ha
    have ha_bounds := Finset.mem_Ico.mp (hA haS.1)
    exact Finset.mem_Ico.mpr ⟨by omega, haS.2⟩
  have hcard : S.card ≤ 15 := by
    calc
      S.card = (S.image (n - ·)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico 1 16).card := Finset.card_le_card himage
      _ = 15 := by simp
  have hshort : (∑ a ∈ A, if n - a < 16 then (1 : ℝ) else 0) ≤ 15 := by
    simp only [Finset.sum_boole]
    exact_mod_cast hcard
  simp only [dualExceptional, Finset.sum_add_distrib]
  linarith

private theorem prime_charge_sum_le_54 {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    ∑ a ∈ A, primeLogWeight a.minFac ≤ 54 := by
  classical
  calc
    ∑ a ∈ A, primeLogWeight a.minFac =
        ∑ p ∈ A.image Nat.minFac, primeLogWeight p := by
      symm
      exact Finset.sum_image (minFac_injective_on_admissible hA)
    _ ≤ 54 := finite_primeLogWeight_le_54 _

private theorem residual_sum_le_upperResidual {n : ℕ} (D : Finset ℕ) :
    ∑ r ∈ D, dualResidualTerm n r ≤ upperResidual n := by
  classical
  unfold dualResidualTerm upperResidual
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r _ _
    split_ifs
    · positivity
    · exact le_rfl

private theorem shifted_residual_sum_le {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico 1 n) :
    ∑ a ∈ A, dualResidualTerm n (n - a) ≤ upperResidual n := by
  classical
  calc
    ∑ a ∈ A, dualResidualTerm n (n - a) =
        ∑ r ∈ A.image (n - ·), dualResidualTerm n r := by
      symm
      exact Finset.sum_image (shifted_sub_injective hA)
    _ ≤ upperResidual n := residual_sum_le_upperResidual _

private theorem dual_pointwise {n a : ℕ} (ha : a ∈ Finset.Ico 1 n) :
    1 / ((n - a : ℕ) : ℝ) ≤
      dualExceptional n a + primeLogWeight a.minFac + dualResidualTerm n (n - a) := by
  classical
  have ha_bounds := Finset.mem_Ico.mp ha
  have hrposNat : 0 < n - a := Nat.sub_pos_of_lt ha_bounds.2
  have hrpos : (0 : ℝ) < (n - a : ℕ) := by exact_mod_cast hrposNat
  have hweight : 1 / ((n - a : ℕ) : ℝ) ≤ 1 := by
    have hden : (1 : ℝ) ≤ (n - a : ℕ) := by exact_mod_cast hrposNat
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
  by_cases hexception : a = 1 ∨ n - a < 16
  · have hexc : 1 ≤ dualExceptional n a := by
      rcases hexception with ha1 | hr16
      · unfold dualExceptional
        rw [if_pos ha1]
        exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
      · unfold dualExceptional
        rw [if_pos hr16]
        exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
    nlinarith [primeLogWeight_nonneg a.minFac,
      dualResidualTerm_nonneg n (n - a)]
  · have ha1 : a ≠ 1 := fun h ↦ hexception (Or.inl h)
    have hr16 : 16 ≤ n - a := by omega
    by_cases hrough : IsRoughReal a (dualCutoff (n - a))
    · have hdistmem : n - a ∈ Finset.Ico 16 n := by
        exact Finset.mem_Ico.mpr ⟨hr16, Nat.sub_lt (by omega) (by omega)⟩
      have hsub : n - (n - a) = a := Nat.sub_sub_self ha_bounds.2.le
      have hres : dualResidualTerm n (n - a) = 1 / ((n - a : ℕ) : ℝ) := by
        simp [dualResidualTerm, hdistmem, hsub, hrough]
      rw [hres]
      nlinarith [dualExceptional_nonneg n a, primeLogWeight_nonneg a.minFac]
    · have hmincut : (a.minFac : ℝ) ≤ dualCutoff (n - a) := by
        apply le_of_not_gt
        intro hgt
        apply hrough
        right
        intro p hp hpa
        have hminp : a.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpa
        exact hgt.trans_le (by exact_mod_cast hminp)
      have hcharge :
          1 / ((n - a : ℕ) : ℝ) ≤ primeLogWeight a.minFac :=
        reciprocal_le_primeLogWeight_of_le_cutoff hr16 (Nat.minFac_prime ha1) hmincut
      nlinarith [dualExceptional_nonneg n a,
        dualResidualTerm_nonneg n (n - a)]

/-- Every admissible set satisfies the bounded dual certificate with the
fully explicit constant `70`. -/
theorem shiftedWeightR_le_seventy_add_upperResidual {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    shiftedWeightR n A ≤ 70 + upperResidual n := by
  calc
    shiftedWeightR n A = ∑ a ∈ A, 1 / ((n - a : ℕ) : ℝ) := rfl
    _ ≤ ∑ a ∈ A,
        (dualExceptional n a + primeLogWeight a.minFac + dualResidualTerm n (n - a)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact dual_pointwise (hA.1 ha)
    _ = (∑ a ∈ A, dualExceptional n a) +
        (∑ a ∈ A, primeLogWeight a.minFac) +
        ∑ a ∈ A, dualResidualTerm n (n - a) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ 16 + 54 + upperResidual n := by
      gcongr
      · exact exceptional_sum_le_sixteen hA.1
      · exact prime_charge_sum_le_54 hA
      · exact shifted_residual_sum_le hA.1
    _ = 70 + upperResidual n := by ring

/-- The explicit absolute constant used in `bounded_dual`. -/
def boundedDualConstant : ℝ := 70

/-- `lem:bounded-dual`, in paper-facing real form.  The hypothesis `n ≥ 3`
is retained exactly, although the finite certificate proved above is valid
for every natural `n`. -/
theorem bounded_dual {n : ℕ} (_hn : 3 ≤ n) :
    extremal n ≤ boundedDualConstant + upperResidual n := by
  obtain ⟨A, hA, hweight⟩ := exists_extremizer n
  change ((extremalQ n : ℚ) : ℝ) ≤ boundedDualConstant + upperResidual n
  rw [← hweight, cast_shiftedWeightQ]
  simpa only [boundedDualConstant] using shiftedWeightR_le_seventy_add_upperResidual hA

end ErdosAverageCertificates
