module
public import LogCarrier
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open scoped BigOperators ArithmeticFunction
set_option autoImplicit false

namespace Erdos460.LogCarrier.Normalizer

noncomputable def rr (k : ℕ) : ℝ := 1 / (k : ℝ)
noncomputable def harmonic (n : ℕ) : ℝ := ∑ k ∈ Finset.Ico 1 n, rr k
noncomputable def triangle (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (n-i) n, rr i * rr j
noncomputable def squareSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, rr i * rr i
noncomputable def logMass (n : ℕ) : ℝ :=
  ∑ d ∈ carriers n, Λ d / ((n % d : ℕ) : ℝ)

private theorem rr_nonneg (k : ℕ) : 0 ≤ rr k := by
  unfold rr
  positivity

private theorem rr_pos {k : ℕ} (hk : 0 < k) : 0 < rr k := by
  unfold rr
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  positivity

private theorem reflect_sum (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico 1 n, f (n-i)) = ∑ i ∈ Finset.Ico 1 n, f i := by
  have h := Finset.sum_Ico_reflect f 1 (m := n) (n := n) (by omega)
  simpa only [show n+1-n=1 by omega, show n+1-1=n by omega] using h

/-- The diagonal at i+j=n pays exactly twice the harmonic sum divided by n. -/
theorem diagonal_sum (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.Ico 1 n, rr i * rr (n-i)) =
      (harmonic n + harmonic n) * rr n := by
  have hterm (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      rr i * rr (n-i) = (rr i + rr (n-i)) * rr n := by
    obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
    have hiR : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have hjR : ((n-i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n-i ≠ 0 by omega)
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have he : ((n-i : ℕ) : ℝ) + (i : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : i ≤ n)
    unfold rr
    field_simp [hiR, hjR, hnR]
    <;> nlinarith
  calc
    _ = ∑ i ∈ Finset.Ico 1 n, (rr i + rr (n-i)) * rr n :=
      Finset.sum_congr rfl hterm
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, reflect_sum n hn rr]
      rfl

/-- Adding a row and column and deleting the old diagonal leaves only 1/n². -/
theorem triangle_step (n : ℕ) (hn : 0 < n) :
    triangle (n+1) = triangle n + rr n * rr n := by
  have hrow (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      (∑ j ∈ Finset.Ico (n+1-i) (n+1), rr i * rr j) =
      (∑ j ∈ Finset.Ico (n-i) n, rr i * rr j) +
        rr i * rr n - rr i * rr (n-i) := by
    obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
    have hshift : n+1-i = (n-i)+1 := by omega
    rw [hshift, Finset.sum_Ico_succ_top (by omega : (n-i)+1 ≤ n)]
    have hbot := Finset.sum_eq_sum_Ico_succ_bot
      (by omega : n-i < n) (fun j ↦ rr i * rr j)
    linarith
  have hbody :
      (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico (n+1-i) (n+1), rr i * rr j) =
      triangle n + harmonic n * rr n -
        (∑ i ∈ Finset.Ico 1 n, rr i * rr (n-i)) := by
    calc
      _ = ∑ i ∈ Finset.Ico 1 n,
          ((∑ j ∈ Finset.Ico (n-i) n, rr i * rr j) +
            rr i * rr n - rr i * rr (n-i)) := Finset.sum_congr rfl hrow
      _ = _ := by
        unfold triangle harmonic
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hcol :
      (∑ j ∈ Finset.Ico (n+1-n) (n+1), rr n * rr j) =
        rr n * harmonic n + rr n * rr n := by
    rw [show n+1-n=1 by omega,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
    unfold harmonic
    rw [Finset.mul_sum]
  unfold triangle at ⊢
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), hbody,
    hcol, diagonal_sum n hn]
  unfold triangle
  ring

theorem triangle_eq_squareSum (n : ℕ) : triangle n = squareSum n := by
  cases n with
  | zero => simp [triangle, squareSum]
  | succ n =>
    induction n with
    | zero => simp [triangle, squareSum]
    | succ n ih =>
      change triangle (n+1+1) = squareSum (n+1+1)
      rw [triangle_step (n+1) (by omega), ih]
      unfold squareSum
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n+1)]

private theorem rr_succ_le (k : ℕ) (hk : 0 < k) : rr (k+1) ≤ rr k := by
  unfold rr
  apply one_div_le_one_div_of_le
  · exact_mod_cast hk
  · exact_mod_cast Nat.le_succ k

private theorem rr_sub_succ (k : ℕ) (hk : 0 < k) :
    rr k - rr (k+1) = rr k * rr (k+1) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1R : ((k : ℝ)+1) ≠ 0 := by
    have : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity
  unfold rr
  push_cast
  field_simp [hkR, hk1R] <;> ring

private theorem squareSum_succ_le (k : ℕ) (hk : 1 ≤ k) :
    squareSum (k+1) ≤ 2 - rr k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 1 ≤ k
    · have hterm : rr (k+1) * rr (k+1) ≤ rr k - rr (k+1) := by
        rw [rr_sub_succ k (by omega)]
        exact mul_le_mul_of_nonneg_right (rr_succ_le k (by omega)) (rr_nonneg _)
      have hrec := ih hk'
      unfold squareSum at hrec ⊢
      change (∑ i ∈ Finset.Ico 1 (k+1+1), rr i * rr i) ≤ 2 - rr (k+1)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k+1)]
      linarith
    · have he : k = 0 := by omega
      subst k
      unfold squareSum
      change (∑ i ∈ Finset.Ico 1 (1+1), rr i * rr i) ≤ 2 - rr 1
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 1)]
      norm_num [rr]

theorem squareSum_lt_two (n : ℕ) (hn : 2 ≤ n) : squareSum n < 2 := by
  have hs := squareSum_succ_le (n-1) (by omega)
  rw [show n-1+1=n by omega] at hs
  have hp := rr_pos (show 0 < n-1 by omega)
  linarith

private theorem log_step_le (k : ℕ) (hk : 0 < k) :
    Real.log ((k+1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ rr k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1R : 0 < ((k+1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hk1R.ne' hkR.ne']
  have hp : 0 < ((k+1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1R hkR
  calc
    _ ≤ ((k+1 : ℕ) : ℝ) / (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hp
    _ = rr k := by
      unfold rr
      push_cast
      field_simp [hkR.ne'] <;> ring

theorem log_gap_le_harmonic (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log (n : ℝ) - Real.log (m : ℝ) ≤
      ∑ j ∈ Finset.Ico m n, rr j := by
  induction n with
  | zero => omega
  | succ n ih =>
    change Real.log ((n+1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤
      ∑ j ∈ Finset.Ico m (n+1), rr j
    by_cases h : m ≤ n
    · have h1 := ih h
      have h2 := log_step_le n (by omega)
      rw [Finset.sum_Ico_succ_top h]
      linarith
    · have h1 : m = n+1 := by omega
      rw [h1]
      simp

private theorem translated_triangle (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico m n, rr (n-m) * rr j) =
      triangle n := by
  let f : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.Ico (n-i) n, rr i * rr j
  calc
    _ = ∑ m ∈ Finset.Ico 1 n, f (n-m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨_, hmn⟩ := Finset.mem_Ico.mp hm
      have he : n-(n-m)=m := by omega
      dsimp [f]
      rw [he]
    _ = ∑ i ∈ Finset.Ico 1 n, f i := reflect_sum n hn f
    _ = triangle n := rfl

private theorem rough_loss_sum (n : ℕ) :
    Real.log (n : ℝ) * weight n (roughSet n) - logMass n =
      ∑ m ∈ roughSet n, rr (n-m) * (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
  classical
  unfold logMass weight
  rw [carrier_sum_eq_log_weight, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold rr
  ring

theorem log_loss_nonneg (n : ℕ) :
    0 ≤ Real.log (n : ℝ) * weight n (roughSet n) - logMass n := by
  classical
  rw [rough_loss_sum]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  unfold roughSet at hm
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2.le
  exact mul_nonneg (rr_nonneg _) (sub_nonneg.mpr (Real.log_le_log hp hl))

theorem log_loss_le_triangle (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) * weight n (roughSet n) - logMass n ≤ triangle n := by
  classical
  rw [rough_loss_sum]
  have hsub : roughSet n ⊆ Finset.Ico 1 n := by
    intro m hm
    unfold roughSet at hm
    exact (Finset.mem_filter.mp hm).1
  calc
    _ ≤ ∑ m ∈ roughSet n, ∑ j ∈ Finset.Ico m n, rr (n-m) * rr j := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp (hsub hm)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (log_gap_le_harmonic m n hm1 hmn.le) (rr_nonneg _)
    _ ≤ ∑ m ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico m n, rr (n-m) * rr j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ?_
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (rr_nonneg _) (rr_nonneg _)
    _ = triangle n := translated_triangle n hn

/-- Full global normalizer: even the translate 1 is incorporated, with no tail cutoff. -/
theorem global_normalizer (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ weight n (roughSet n) - logMass n / Real.log (n : ℝ) ∧
      weight n (roughSet n) - logMass n / Real.log (n : ℝ) ≤
        squareSum n / Real.log (n : ℝ) ∧
      weight n (roughSet n) - logMass n / Real.log (n : ℝ) < 2 / Real.log (n : ℝ) := by
  have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have he : weight n (roughSet n) - logMass n / Real.log (n : ℝ) =
      (Real.log (n : ℝ) * weight n (roughSet n) - logMass n) / Real.log (n : ℝ) := by
    field_simp [hp.ne'] <;> ring
  rw [he]
  have hbound := log_loss_le_triangle n (by omega)
  rw [triangle_eq_squareSum] at hbound
  have hupper := div_le_div_of_nonneg_right hbound hp.le
  exact ⟨div_nonneg (log_loss_nonneg n) hp.le, hupper,
    lt_of_le_of_lt hupper ((div_lt_div_iff_of_pos_right hp).mpr (squareSum_lt_two n hn))⟩

end Erdos460.LogCarrier.Normalizer

#print axioms Erdos460.LogCarrier.Normalizer.triangle_eq_squareSum
#print axioms Erdos460.LogCarrier.Normalizer.log_gap_le_harmonic
#print axioms Erdos460.LogCarrier.Normalizer.log_loss_le_triangle
#print axioms Erdos460.LogCarrier.Normalizer.global_normalizer
