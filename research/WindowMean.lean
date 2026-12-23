import research.HeightSpine

open Finset
namespace Erdos460.HeightSpine
open ProblemSpec
open scoped Classical

/-- A deterministic width fixed before testing any mark. -/
noncomputable def width (n u : ℕ) : ℕ :=
  min u ⌊((u:ℝ) * Real.log u) / scale n ^ 2⌋₊

private theorem width_ok (n : ℕ) : Schedule n (width n) := by
  have hl : 0 < scale n := add_pos_of_pos_of_nonneg one_pos (Real.log_natCast_nonneg n)
  constructor
  · intro u v h
    apply min_le_min h
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hu : u = 0
    · subst u
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (Real.log_natCast_nonneg v)
    exact mul_le_mul (by exact_mod_cast h)
      (Real.log_le_log (by positivity) (by exact_mod_cast h))
      (Real.log_natCast_nonneg _) (by positivity)
  intro u _
  refine ⟨min_le_left _ _,?_⟩
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mp
  have h := Real.log_natCast_nonneg u
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

private theorem chunks (f : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (∑ j ∈ range (k*m), f (j/k)) = k * ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _j ∈ range k, f m := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

private theorem uniform {J w : ℕ} (hJ : 0 < J) (hw : 0 < w) (hd : w ∣ J)
    (f : ℕ → ℝ) :
    (∑ j ∈ range J, f (j*w/J)) / J = (∑ i ∈ range w, f i) / w := by
  obtain ⟨k,hk⟩ := hd
  rw [Nat.mul_comm] at hk
  subst J
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right hJ
  simp_rw [Nat.mul_div_mul_right _ _ hw]
  rw [chunks f hk0, Nat.cast_mul]
  field_simp

private noncomputable def chooseShift (n J j u : ℕ) : ℕ := j * (width n u + 1) / J

private theorem sched {n J j : ℕ} (hj : j < J) : Schedule n (chooseShift n J j) := by
  constructor
  · exact fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left j
      (Nat.add_le_add_right ((width_ok n).1 h) 1))
  intro u hu
  have he : chooseShift n J j u ≤ width n u := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < J)).mpr
    rw [Nat.mul_comm (width n u + 1)]
    exact Nat.mul_lt_mul_of_pos_right hj (by omega)
  obtain ⟨hu',hl⟩ := (width_ok n).2 u hu
  exact ⟨he.trans hu',(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (sq_nonneg _)).trans hl⟩

noncomputable def term (n u i : ℕ) : ℝ :=
  if Rough (n-(u+i)) u then 1/(u:ℝ) else 0

/-- Average each age separately, over its entire deterministic interval. -/
noncomputable def meanWeight (n : ℕ) : ℝ :=
  ∑ u ∈ ages n, (∑ i ∈ range (width n u + 1), term n u i) / ((width n u + 1 : ℕ) : ℝ)

private theorem coupled (n : ℕ) :
    let J := (n+1).factorial
    meanWeight n = (∑ j ∈ range J, scanWeight n (chooseShift n J j)) / J := by
  intro J
  have eq (j : ℕ) : scanWeight n (chooseShift n J j) =
      ∑ u ∈ ages n, term n u (j*(width n u+1)/J) := by
    unfold scanWeight observed H
    rw [sum_filter]
    rfl
  simp_rw [eq]
  rw [sum_comm,sum_div]
  unfold meanWeight
  apply sum_congr rfl
  intro u hu
  have hu' := (width_ok n).2 u hu
  have := (mem_filter.mp hu).2
  exact (uniform (Nat.factorial_pos _) (Nat.succ_pos _)
    (Nat.dvd_factorial (Nat.succ_pos _) (by omega : width n u+1 ≤ n+1)) (term n u)).symm

theorem mean_bounds (n : ℕ) :
    meanWeight n ≤ forcedWeight n + 2 ∧ forcedWeight n ≤ meanWeight n + 3 := by
  let J := (n+1).factorial
  have hj : 0 < J := Nat.factorial_pos _
  have hj' : (0:ℝ) < J := by exact_mod_cast hj
  have eq : meanWeight n = (∑ j ∈ range J, scanWeight n (chooseShift n J j)) / J := coupled n
  rw [eq]
  constructor
  · apply (div_le_iff₀ hj').mpr
    calc
      _ ≤ ∑ _j ∈ range J, (forcedWeight n + 2) :=
        sum_le_sum fun j h => (schedule_bounds (sched (mem_range.mp h))).1
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  · apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ hj').mpr
    calc
      _ = ∑ _j ∈ range J, (forcedWeight n - 3) := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun j h =>
        sub_le_iff_le_add.mpr (schedule_bounds (sched (mem_range.mp h))).2

def MeanSupply : Prop := ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < meanWeight n

theorem mean_iff (b : Bool) : RoughDiverges b ↔ MeanSupply := by
  constructor
  · intro hd C
    obtain ⟨N,hN⟩ := hd (C+3)
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨A,hA⟩ := greedy_exists b n
    exact lt_of_add_lt_add_right ((hN n hn A hA).trans_le (mean_bounds n).2)
  · intro hd C
    obtain ⟨N,hN⟩ := hd (C+2)
    exact ⟨N,fun n hn _ _ => lt_of_add_lt_add_right
      ((hN n hn).trans_le (mean_bounds n).1)⟩

theorem mean_both (h : MeanSupply) (b : Bool) : RoughDiverges b ∧ FullDiverges b := by
  have hr := (mean_iff b).mpr h
  exact ⟨hr,full_yes_of_rough_yes b hr⟩

end Erdos460.HeightSpine
#print axioms Erdos460.HeightSpine.mean_bounds
#print axioms Erdos460.HeightSpine.mean_iff
#print axioms Erdos460.HeightSpine.mean_both
