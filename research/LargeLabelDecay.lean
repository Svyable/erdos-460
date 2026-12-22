import research.LargeLabel

open Finset
namespace Erdos460.LargeLabel

private theorem H_eq_harmonic (D : ℕ) : H D = (harmonic D:ℝ) := by
  unfold H
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

/-- Large relative labels, even with unbounded return count and unrestricted
shell reuse, have vanishing capacity on bounded-full subsequences. The
explicit finite statement uses K >= 1 with n <= 2^K and threshold K^3. -/
theorem large_probe_decay {n s D K : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hi : s+D < n) (hK : 1 ≤ K) (height : n ≤ 2^K) :
    SixReturns.mass s (largeProbes n s D (K^3) A) ≤
      (2/(K:ℝ))*(1+weight n A) := by
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have nk : 0 < n := by omega
  have hmono : H (s+D) ≤ H n := by
    unfold H
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      have := mem_Icc.mp ha
      exact mem_Icc.mpr (by omega)
    · intros; positivity
  have hH : H (s+D) ≤ (K:ℝ)+1 := by
    have hlog : Real.log (n:ℝ) ≤ Real.log ((2^K:ℕ):ℝ) :=
      Real.log_le_log (by exact_mod_cast nk) (by exact_mod_cast height)
    push_cast at hlog
    rw [Real.log_pow] at hlog
    have log2 : Real.log 2 ≤ 1 := by
      have l := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
      norm_num at l
      exact l
    have logn := hlog.trans (mul_le_mul_of_nonneg_left log2 kp.le)
    have harmonicH := harmonic_le_one_add_log n
    rw [H_eq_harmonic n] at hmono
    linarith
  have coef : (K:ℝ)*H (s+D)/(↑(K^3 : ℕ):ℝ) ≤ 2/(K:ℝ) := by
    push_cast
    apply (div_le_div_iff₀ (pow_pos kp _) kp).mpr
    have a := mul_le_mul_of_nonneg_left hH (sq_nonneg (K:ℝ))
    have k1 : (1:ℝ) ≤ K := by exact_mod_cast hK
    have b := mul_nonneg (sq_nonneg (K:ℝ)) (sub_nonneg.mpr k1)
    nlinarith
  exact (large_probe_mass G hi (by positivity : 0 < K^3) height).trans
    (mul_le_mul_of_nonneg_right coef (by linarith [ProblemSpec.weight_nonneg n A]))

end Erdos460.LargeLabel
#print axioms Erdos460.LargeLabel.large_probe_decay
