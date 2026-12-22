import PeriodVariance

/-! Fourth-power sieve for distinct expiry times. The CRT split and
covariance argument adapt PeriodVariance.lean, separating the position
from its sieve level. The mean proof follows DensityOne.lean. -/

open Finset Filter Erdos460.DensityOne Erdos460.PeriodVariance
open scoped Topology
namespace Erdos460.Fourth
theorem shift_pair (x y : ℕ) {a b D : ℕ} (hab : a ≤ b) (hbD : b ≤ D) :
    #{r ∈ range (primorial D) | RoughAt a x r ∧ RoughAt b y r} * phiP a =
      #{r ∈ range (primorial D) | RoughAt b y r} * pairP a x y := by
  classical
  set Tail : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE b \ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - y
  set Pair : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - x ∧ ¬ (p : ℤ) ∣ (r : ℤ) - y
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hsplit : ∀ r, RoughAt b y r ↔ RoughAt a y r ∧ Tail r := by
    intro r
    unfold RoughAt
    constructor
    · intro h; exact ⟨fun p hp ↦ h p (hsub hp), fun p hp ↦ h p (mem_sdiff.mp hp).1⟩
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpa : p ∈ Nat.primesLE a
      · exact h1 p hpa
      · exact h2 p (mem_sdiff.mpr ⟨hp, hpa⟩)
  have hpair : ∀ r, RoughAt a x r ∧ RoughAt b y r ↔ Pair r ∧ Tail r := by
    intro r
    rw [hsplit]
    unfold RoughAt
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun p hp ↦ ⟨h1 p hp, h2 p hp⟩, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨fun p hp ↦ (h1 p hp).1, fun p hp ↦ (h1 p hp).2, h3⟩
  have hTail : Function.Periodic Tail (complP a D) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have hpD : p ∈ Nat.primesLE D \ Nat.primesLE a :=
      mem_sdiff.mpr ⟨Nat.primesLE_mono hbD (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
    rw [show complP a D = ∏ p ∈ Nat.primesLE D \ Nat.primesLE a, p from rfl,
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hpD)]
  have hPair : Function.Periodic Pair (primorial a) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp),
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp)]
  have e1 : #{r ∈ range (primorial D) | RoughAt a x r ∧ RoughAt b y r} =
      #{r ∈ range (primorial a) | Pair r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) Pair Tail hPair hTail]
    congr 1
    exact filter_congr fun r _ ↦ hpair r
  have e2 : #{r ∈ range (primorial D) | RoughAt b y r} =
      #{r ∈ range (primorial a) | RoughAt a y r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) (RoughAt a y) Tail (roughAt_periodic a y) hTail]
    congr 1
    exact filter_congr fun r _ ↦ hsplit r
  have hc : #{r ∈ range (primorial a) | Pair r} = pairP a x y := by
    rw [primorial_eq_prod]
    exact card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) x y
  have hA : #{r ∈ range (primorial a) | RoughAt a y r} = phiP a := by
    have := card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) y y
    simp only [and_self, sub_self, dvd_zero, ↓reduceIte] at this
    rw [primorial_eq_prod]
    unfold RoughAt
    rw [this]
    unfold phiP
    exact prod_congr rfl fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  rw [e1, e2, hc, hA]
  ring



noncomputable def hit (a r : ℕ) : ℝ := if RoughAt (a^4) a r then 1 else 0
noncomputable def score (D r : ℕ) : ℝ := ∑ a ∈ Icc 1 D, hit a r / a
theorem sum_hit (a P : ℕ) : ∑ r ∈ range P, hit a r = #{r ∈ range P | RoughAt (a^4) a r} := by
  unfold hit; rw [sum_boole]

theorem sum_hit_mul (a b P : ℕ) : ∑ r ∈ range P, hit a r * hit b r =
    #{r ∈ range P | RoughAt (a^4) a r ∧ RoughAt (b^4) b r} := by
  unfold hit
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  rw [sum_boole]

theorem shift_cast (z a h : ℕ) : (pairP z a (a + h) : ℝ) = pairR z h := by
  unfold pairP pairR
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have h2 := (Nat.mem_primesLE.mp hp).2.two_le
  have hd : (p : ℤ) ∣ (a : ℤ) + (h : ℤ) - (a : ℤ) ↔ p ∣ h := by
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast
  by_cases hph : p ∣ h
  · rw [ite_eq_left (hd.mpr hph), ite_eq_left hph]; push_cast [Nat.cast_sub h2]; ring
  · rw [ite_eq_right (fun hh ↦ hph (hd.mp hh)), ite_eq_right hph]; push_cast [Nat.cast_sub h2]; ring

noncomputable def Cov4 (D a b : ℕ) : ℝ :=
  (∑ r ∈ range (primorial (D^4)), (hit a r / a) * (hit b r / b)) / primorial (D^4) -
    ((∑ r ∈ range (primorial (D^4)), hit a r / a) / primorial (D^4)) *
      ((∑ r ∈ range (primorial (D^4)), hit b r / b) / primorial (D^4))

/-- **Covariance formula.** For `1 ≤ a < b ≤ D`,
`Cov(I_a/a, I_b/b) = (1/(a φ_(a⁴))) · (V_(b⁴) / b) · (pair(a⁴, b - a) - φ_(a⁴)² / (a⁴)#)`. -/
theorem Cov4_eq {D a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbD : b ≤ D) :
    Cov4 D a b = (1 / (a * phiP (a^4))) * (V (b^4) / b) *
      (pairR (a^4) (b - a) - (phiP (a^4) : ℝ) ^ 2 / primorial (a^4)) := by
  have hP : (primorial (D^4) : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos (D^4)).ne'
  have hPa : (primorial (a^4) : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos (a^4)).ne'
  have hPb : (primorial (b^4) : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos (b^4)).ne'
  have hφ : (phiP (a^4) : ℝ) ≠ 0 := by exact_mod_cast (phiP_pos (a^4)).ne'
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have G1a := card_roughAt_mul (Nat.pow_le_pow_left (show a ≤ D by omega) 4) (a : ℤ)
  have G1b := card_roughAt_mul (Nat.pow_le_pow_left hbD 4) (b : ℤ)
  have G2 := shift_pair a b (Nat.pow_le_pow_left hab.le 4) (Nat.pow_le_pow_left hbD 4)
  have hpair := shift_cast (a^4) a (b - a)
  rw [show ((a : ℤ) + ((b - a : ℕ) : ℤ)) = (b : ℤ) by omega] at hpair
  set Na := #{r ∈ range (primorial (D^4)) | RoughAt (a^4) a r}
  set Nb := #{r ∈ range (primorial (D^4)) | RoughAt (b^4) b r}
  set Nab := #{r ∈ range (primorial (D^4)) | RoughAt (a^4) a r ∧ RoughAt (b^4) b r}
  have hA : ∑ r ∈ range (primorial (D^4)), hit a r / a = Na / a := by rw [← sum_div, sum_hit]
  have hB : ∑ r ∈ range (primorial (D^4)), hit b r / b = Nb / b := by rw [← sum_div, sum_hit]
  have hAB : ∑ r ∈ range (primorial (D^4)), (hit a r / a) * (hit b r / b) = Nab / (a * b) := by
    simp_rw [div_mul_div_comm]; rw [← sum_div, sum_hit_mul]
  have G1a' : (Na : ℝ) * primorial (a^4) = primorial (D^4) * phiP (a^4) := by exact_mod_cast G1a
  have G1b' : (Nb : ℝ) * primorial (b^4) = primorial (D^4) * phiP (b^4) := by exact_mod_cast G1b
  have G2' : (Nab : ℝ) * phiP (a^4) = Nb * pairR (a^4) (b - a) := by
    rw [← hpair]; exact_mod_cast G2
  have hNa : (Na : ℝ) = primorial (D^4) * phiP (a^4) / primorial (a^4) := by
    rw [← G1a']; field_simp
  have hNab : (Nab : ℝ) = Nb * pairR (a^4) (b - a) / phiP (a^4) := by
    rw [← G2']; field_simp
  have hVb : V (b^4) = Nb / primorial (D^4) := by
    unfold V; rw [div_eq_div_iff hPb hP]
    linarith [G1b', mul_comm (phiP (b^4) : ℝ) (primorial (D^4) : ℝ)]
  unfold Cov4
  rw [hA, hB, hAB, hNa, hNab, hVb]
  field_simp

theorem Cov4_symm (D a b : ℕ) : Cov4 D a b = Cov4 D b a := by
  unfold Cov4; rw [mul_comm ((∑ r ∈ range (primorial (D^4)), hit a r / a) / primorial (D^4))]
  congr 2; exact sum_congr rfl fun r _ ↦ mul_comm _ _

theorem Cov4_diag_le (D a : ℕ) : Cov4 D a a ≤ ((a : ℝ) ^ 2)⁻¹ := by
  have hP : (0 : ℝ) < primorial (D^4) := by exact_mod_cast primorial_pos (D^4)
  unfold Cov4
  have h1 : ∀ r, (hit a r / a) * (hit a r / a) ≤ ((a : ℝ) ^ 2)⁻¹ := by
    intro r; unfold hit
    split_ifs
    · rw [div_mul_div_comm, one_mul, ← sq, one_div]
    · simp
  have h2 : (∑ r ∈ range (primorial (D^4)), (hit a r / a) * (hit a r / a)) / primorial (D^4) ≤
      ((a : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hP]
    calc _ ≤ ∑ r ∈ range (primorial (D^4)), ((a : ℝ) ^ 2)⁻¹ := sum_le_sum fun r _ ↦ h1 r
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  nlinarith [sq_nonneg ((∑ r ∈ range (primorial (D^4)), hit a r / a) / primorial (D^4))]

/-- **Row sign.** For `1 ≤ a ≤ D`, the covariances of `I_a/a` with all later `I_b/b` sum to
a nonpositive number. -/
theorem fourth_row {D a : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) :
    ∑ b ∈ Icc 1 D with a < b, Cov4 D a b ≤ 0 := by
  have hset : (Icc 1 D).filter (a < ·) = (Ioc 0 (D - a)).map ⟨(a + ·), add_right_injective a⟩ := by
    ext b
    simp only [mem_filter, mem_Icc, Finset.mem_map, mem_Ioc, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨b - a, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨h, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ h ∈ Ioc 0 (D - a), Cov4 D a (a + h) =
      (1 / (a * phiP (a^4))) * ((V ((a + h)^4) / ((a + h : ℕ) : ℝ)) *
        (pairR (a^4) h - (phiP (a^4) : ℝ) ^ 2 / primorial (a^4))) := by
    intro h hh
    have hh' := mem_Ioc.mp hh
    rw [Cov4_eq ha (by omega) (by omega), show a + h - a = h by omega]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply abel_nonpos (fun h ↦ V ((a + h)^4) / ((a + h : ℕ) : ℝ))
    (fun h ↦ pairR (a^4) h - (phiP (a^4) : ℝ) ^ 2 / primorial (a^4))
  · intro h; exact div_nonneg (V_nonneg _) (Nat.cast_nonneg _)
  · intro h
    have hpos : (0 : ℝ) < ((a + h : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + h by omega)
    calc V ((a + (h + 1))^4) / ((a + (h + 1) : ℕ) : ℝ) ≤ V ((a + h)^4) / ((a + (h + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right ((antitone_nat_of_succ_le V_succ_le) (Nat.pow_le_pow_left (by omega) 4)) (Nat.cast_nonneg _)
      _ ≤ V ((a + h)^4) / ((a + h : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (V_nonneg _) hpos (by exact_mod_cast (by omega))
  · intro K _
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, phiP_sq_div]
    have := sum_prod_local_le (Nat.primesLE (a^4)) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) K
    unfold pairR
    linarith

/-- **Theorem A (period form, unconditional).** The variance of the fourth-power score
over one primorial period is at most `2`, for every `D`. -/
theorem variance (D : ℕ) : periodVar (score D) (primorial (D^4)) ≤ 2 := by
  change periodVar (fun r => ∑ a ∈ Icc 1 D, hit a r / a) (primorial (D^4)) ≤ 2
  rw [periodVar_sum_eq (primorial_pos (D^4))]
  rw [sum_sum_symm _ _ (fun a b ↦ by
    have := Cov4_symm D a b; unfold Cov4 at this; exact this)]
  have hdiag : ∑ a ∈ Icc 1 D, Cov4 D a a ≤ 2 := by
    calc ∑ a ∈ Icc 1 D, Cov4 D a a ≤ ∑ a ∈ Icc 1 D, ((a : ℝ) ^ 2)⁻¹ :=
          sum_le_sum fun a _ ↦ Cov4_diag_le D a
      _ ≤ 2 := by
        have := sum_Ioo_inv_sq_le (α := ℝ) 0 (D + 1)
        have e : Ioo 0 (D + 1) = Icc 1 D := by ext; simp; omega
        rw [e] at this; simpa using this
  have hrow : ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D with a < b, Cov4 D a b ≤ 0 :=
    sum_nonpos fun a ha ↦ fourth_row (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  unfold Cov4 at hdiag hrow
  linarith

theorem periodic (D : ℕ) : Function.Periodic (score D) (primorial (D^4)) := by
  intro n
  unfold score hit
  refine sum_congr rfl fun a ha => ?_
  have he : RoughAt (a^4) a (n + primorial (D^4)) ↔ RoughAt (a^4) a n := by
    unfold RoughAt
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    have hpd := Nat.primesLE_mono (Nat.pow_le_pow_left (mem_Icc.mp ha).2 4) hp
    rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ => p) hpd)]
  exact congrArg (fun x : ℝ => x / a) (if_congr he rfl rfl)

theorem mean (D : ℕ) : periodMean (score D) (primorial (D^4)) =
    ∑ a ∈ Icc 1 D, V (a^4) / a := by
  unfold periodMean score
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_div, sum_hit, div_right_comm]
  congr 1
  unfold V
  rw [div_eq_div_iff (by exact_mod_cast (primorial_pos (D^4)).ne')
    (by exact_mod_cast (primorial_pos (a^4)).ne'),mul_comm (phiP (a^4) : ℝ)]
  exact_mod_cast card_roughAt_mul (Nat.pow_le_pow_left (mem_Icc.mp ha).2 4) (a : ℤ)

theorem growing (hm : MertensLower) : Tendsto (fun D => periodMean (score D) (primorial (D^4))) atTop atTop := by
  obtain ⟨c,hc,hM⟩ := hm
  have key : ∀ D : ℕ, (c/4) * ∑ a ∈ range (D+1), 1 / ((a:ℝ)*Real.log a) ≤
      periodMean (score D) (primorial (D^4)) := by
    intro D
    rw [mean, mul_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos D)]
    have hIcc : Icc 1 D = Ico (0+1) (D+1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc]
    simp only [Nat.cast_zero, zero_mul, div_zero, mul_zero, zero_add]
    refine sum_le_sum fun a ha => ?_
    have ha1 := (mem_Ico.mp ha).1
    by_cases h : a = 1
    · subst a
      simpa using V_nonneg 1
    have ha2 : 2 ≤ a := by omega
    have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hlow := hM (a^4) ((show 2 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_left ha2 4))
    rw [totient_primorial_div, _root_.primeFactors_primorial,
      Nat.cast_pow, Real.log_pow] at hlow
    have he : V (a^4) = ∏ p ∈ (a^4).primesLE, (1 - (p:ℝ)⁻¹) := by
      rw [V_eq_prod]
      refine prod_congr rfl fun p hp => ?_
      have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
      field_simp
    rw [he]
    calc
      _ = (c / ((↑(4:ℕ):ℝ)*Real.log a)) / a := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hlow ha'.le
  exact tendsto_atTop_mono key
    ((tendsto_sum_inv_mul_log.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by positivity))

theorem low_score (hm : MertensLower) (C : ℝ) :
    Tendsto (fun N : ℕ => (lowCount (fun n => score (n-2) n) C N : ℝ) / N) atTop (𝓝 0) := by
  apply density_zero_of_periodic_minorants _ score (fun D => primorial (D^4))
    (fun D => D+2) (fun _ => primorial_pos _) periodic _ (growing hm) ⟨2,variance⟩
  intro D n hn
  unfold score
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    have := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨this.1,by omega⟩
  · intro a _ _
    unfold hit
    split <;> positivity

end Erdos460.Fourth

#print axioms Erdos460.Fourth.variance
#print axioms Erdos460.Fourth.growing
#print axioms Erdos460.Fourth.low_score
