import research.HeightBand
/- The two elementary estimates below are adapted from tail/RoughLevBridge.lean
   (Sven Hardy Benson, MIT). -/
open Finset Erdos460.PeriodVariance Erdos460.DeepBlocks Erdos460.DensityOne
namespace Erdos460.HeightSieve
open scoped Classical

/-- Harmonic block: `M` dyadic doublings contribute at least `M / 2`. -/
theorem harmonic_block (a M : ℕ) (ha : 1 ≤ a) :
    (M : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hB : 1 ≤ 2 ^ M * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : (∑ k ∈ Finset.Ico a (2 ^ M * a), (1 : ℝ) / k) +
        (∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k) =
        ∑ k ∈ Finset.Ico a (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      apply Finset.sum_Ico_consecutive
      · exact Nat.le_mul_of_pos_left a (pow_pos (by norm_num) M)
      · apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
    have hblock : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
      have hcard : (Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a)).card = 2 ^ M * a := by
        rw [Nat.card_Ico]
        have : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
        omega
      have hterm : ∀ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a),
          (1 : ℝ) / (2 * (2 ^ M * a)) ≤ 1 / k := by
        intro k hk
        rw [mem_Ico] at hk
        apply one_div_le_one_div_of_le (by exact_mod_cast (hB.trans hk.1))
        have h : k ≤ 2 * (2 ^ M * a) := by
          have heq : 2 ^ (M + 1) * a = 2 * (2 ^ M * a) := by rw [pow_succ]; ring
          omega
        exact_mod_cast h
      calc (1 : ℝ) / 2 = (2 ^ M * a : ℕ) • ((1 : ℝ) / (2 * (2 ^ M * a))) := by
            rw [nsmul_eq_mul]
            have hpos : ((2 ^ M * a : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show 2 ^ M * a ≠ 0 by omega)
            field_simp
            push_cast
            ring
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ M * a) (2 ^ (M + 1) * a), (1 : ℝ) / k := by
            nth_rewrite 1 [← hcard]
            exact Finset.card_nsmul_le_sum _ _ _ hterm
    have hcast : ((M + 1 : ℕ) : ℝ) / 2 = (M : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    rw [hcast, ← hsplit]
    linarith

/-- `x^2 ≤ 2^x` for `x ≥ 4` (elementary; drives the scale-ratio estimate). -/
theorem sq_le_two_pow {x : ℕ} (hx : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have h1 : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by nlinarith [hx]
    calc (x + 1) ^ 2 ≤ 2 * x ^ 2 := h1
      _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (x + 1) := by rw [pow_succ]; ring


noncomputable def stripMass (n Z U : ℕ) :=
  weight n ((roughSet n).filter fun m => Z < n-m ∧ n-m ≤ U)

theorem gather_strip {Z n U : ℕ} (S : Finset ℕ)
    (hs : ∀ b ∈ S, Z < 2^(b-1) ∧ 2^b ≤ n ∧ 1 ≤ b ∧ 2^b ≤ U) :
    (∑ b ∈ S, ∑ a ∈ band b, pay n a) ≤ stripMass n Z U := by
  have hd : Set.PairwiseDisjoint (S : Set ℕ) band := by
    have one (b c : ℕ) (h : b < c) : Disjoint (band b) (band c) := by
      rw [disjoint_left]
      intro a ha hc
      have h1 := (mem_Ico.mp ha).2
      have h2 := (mem_Ico.mp hc).1
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ c-1)
      omega
    intro b _ c _ h
    rcases lt_or_gt_of_ne h with hl|hl
    · exact one b c hl
    · exact (one c b hl).symm
  let T := (S.biUnion band).filter fun a => Rough (n-a) a
  have ht (a : ℕ) (ha : a ∈ T) : Z < a ∧ a < n ∧ a ≤ U := by
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp (mem_filter.mp ha).1
    exact ⟨(hs b hb).1.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2.trans_le (hs b hb).2.1,
      (mem_Ico.mp h).2.le.trans (hs b hb).2.2.2⟩
  let f := fun a => n-a
  have hi : Set.InjOn f (T : Set ℕ) := by
    intro a ha b hb he
    have := ht a ha
    have := ht b hb
    unfold f at he; omega
  have sub : T.image f ⊆ (roughSet n).filter fun m => Z < n-m ∧ n-m ≤ U := by
    intro m hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    have := ht a ha
    unfold f
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    rw [Nat.sub_sub_self this.2.1.le]
    exact (mem_filter.mp ha).2
  calc
    _ = ∑ a ∈ T, (1:ℝ)/a := by rw [← sum_biUnion hd]; unfold T; rw [sum_filter]; rfl
    _ = weight n (T.image f) := by
      unfold weight
      rw [sum_image hi]
      refine sum_congr rfl fun a ha => ?_
      unfold f; rw [Nat.sub_sub_self (ht a ha).2.1.le]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem gather {Z n : ℕ} (S : Finset ℕ)
    (hs : ∀ b ∈ S, Z < 2^(b-1) ∧ 2^b ≤ n ∧ 1 ≤ b) :
    (∑ b ∈ S, ∑ a ∈ band b, pay n a) ≤ past n Z := by
  refine le_trans (gather_strip (Z:=Z) (U:=n) S ?_) ?_
  · intro b hb
    obtain ⟨h1,h2,h3⟩ := hs b hb
    exact ⟨h1,h2,h3,h2⟩
  · unfold stripMass past weight
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨hm',he,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm',he⟩

theorem scale_fit (M K : ℕ) :
    ∃ u ≥ K, 2 ≤ u ∧ 6*(2^M*(6*u^2+1))^2 ≤ 2^u := by
  let v := K+M+20
  let u := 8*v
  have hv : 4 ≤ v := by unfold v; omega
  have hs := sq_le_two_pow hv
  have hc : 6*u^2+1 ≤ 2^(v+9) := by
    rw [pow_add]
    unfold u
    nlinarith
  refine ⟨u,by unfold u v; omega,by unfold u; omega,?_⟩
  calc
    _ ≤ 2^3*(2^M*2^(v+9))^2 := by exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) 2)
    _ = 2^(3+(M+(v+9))*2) := by rw [pow_add 2 3,pow_mul,pow_add 2 M]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold u v; omega)

/-- A simultaneous lower bound averaged only over the short multiplier range. -/
theorem mean_tail {u Z H M : ℕ} (hu : 2 ≤ u) (hz : Z = 2^u) (hh : H = 2^Z)
    (hfit : 6*(2^M*(6*u^2+1))^2 ≤ Z) {c : ℝ} (hc : 0 < c)
    (hv : ∀ b : ℕ, 1 ≤ b → c / b ≤ V (2^b)) :
    (H:ℝ)*(c/8)*(M/2:ℝ) ≤ ∑ i ∈ range H, past (point Z H i) Z := by
  let L := 6*u^2+1
  let S := Ico L (2^M*L)
  have bounds (b : ℕ) (hb : b ∈ S) : 6*u^2 < b ∧ 6*b^2 ≤ Z := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hb
    exact ⟨h1,(Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2.le 2)).trans hfit⟩
  calc
    _ ≤ (H:ℝ)*(c/8)*(∑ b ∈ S, (1:ℝ)/b) :=
      mul_le_mul_of_nonneg_left (harmonic_block L M (by unfold L; omega)) (by positivity)
    _ ≤ ∑ b ∈ S, ∑ i ∈ range H, ∑ a ∈ band b, pay (point Z H i) a := by
      rw [mul_sum]
      refine sum_le_sum fun b hb => ?_
      obtain ⟨h1,h2⟩ := bounds b hb
      refine le_trans ?_ (band_mean hu hz h1 (H:=H) (by rw [hh]; exact Nat.pow_le_pow_right (by decide) h2))
      have h := mul_le_mul_of_nonneg_left (hv b (by omega)) (Nat.cast_nonneg (α:=ℝ) H)
      convert div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 8) using 1
      ring
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => gather S ?_
      intro b hb
      obtain ⟨h1,h2⟩ := bounds b hb
      refine ⟨?_,?_,by omega⟩
      · have hlt : u+1 < b := by nlinarith
        rw [hz]; exact Nat.pow_lt_pow_right (by decide) (by omega : u < b-1)
      · apply le_trans _ (point_large Z H i)
        rw [hh]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem trap_tail (hm : MertensLower) (K : ℕ) (C : ℝ) :
    ∃ Z ≥ K, ∃ n ≥ K, primorial Z ∣ n ∧ n < 8^(Z+1) ∧ C < past n Z := by
  obtain ⟨c,hc,hM⟩ := hm
  let r := c/Real.log 2
  have hr : 0 < r := div_pos hc (Real.log_pos (by norm_num))
  have hv (b : ℕ) (hb : 1 ≤ b) : r / b ≤ V (2^b) := by
    have h := hM (2^b) ((show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hb))
    rw [totient_primorial_div,_root_.primeFactors_primorial,Nat.cast_pow,Real.log_pow] at h
    rw [V_eq_prod]
    unfold r
    push_cast at h
    refine (show c / Real.log 2 / b ≤ c / ((b:ℝ)*Real.log 2) from le_of_eq (by rw [div_div,mul_comm (Real.log 2)])).trans (h.trans_eq ?_)
    · refine prod_congr rfl fun p hp => ?_
      have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
      field_simp
  obtain ⟨M,hM'⟩ := exists_nat_gt (16*C/r)
  obtain ⟨u,hu,hu2,hfit⟩ := scale_fit M K
  let Z : ℕ := 2^u
  let H : ℕ := 2^Z
  have hZ : K ≤ Z := hu.trans (Nat.lt_two_pow_self.le)
  have hH : Z ≤ H := Nat.lt_two_pow_self.le
  have ht := mean_tail hu2 (Z:=Z) rfl (H:=H) rfl hfit hr hv
  have hp : (0:ℝ)<H := by unfold H; positivity
  have he : ∃ i ∈ range H, C < past (point Z H i) Z := by
    by_contra! e
    have hle := ht.trans (sum_le_sum e)
    rw [sum_const,card_range,nsmul_eq_mul,mul_assoc] at hle
    have := le_of_mul_le_mul_left hle hp
    nlinarith [(div_lt_iff₀ hr).mp hM']
  obtain ⟨i,hi,hc'⟩ := he
  refine ⟨Z,hZ,point Z H i,(hZ.trans hH).trans (point_large _ _ _),
    dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _),?_,hc'⟩
  have hl : H*primorial Z ≤ 8^Z := by
    unfold H
    rw [show (8:ℕ)=2*4 by decide,mul_pow]
    exact Nat.mul_le_mul_left _ (primorial_le_four_pow _)
  have hi' := Nat.mul_le_mul_right (primorial Z) (mem_range.mp hi).le
  unfold point
  rw [mul_comm (primorial Z) i,pow_succ]
  have : 0 < (8:ℕ)^Z := by positivity
  omega

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.trap_tail
