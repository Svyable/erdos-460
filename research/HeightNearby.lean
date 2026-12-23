import research.HeightTail
open Finset Erdos460.DensityOne Erdos460.PeriodVariance Erdos460.DeepBlocks
namespace Erdos460.HeightSieve

theorem interval_band {X H b : ℕ} (hb : 2 ≤ b) (hH : 2^(6*b^2) ≤ H) (hx : H ≤ X) :
    H*V (2^b)/4 ≤ ∑ i ∈ range H, ∑ a ∈ band b, pay (X+i) a := by
  let Y : ℕ := 2^b
  have he : Y = 2^(b-1)+2^(b-1) := by
    unfold Y
    rw [← Nat.mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hY : Y ≤ X := (Nat.pow_le_pow_right (by decide : 0<2)
    (by nlinarith : b ≤ 6*b^2)).trans (hH.trans hx)
  have hc : 2*(band b).card = Y := by
    unfold band
    rw [Nat.card_Ico]
    change 2*(Y-2^(b-1)) = Y
    rw [he,Nat.add_sub_cancel,two_mul]
  have hc' : 2*((band b).card:ℝ) = Y := by exact_mod_cast hc
  have hy : (0:ℝ)<Y := by unfold Y; positivity
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ band b, (H:ℝ)*V Y/2/Y := by
      rw [sum_const,nsmul_eq_mul]
      change H*V Y/4 = _
      have hc'' : ((band b).card:ℝ) = Y/2 := by linarith
      rw [hc'']
      field_simp; norm_num
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      have h1 : 2^(b-1) ≤ a ∧ a < Y := mem_Ico.mp ha
      have h0 : 0 < a := (by positivity : 0 < (2:ℕ)^(b-1)).trans_le h1.1
      let S := sift 1 (X-a) H 1 Y.primesLE
      have hcount : (H:ℝ)*V Y/2 ≤ S.card := by
        rw [V_eq_prod]
        exact lower (X-a) hb hH (Subset.refl _) (fun _ _ => Nat.coprime_one_right _)
      calc
        _ ≤ (S.card:ℝ)/Y := div_le_div_of_nonneg_right hcount hy.le
        _ = ∑ _i ∈ S, (1:ℝ)/Y := by rw [sum_const,nsmul_eq_mul,mul_one_div]
        _ ≤ ∑ i ∈ S, pay (X+i) a := by
          refine sum_le_sum fun i hi => ?_
          have hr : Rough (X+i-a) a := by
            right
            intro p hp hd
            by_contra! h
            apply (mem_filter.mp hi).2.2 p (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
            rwa [one_mul,show X-a+i=X+i-a by omega]
          rw [pay,ite_eq_left hr]
          exact one_div_le_one_div_of_le (by exact_mod_cast h0) (by exact_mod_cast h1.2.le)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pay_nonneg _ _)

/-- A bound on runs of small post-log tails. Here k is of order log log X. -/
theorem cutoff_strip {X H k M D : ℕ} {c C : ℝ} (hc : 0 < c)
    (hv : ∀ b : ℕ, 1 ≤ b → c / b ≤ V (2^b)) (hM : 8*C < M*c)
    (hk : 2 ≤ k) (hl : D < 2^(k-1))
    (hH : 2^(6*(2^M*k)^2) ≤ H) (hx : H ≤ X) :
    ∃ i < H, C < stripMass (X+i) D H.sqrt := by
  let S := Ico k (2^M*k)
  have hb (b : ℕ) (h : b ∈ S) : 2 ≤ b ∧ 2^(6*b^2) ≤ H := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp h
    exact ⟨hk.trans h1,(Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2.le 2))).trans hH⟩
  have hm : (H:ℝ)*(c/4)*(M/2:ℝ) ≤ ∑ i ∈ range H, stripMass (X+i) D H.sqrt := by
    calc
      _ ≤ (H:ℝ)*(c/4)*(∑ b ∈ S, (1:ℝ)/b) :=
        mul_le_mul_of_nonneg_left (harmonic_block k M (by omega)) (by positivity)
      _ ≤ ∑ b ∈ S, ∑ i ∈ range H, ∑ a ∈ band b, pay (X+i) a := by
        rw [mul_sum]
        refine sum_le_sum fun b h => ?_
        obtain ⟨h1,h2⟩ := hb b h
        refine le_trans ?_ (interval_band h1 h2 hx)
        have ht := mul_le_mul_of_nonneg_left (hv b (by omega)) (Nat.cast_nonneg (α:=ℝ) H)
        convert div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4) using 1
        ring
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => gather_strip S ?_
        intro b h
        obtain ⟨h1,h2⟩ := hb b h
        have hkb := (mem_Ico.mp h).1
        refine ⟨hl.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)),?_,by omega,?_⟩
        exact (Nat.pow_le_pow_right (by decide) (by nlinarith : b ≤ 6*b^2)).trans
          (h2.trans (hx.trans (Nat.le_add_right _ _)))
        apply Nat.le_sqrt'.mpr
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by decide) (by nlinarith : b*2 ≤ 6*b^2)).trans h2
  have hpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  by_contra! e
  have hle := hm.trans (sum_le_sum (fun i hi => e i (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul,mul_assoc] at hle
  have := le_of_mul_le_mul_left hle (by exact_mod_cast hpos : (0:ℝ)<H)
  nlinarith

/-- A bound on runs of small post-log tails. Here k is of order log log X. -/
theorem cutoff_near {X H k M D : ℕ} {c C : ℝ} (hc : 0 < c)
    (hv : ∀ b : ℕ, 1 ≤ b → c / b ≤ V (2^b)) (hM : 8*C < M*c)
    (hk : 2 ≤ k) (hl : D < 2^(k-1))
    (hH : 2^(6*(2^M*k)^2) ≤ H) (hx : H ≤ X) :
    ∃ i < H, C < past (X+i) D := by
  obtain ⟨i,hi,h⟩ := cutoff_strip hc hv hM hk hl hH hx
  refine ⟨i,hi,h.trans_le ?_⟩
  unfold stripMass past weight
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨hm',he,_⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm',he⟩

/-- A bound on runs of small post-log tails. Here k is of order log log X. -/
theorem nearby {X H k M : ℕ} {c C : ℝ} (hc : 0 < c)
    (hv : ∀ b : ℕ, 1 ≤ b → c / b ≤ V (2^b)) (hM : 8*C < M*c)
    (hk : 2 ≤ k) (hl : Nat.log 2 X < 2^(k-1))
    (hH : 2^(6*(2^M*k)^2) ≤ H) (hx : H ≤ X) :
    ∃ i < H, C < past (X+i) (Nat.log 8 (X+i)) := by
  have hlog (i : ℕ) (hi : i < H) : Nat.log 8 (X+i) ≤ Nat.log 2 X := by
    have ht : X < 2^(Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [show (8:ℕ)=4*2 by decide,mul_pow]
    have he : 2 ≤ (4:ℕ)^(Nat.log 2 X+1) := by
      exact (show 2 ≤ (4:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he)
  obtain ⟨i,hi,h⟩ := cutoff_near hc hv hM hk hl hH hx
  refine ⟨i,hi,h.trans_le ?_⟩
  unfold past weight
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m hm
  obtain ⟨hm',he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm',(hlog i hi).trans_lt he⟩

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.nearby

namespace Erdos460.HeightSieve

private theorem fourth_power {v : ℕ} (hv : 16 ≤ v) : v^4 ≤ 2^v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih =>
    have h : (v+1)*16 ≤ 17*v := by omega
    have ht := Nat.pow_le_pow_left h 4
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ 2 v]
    apply le_of_mul_le_mul_right _ (by decide : 0 < (16:ℕ)^4)
    calc
      _ ≤ 17^4 * v^4 := ht
      _ ≤ (2*16^4) * 2^v := Nat.mul_le_mul (by decide) ih
      _ = _ := by ring

def reach (M X : ℕ) := 2^(6*(2^M*(Nat.log 2 (Nat.log 2 X)+2))^2)

theorem near_all (hm : Erdos460.DensityOne.MertensLower) (C : ℝ) :
    ∃ M K : ℕ, ∀ X ≥ K, reach M X ≤ X ∧
      ∃ i < reach M X, C < past (X+i) (Nat.log 8 (X+i)) := by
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
  obtain ⟨M,hM'⟩ := exists_nat_gt (8*C/r)
  let L : ℕ := 16+24*(2^M)^2
  refine ⟨M,2^(2^L),?_⟩
  intro X hX
  let v := Nat.log 2 (Nat.log 2 X)
  have hlog : 2^L ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hv' : L ≤ v := Nat.le_log_of_pow_le (by decide) hlog
  have hv16 : 16 ≤ v := by unfold L at hv'; omega
  have hrx : reach M X ≤ X := by
    have h0 : 0 < Nat.log 2 X := (by positivity : 0 < (2:ℕ)^L).trans_le hlog
    apply le_trans _ (Nat.pow_log_le_self 2 (show X ≠ 0 from (lt_of_lt_of_le (by positivity) hX).ne'))
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (Nat.pow_log_le_self 2 h0.ne')
    change 6*(2^M*(v+2))^2 ≤ 2^v
    calc
      _ ≤ 6*(2^M*(2*v))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (by omega)) 2)
      _ = (24*(2^M)^2)*v^2 := by ring
      _ ≤ v^2*v^2 := Nat.mul_le_mul_right _ (by unfold L at hv'; nlinarith)
      _ = v^4 := by ring
      _ ≤ _ := fourth_power hv16
  refine ⟨hrx,nearby (k:=v+2) (M:=M) hr hv ((div_lt_iff₀ hr).mp hM') (by omega) ?_ le_rfl hrx⟩
  exact Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 X)
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.near_all
