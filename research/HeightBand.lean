import research.HeightLower
import research.DeepBlocks

open Finset Erdos460.PeriodVariance Erdos460.DeepBlocks
namespace Erdos460.HeightSieve
open scoped Classical
noncomputable def pay (n a : ℕ) : ℝ := if Rough (n-a) a then 1/(a:ℝ) else 0

theorem pay_nonneg (n a : ℕ) : 0 ≤ pay n a := by
  unfold pay
  split <;> positivity

def point (Z H i : ℕ) := H*primorial Z + primorial Z*i

theorem point_large (Z H i : ℕ) : H ≤ point Z H i :=
  (Nat.le_mul_of_pos_right H (primorial_pos _)).trans (Nat.le_add_right _ _)

theorem off_mean {Z H Y b a : ℕ} (hb : 2 ≤ b) (hH : 2^(6*b^2) ≤ H)
    (hy : Y = 2^b) (hz : Z ≤ Y) (ha : 0 < a) (haY : a < Y)
    (hf : ∀ p ∈ Nat.primesLE Z, ¬p ∣ a) :
    (H:ℝ)*den (Y.primesLE \ Z.primesLE)/2 / Y ≤
      ∑ i ∈ range H, pay (point Z H i) a := by
  let P := primorial Z
  let s := Y.primesLE \ Z.primesLE
  have hbase : a ≤ H*P := by
    have hle : Y ≤ H := by
      rw [hy]; exact (Nat.pow_le_pow_right (by decide) (by nlinarith : b ≤ 6*b^2)).trans hH
    exact (haY.le.trans hle).trans (Nat.le_mul_of_pos_right H (primorial_pos _))
  have hc : ∀ p ∈ s, Nat.Coprime p P := by
    intro p hp
    obtain ⟨hpY,hpZ⟩ := mem_sdiff.mp hp
    have hp' := (Nat.mem_primesLE.mp hpY).2
    exact hp'.coprime_iff_not_dvd.mpr fun h =>
      hpZ (Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_primorial_iff hp').mp h,hp'⟩)
  let S := sift P (H*P-a) H 1 s
  have hcount : (H:ℝ)*den s/2 ≤ S.card := lower (H*P-a) hb hH
    (by rw [← hy]; exact sdiff_subset) hc
  calc
    _ ≤ (S.card:ℝ)/Y := div_le_div_of_nonneg_right hcount (by positivity)
    _ = ∑ _i ∈ S, (1:ℝ)/Y := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ∑ i ∈ S, pay (point Z H i) a := by
      refine sum_le_sum fun i hi => ?_
      have he : point Z H i - a = H*P-a+P*i := by unfold point; change H*P+P*i-a=_; omega
      have hr : Rough (point Z H i-a) a := by
        right
        intro p hp hd
        by_contra! h
        by_cases hZ : p ≤ Z
        · have hpP : p ∣ P := (Nat.Prime.dvd_primorial_iff hp).mpr hZ
          have hv : p ∣ point Z H i := dvd_add (dvd_mul_of_dvd_right hpP H)
            (dvd_mul_of_dvd_left hpP i)
          have hv' := Nat.dvd_sub hv hd
          have hle : a ≤ point Z H i := hbase.trans (Nat.le_add_right _ _)
          rw [Nat.sub_sub_self hle] at hv'
          exact hf p (Nat.mem_primesLE.mpr ⟨hZ,hp⟩) hv'
        · rw [he] at hd
          exact (mem_filter.mp hi).2.2 p (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
            ⟨by omega,hp⟩,fun e => hZ (Nat.mem_primesLE.mp e).1⟩) hd
      rw [pay,ite_eq_left hr]
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast haY.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => pay_nonneg _ _)

def band (b : ℕ) := Ico (2^(b-1)) (2^b)

theorem band_mean {u Z H b : ℕ} (hu : 2 ≤ u) (hz : Z = 2^u) (hb : 6*u^2 < b)
    (hH : 2^(6*b^2) ≤ H) :
    H*V (2^b)/8 ≤ ∑ i ∈ range H, ∑ a ∈ band b, pay (point Z H i) a := by
  let X : ℕ := 2^(b-1)
  let Y : ℕ := 2^b
  have he : Y = X+X := by
    unfold Y X
    rw [← Nat.mul_two,← pow_succ,Nat.sub_add_cancel (by nlinarith : 1 ≤ b)]
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by omega
  have hZ : Z ≤ Y := by rw [hz]; exact Nat.pow_le_pow_right (by decide) (by nlinarith : u ≤ b)
  let S := sift 1 X X 1 Z.primesLE
  have hS : (X:ℝ)*den Z.primesLE/2 ≤ S.card :=
    lower X hu (Nat.pow_le_pow_right (by decide) (by omega : 6*u^2 ≤ b-1))
      (by rw [← hz]) (fun _ _ => Nat.coprime_one_right _)
  let T := S.image (X+·)
  have ht : T ⊆ band b := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have := mem_range.mp (mem_filter.mp hi).1
    change X+i ∈ Ico X Y
    rw [mem_Ico]; omega
  have hc : T.card = S.card := card_image_of_injective _ (add_right_injective X)
  let R := Y.primesLE \ Z.primesLE
  have hv : V Y = den R * den Z.primesLE := by
    rw [V_eq_prod,← prod_sdiff (Nat.primesLE_mono hZ)]; rfl
  have hp := den_pos (s:=R) (fun p h => (Nat.mem_primesLE.mp (sdiff_subset h)).2)
  rw [sum_comm]
  calc
    _ = (X*den Z.primesLE/2) * (H*den R/2/Y) := by
      change H*V Y/8 = _
      have hY : (Y:ℝ) = 2*X := by rw [he,Nat.cast_add]; ring
      rw [hv,hY]
      have hx' : (0:ℝ)<X := by exact_mod_cast hx
      field_simp; norm_num
    _ ≤ T.card * (H*den R/2/Y) := by rw [hc]; exact mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ∑ _a ∈ T, (H:ℝ)*den R/2/Y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ T, ∑ i ∈ range H, pay (point Z H i) a := by
      refine sum_le_sum fun a ha => ?_
      have ha' : X ≤ a ∧ a < Y := mem_Ico.mp (ht ha)
      apply off_mean (b:=b) (by nlinarith) hH rfl hZ (hx.trans_le ha'.1) ha'.2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      simpa only [one_mul] using (mem_filter.mp hi).2.2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sum_nonneg fun _ _ => pay_nonneg _ _)
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.band_mean
