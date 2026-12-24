/-
Copyright 2026 Sven Hardy Benson
Released under Apache 2.0.
Finite telescoping certificate for the limiting proper-reciprocal charging ledger.
-/
module
public import Mathlib
@[expose] public noncomputable section
namespace SvyableDepthTariff
open Finset

def limitingPotential (r : ℝ) : ℝ := r * (2 - Real.log r)

def limitingRowCharge (r : ℝ) (p L : ℕ) : ℝ :=
  1/(L:ℝ) + (r/(p:ℝ)) * ∑ d ∈ Finset.Ico p L, 1/(d:ℝ)

private theorem harmonicStep (d : ℕ) (hd : 1 < d) :
    1/(d:ℝ) ≤ Real.log (d:ℝ) - Real.log ((d:ℝ)-1) := by
  have hd1 : 1 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) - 1 := by linarith
  have hd0 : 0 < (d:ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp hd0)
  rw [Real.log_div hp.ne' hd0.ne',
    show ((d:ℝ)-1)/(d:ℝ)-1 = -(1/(d:ℝ)) by field_simp [hd0.ne']; ring] at h
  linarith

private theorem harmonicInterval_le (p L : ℕ) (hp : 1 < p) (hL : p ≤ L) :
    ∑ d ∈ Finset.Ico p L, 1/(d:ℝ) ≤
      Real.log ((L:ℝ)-1) - Real.log ((p:ℝ)-1) := by
  have aux (j : ℕ) :
      ∑ d ∈ Finset.Ico p (p+j), 1/(d:ℝ) ≤
        Real.log (((p+j:ℕ):ℝ)-1) - Real.log ((p:ℝ)-1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs : Finset.Ico p (p+(j+1)) = insert (p+j) (Finset.Ico p (p+j)) := by
        ext d
        simp only [Finset.mem_Ico,Finset.mem_insert]
        omega
      rw [hs,Finset.sum_insert (by simp)]
      have h := harmonicStep (p+j) (by omega)
      have hc : (((p+(j+1):ℕ):ℝ)-1) = ((p+j:ℕ):ℝ) := by push_cast; ring
      rw [hc]
      linarith
  simpa only [Nat.add_sub_of_le hL] using aux (L-p)

private theorem limitingPotential_step (r x : ℝ) (hr : 0 < r)
    (hrx : 0 < r-x) :
    x*(1-Real.log r) ≤ limitingPotential r - limitingPotential (r-x) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hrx)
  rw [Real.log_div hr.ne' hrx.ne'] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hrx.le
  rw [show (r-x)*(r/(r-x)-1) = x by field_simp [hrx.ne']; ring] at h
  unfold limitingPotential
  nlinarith only [h]

/-- The exact limiting row tariff pays a potential difference and a small
prime-weighted correction. -/
theorem limitingRow_le_potential (r : ℝ) (p L : ℕ)
    (hr : 0 < r) (hp : 2 ≤ p) (hL : p ≤ L)
    (hleft : (r/(p:ℝ))*(L:ℝ) ≤ 1)
    (hright : 1 ≤ (r/(p:ℝ))*((L:ℝ)+1)) :
    limitingRowCharge r p L ≤
      limitingPotential r - limitingPotential (r-r/(p:ℝ)) +
        3*(r/(p:ℝ))/(p:ℝ) := by
  let x := r/(p:ℝ)
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hLR : (p:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < (L:ℝ) := hp0.trans_le hLR
  have hL1 : 0 < (L:ℝ)-1 := by linarith
  have hx : 0 < x := div_pos hr hp0
  have hxp : x*p = r := by dsimp [x]; field_simp [hp0.ne']
  have hrx : 0 < r-x := by
    have hxhalf : 2*x ≤ r := by nlinarith only [hxp, mul_le_mul_of_nonneg_left hpR hx.le]
    linarith
  have hfar₁ : 1/(L:ℝ) ≤ x*(1+1/(L:ℝ)) := by
    apply (div_le_iff₀ hL0).mpr
    calc
      1 ≤ x*((L:ℝ)+1) := hright
      _ = x*(1+1/(L:ℝ))*(L:ℝ) := by field_simp [hL0.ne']
  have hfar : 1/(L:ℝ) ≤ x*(1+1/(p:ℝ)) :=
    hfar₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (one_div_le_one_div_of_le hp0 hLR)) hx.le)
  have hLp : (L:ℝ) ≤ (p:ℝ)/r := by
    apply (le_div_iff₀ hr).mpr
    have h := mul_le_mul_of_nonneg_right hleft hp0.le
    calc
      (L:ℝ)*r = (r/(p:ℝ))*(L:ℝ)*(p:ℝ) := by field_simp [hp0.ne']
      _ ≤ (1:ℝ)*p := h
      _ = _ := one_mul _
  have hsum : ∑ d ∈ Finset.Ico p L, 1/(d:ℝ) ≤ -Real.log r + 1/((p:ℝ)-1) := by
    have hH := harmonicInterval_le p L (by omega) hL
    have hmon := Real.log_le_log hL1 (show (L:ℝ)-1 ≤ L by linarith)
    have hlogL := Real.log_le_log hL0 hLp
    rw [Real.log_div hp0.ne' hr.ne'] at hlogL
    have hlogP := Real.log_le_sub_one_of_pos (div_pos hp0 hp1)
    rw [Real.log_div hp0.ne' hp1.ne',
      show (p:ℝ)/((p:ℝ)-1)-1 = 1/((p:ℝ)-1) by field_simp [hp1.ne']; ring] at hlogP
    linarith
  have hfrac : 1/((p:ℝ)-1) ≤ 2/(p:ℝ) := by
    apply (div_le_iff₀ hp1).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp0).mpr
    nlinarith
  have hcost : limitingRowCharge r p L ≤ x*(1-Real.log r)+3*x/(p:ℝ) := by
    unfold limitingRowCharge
    change 1/(L:ℝ) + x*(∑ d ∈ Finset.Ico p L,1/(d:ℝ)) ≤ _
    calc
      _ ≤ x*(1+1/(p:ℝ))+x*(-Real.log r+1/((p:ℝ)-1)) :=
        add_le_add hfar (mul_le_mul_of_nonneg_left hsum hx.le)
      _ ≤ x*(1+1/(p:ℝ))+x*(-Real.log r+2/(p:ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) hx.le)
      _ = _ := by ring
  exact hcost.trans (add_le_add (limitingPotential_step r x hr hrx) le_rfl)

/-- A list of feasible row cutoffs carrying the density left by the previous row. -/
def validLimitingCutoffs (r : ℝ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,L)::ps => p ≤ L ∧ (r/(p:ℝ))*(L:ℝ) ≤ 1 ∧
      1 ≤ (r/(p:ℝ))*((L:ℝ)+1) ∧ validLimitingCutoffs (r-r/(p:ℝ)) ps

def limitingWalk (r : ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (p,L)::ps => limitingRowCharge r p L + limitingWalk (r-r/(p:ℝ)) ps

/-- Sum the potential differences exactly, regardless of the number of rows. -/
theorem limitingWalk_le (Y : ℕ) (hY : 2 ≤ Y) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ps : List (ℕ × ℕ)) (hp : ∀ z ∈ ps, Y ≤ z.1)
    (hv : validLimitingCutoffs r ps) :
    limitingWalk r ps ≤ limitingPotential r + 3*r/(Y:ℝ) := by
  induction ps generalizing r with
  | nil =>
    simp only [limitingWalk]
    have hp0 : 0 ≤ limitingPotential r := by
      unfold limitingPotential
      exact mul_nonneg hr.le (by linarith [Real.log_nonpos hr.le hr1])
    exact add_nonneg hp0 (by positivity)
  | cons z ps ih =>
    obtain ⟨p,L⟩ := z
    have hpY := hp (p,L) (by simp)
    have hp2 := hY.trans hpY
    have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
    have hp0 : 0 < (p:ℝ) := by linarith
    have hY0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
    let x := r/(p:ℝ)
    have hx : 0 < x := div_pos hr hp0
    have hxp : x*p = r := by dsimp [x]; field_simp [hp0.ne']
    have hnext : 0 < r-x := by
      have hxhalf : 2*x ≤ r := by nlinarith only [hxp, mul_le_mul_of_nonneg_left hpR hx.le]
      linarith
    have hrnext : r-x ≤ 1 := by linarith
    change p ≤ L ∧ x*(L:ℝ) ≤ 1 ∧ 1 ≤ x*((L:ℝ)+1) ∧ validLimitingCutoffs (r-x) ps at hv
    have hrow := limitingRow_le_potential r p L hr hp2 hv.1 hv.2.1 hv.2.2.1
    have htail := ih (r-x) hnext hrnext (fun z hz => hp z (by simp [hz])) hv.2.2.2
    have hdiff : 3*x/(p:ℝ) ≤ 3*x/(Y:ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) hY0 (by exact_mod_cast hpY)
    change limitingRowCharge r p L + limitingWalk (r-x) ps ≤ _
    change limitingRowCharge r p L ≤ limitingPotential r - limitingPotential (r-x) + 3*x/(p:ℝ) at hrow
    calc
      _ ≤ (limitingPotential r - limitingPotential (r-x) + 3*x/(p:ℝ)) +
          (limitingPotential (r-x) + 3*(r-x)/(Y:ℝ)) := add_le_add hrow htail
      _ ≤ (limitingPotential r - limitingPotential (r-x) + 3*x/(Y:ℝ)) +
          (limitingPotential (r-x) + 3*(r-x)/(Y:ℝ)) :=
        add_le_add (add_le_add le_rfl hdiff) le_rfl
      _ = _ := by ring

/-- First four optimal cutoffs are 2, 6, 15, 26. Exact rational arithmetic. -/
theorem fourPrimeHead :
    limitingRowCharge 1 2 2 + limitingRowCharge (1/2) 3 6 +
      limitingRowCharge (1/3) 5 15 + limitingRowCharge (4/15) 7 26 =
        (725419242731:ℝ)/702742540500 := by
  norm_num [limitingRowCharge, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- Four rows suffice for a strict bound below two; no numerical log
approximation and no long prime table. This is the limiting ledger, not
yet a finite-N or proper-sum theorem. -/
theorem fourPrimeCertificate (ps : List (ℕ × ℕ)) (hp : ∀ z ∈ ps, 7 ≤ z.1)
    (hv : validLimitingCutoffs (8/35) ps) :
    (725419242731:ℝ)/702742540500 + limitingWalk (8/35) ps < 2 := by
  have htail := limitingWalk_le 7 (by decide) (8/35) (by norm_num) (by norm_num) ps hp hv
  have hlog : -Real.log (8/35:ℝ) ≤ 7/4 := by
    rw [← Real.log_inv]
    calc
      _ ≤ Real.log ((5/4:ℝ)^7) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 7*Real.log (5/4:ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 7/4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5/4:ℝ))]
  unfold limitingPotential at htail
  linarith only [htail,hlog]

end SvyableDepthTariff

#print axioms SvyableDepthTariff.limitingRow_le_potential
#print axioms SvyableDepthTariff.limitingWalk_le
#print axioms SvyableDepthTariff.fourPrimeHead
#print axioms SvyableDepthTariff.fourPrimeCertificate
