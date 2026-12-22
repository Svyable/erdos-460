import research.WheelChronologyCore
import Oscillation

/-! Arbitrarily large forward ratios can be paid on very delayed labels.
The delay threshold depends only on the chosen ratio and error. -/
open Finset
namespace Erdos460.Chronology

private theorem wheel_ratio {E : Finset ℕ}
    (pr : ∀ p∈E, Nat.Prime p) :
    (((∏ p∈E,p).totient:ℕ):ℝ)/(↑(∏ p∈E,p):ℝ) ≤
      Real.exp (-(∑ p∈E, 1/(p:ℝ))) := by
  let W := ∏ p∈E,p
  have wp : 0<W := prod_pos fun p hp => (pr p hp).pos
  have fac : W.primeFactors = E := Nat.primeFactors_prod pr
  have eq : (W.totient:ℝ) = (W:ℝ)*∏ p∈E,(1-(p:ℝ)⁻¹) := by
    have d := Nat.totient_eq_mul_prod_factors W
    rw [fac] at d
    have t := congrArg (fun x : ℚ => (x:ℝ)) d
    push_cast at t
    exact t
  rw [show (∏ p ∈ E,p)=W by rfl,eq,mul_div_cancel_left₀ _ (by positivity : (W:ℝ)≠0)]
  have t : (∏ p∈E,(1-(p:ℝ)⁻¹)) ≤ ∏ p∈E, Real.exp (-(1/(p:ℝ))) := by
    apply prod_le_prod₀
    · intro p hp
      have h : (1:ℝ) ≤ p := by exact_mod_cast (pr p hp).one_lt.le
      have z := inv_le_one_of_one_le₀ h
      linarith
    · intro p _
      rw [one_div]
      linarith [Real.add_one_le_exp (-((p:ℝ)⁻¹))]
  rw [←Real.exp_sum,sum_neg_distrib] at t
  exact t

theorem uniform_delayed_wheel (T : ℕ) (hT : 18 ≤ T) (ε : ℝ) (he : 0<ε) :
    ∃ B : ℕ, ∀ b q s : ℕ, q.Prime → q≠2 → s≤1 → B*q≤b →
      ∀ P : Finset ℕ,
        (∀ j∈P, 0<j ∧ b+2*q*j≤T*b ∧ (b-s+2*q*j).Prime) →
        (∑ j∈P,(q:ℝ)/((b:ℝ)+2*(q:ℝ)*(j:ℝ))) ≤ ε := by
  classical
  have tp : 0 < (T:ℝ) := by positivity
  obtain ⟨Y,big⟩ := oddPrimeSum_unbounded (Real.log ((T:ℝ)/ε)+1)
  let E := (Icc 3 Y).filter Nat.Prime
  let U := ∏ p∈E,p
  have up : 0<U := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  obtain ⟨B,hB⟩ := exists_nat_gt ((U:ℝ)+2+2*(U:ℝ)/ε)
  have Bu : U+2 ≤ B := by
    have z : 0≤2*(U:ℝ)/ε := by positivity
    exact_mod_cast (show (U:ℝ)+2≤B by linarith)
  have Bε : 2*(U:ℝ)/ε ≤ B := by linarith
  refine ⟨B,?_⟩
  intro b q s hq _q2 hs delay P rows
  have qp : 0<q := hq.pos
  let E' := E.erase q
  let W := ∏ p∈E',p
  have pr : ∀ p∈E', Nat.Prime p := fun p hp => (mem_filter.mp (mem_of_mem_erase hp)).2
  have wp : 0<W := prod_pos fun p hp => (pr p hp).pos
  have wU : W≤U := by
    unfold W U E'
    exact prod_le_prod_of_subset_of_one_le (erase_subset _ _) (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  have bB : B≤b := (Nat.le_mul_of_pos_right _ hq.pos).trans delay
  have bp : 0<b := by omega
  have sb : s≤b := by omega
  have fac : W.primeFactors = E' := Nat.primeFactors_prod pr
  have co : W.Coprime (2*q) := by
    by_contra nc
    obtain ⟨p,hp,pw,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have pp : p∈E' := by rw [←fac]; exact Nat.mem_primeFactors.mpr ⟨hp,pw,wp.ne'⟩
    have ne : p≠q := (mem_erase.mp pp).1
    have lp : 3≤p := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase pp)).1).1
    rcases hp.dvd_mul.mp pq with d | d
    · have := Nat.le_of_dvd (by decide : 0<2) d
      omega
    · exact ne ((hq.dvd_iff_eq hp.ne_one).mp d).symm
  have hsupply : Real.log ((T:ℝ)/ε) < ∑ p∈E', 1/(p:ℝ) := by
    change Real.log ((T:ℝ)/ε)+1 < ∑ p∈E,1/(p:ℝ) at big
    by_cases mem : q∈E
    · have split := sum_erase_add E (fun p : ℕ => 1/(p:ℝ)) mem
      have q1 : (1:ℝ)≤q := by exact_mod_cast hq.one_lt.le
      have u : (1:ℝ)/q≤1 := by simpa [one_div] using inv_le_one_of_one_le₀ q1
      change (∑ p∈E',1/(p:ℝ))+1/(q:ℝ)=_ at split
      linarith
    · unfold E'
      rw [erase_eq_of_notMem mem]
      linarith
  have ratio : (W.totient:ℝ)/(W:ℝ) ≤ ε/(T:ℝ) := by
    have r := wheel_ratio pr
    have ex : Real.exp (-(∑ p∈E',1/(p:ℝ))) ≤ Real.exp (-Real.log ((T:ℝ)/ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have rhs : Real.exp (-Real.log ((T:ℝ)/ε)) = ε/(T:ℝ) := by
      rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
    rw [rhs] at ex
    exact r.trans ex
  let J := (T-1)*b/(2*q)
  have window : 2*q*J≤(T-1)*b := by
    unfold J
    simpa [Nat.mul_comm] using Nat.div_mul_le_self ((T-1)*b) (2*q)
  have jdata : ∀ j∈P, j≤J ∧ W < b-s+2*q*j ∧ (b-s+2*q*j).Prime := by
    intro j hj
    obtain ⟨_jp,win,p⟩ := rows j hj
    have eq : T*b=(T-1)*b+b := by
      calc
        T*b = (T-1+1)*b := by rw [show T-1+1=T by omega]
        _ = _ := by simp [Nat.add_mul]
    rw [eq] at win
    refine ⟨?_,by omega,p⟩
    unfold J
    apply (Nat.le_div_iff_mul_le (by positivity : 0<2*q)).mpr
    have d : 2*q*j≤(T-1)*b := by omega
    simpa [Nat.mul_comm] using d
  have core := finite_wheel_charge P W b s q J T wp bp hq.pos sb co window jdata
  have a : ((W.totient:ℝ)/(W:ℝ))*((T-1:ℕ):ℝ)/2 ≤ ε/2 := by
    have tr : ((T-1:ℕ):ℝ)≤T := by exact_mod_cast Nat.sub_le T 1
    calc
      _ ≤ (ε/(T:ℝ))*((T-1:ℕ):ℝ)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ratio (by positivity)) (by norm_num)
      _ ≤ (ε/(T:ℝ))*(T:ℝ)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left tr (by positivity)) (by norm_num)
      _ = _ := by field_simp
  have bb : (W:ℝ)*(q:ℝ)/(b:ℝ) ≤ ε/2 := by
    have z : 2*(U:ℝ)≤(B:ℝ)*ε := (div_le_iff₀ he).mp Bε
    have wR : (W:ℝ)≤U := by exact_mod_cast wU
    have dR : (B:ℝ)*(q:ℝ)≤b := by exact_mod_cast delay
    apply (div_le_div_iff₀ (by positivity : 0<(b:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
    have z1 := mul_le_mul_of_nonneg_right z (show (0:ℝ)≤q by positivity)
    have z2 := mul_le_mul_of_nonneg_right dR he.le
    have z3 := mul_le_mul_of_nonneg_right wR (show (0:ℝ)≤q by positivity)
    nlinarith
  linarith
end Erdos460.Chronology
#print axioms Erdos460.Chronology.uniform_delayed_wheel
