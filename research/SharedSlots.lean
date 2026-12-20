/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import QuotientPartition
import RoughTail460

open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical

def firstPay (n d : ℕ) : ℝ :=
  if n/d-1 ∈ fiber n d then exactCost n d (n/d-1) else 0

def gap (n d : ℕ) : ℝ := 1/(d : ℝ) - firstPay n d

def firstGap (n : ℕ) : ℝ := ∑ d ∈ Icc 2 n, gap n d

def later (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 2 n, ∑ u ∈ (fiber n d).erase (n/d-1), exactCost n d u

theorem gap_nonneg (n d : ℕ) : 0 ≤ gap n d := by
  unfold gap firstPay
  apply sub_nonneg.mpr
  split
  · rename_i h
    have lt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    have dp : 0 < d := by
      by_contra! he
      rw [show d = 0 by omega,Nat.div_zero] at lt
      omega
    have le : d ≤ n-d*(n/d-1) := by
      have h1 := Nat.mul_div_le n d
      have e : d*(n/d-1)+d = d*(n/d) := by
        rw [← Nat.mul_succ]
        exact congrArg (fun x => d*x) (Nat.sub_add_cancel (by omega : 1 ≤ n/d))
      omega
    exact one_div_le_one_div_of_le (by exact_mod_cast dp) (by exact_mod_cast le)
  · positivity

/-- An odd quotient gives an even first cofactor. Its prefix has
no odd prime factor, in particular it cannot be a multiple of 3. -/
theorem parity_gap {n d t : ℕ} (hd : 3 ∣ d) (he : n/d = 2*t+1) :
    gap n d = 1/(d : ℝ) := by
  have no : n/d-1 ∉ fiber n d := by
    intro hu
    have ord := (mem_filter.mp hu).2
    have bad := ord 3 Nat.prime_three hd 2 Nat.prime_two
      (show 2 ∣ n/d-1 from ⟨t,by omega⟩)
    omega
  simp [gap,firstPay,no]

def rows (n t : ℕ) : Finset ℕ :=
  Ioc (n/(3*(2*t+2))) (n/(3*(2*t+1)))

theorem row_spec {n t i : ℕ} (_ht : 1 ≤ t) (hi : i ∈ rows n t) :
    3*i ∈ Icc 2 n ∧ n/(3*i) = 2*t+1 := by
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  have ip : 0 < i := lt_of_le_of_lt (Nat.zero_le _) lo
  have a := (Nat.le_div_iff_mul_le (by omega : 0 < 3*(2*t+1))).mp up
  have b := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*(2*t+2))).mp lo
  refine ⟨mem_Icc.mpr ⟨by omega,by nlinarith⟩,?_⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*i)).mpr
    nlinarith
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*i)).mpr
    nlinarith

private theorem row_card {n t : ℕ} (big : 6*(2*t+1)*(2*t+2) ≤ n) :
    n ≤ (rows n t).card * (6*(2*t+1)*(2*t+2)) := by
  let a := 3*(2*t+1)
  let b := 3*(2*t+2)
  have le : n/b ≤ n/a := Nat.div_le_div_left (by dsimp [a,b]; omega) (by dsimp [a]; omega)
  have ca : n < (n/a+1)*a := (Nat.div_lt_iff_lt_mul (by dsimp [a]; omega : 0 < a)).mp
    (Nat.lt_succ_self _)
  have cb := Nat.div_mul_le_self n b
  have h1 := Nat.mul_le_mul_right b ca.le
  have h2 := Nat.mul_le_mul_right a cb
  have eq : (rows n t).card + n/b = n/a := by
    unfold rows
    rw [Nat.card_Ioc]
    exact Nat.sub_add_cancel le
  rw [← eq] at h1
  dsimp [a,b] at h1 h2
  nlinarith only [h1,h2,big]

theorem row_gap {n t : ℕ} (ht : 1 ≤ t) (big : 6*(2*t+1)*(2*t+2) ≤ n) :
    1/(12*((t : ℝ)+1)) ≤ ∑ i ∈ rows n t, gap n (3*i) := by
  have np : 0 < n := by nlinarith
  have count : (n : ℝ) ≤ ((rows n t).card : ℝ) * (6*(2*(t : ℝ)+1)*(2*t+2)) := by
    exact_mod_cast row_card big
  calc
    _ ≤ ((rows n t).card : ℝ)*((2*(t : ℝ)+1)/n) := by
      field_simp
      nlinarith only [count]
    _ = ∑ _i ∈ rows n t, ((2*(t : ℝ)+1)/n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h := row_spec ht hi
      rw [parity_gap (dvd_mul_right 3 i) h.2]
      have pos : 0 < 3*i := by have := (mem_Icc.mp h.1).1; omega
      have e := (Nat.le_div_iff_mul_le pos).mp h.2.ge
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast e

/-- Uniform lower bound on unused first-slot capacity, at a common n. -/
theorem firstGap_log {K n : ℕ} (big : 6*(2*K+1)*(2*K+2) ≤ n) :
    (Real.log ((K:ℝ)+2)-1)/12 ≤ firstGap n := by
  let B := (Icc 1 K).sigma (rows n)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun t => 3*t.2
  have spec (t : Σ _ : ℕ, ℕ) (ht : t ∈ B) :
      f t ∈ Icc 2 n ∧ n / f t = 2*t.1+1 :=
    row_spec (mem_Icc.mp (mem_sigma.mp ht).1).1 (mem_sigma.mp ht).2
  have sub : B.image f ⊆ Icc 2 n := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact (spec t ht).1
  have inj : Set.InjOn f (B : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨t,i⟩ ht ⟨s,j⟩ hs eq
    have e := (spec _ ht).2
    rw [eq,(spec _ hs).2] at e
    change 2*s+1 = 2*t+1 at e
    change 3*i = 3*j at eq
    have ts : t = s := by omega
    have ij : i = j := by omega
    subst s
    subst j
    rfl
  have logb := log_add_one_le_harmonic (K+1)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at logb
  have eq : Icc 1 (K+1) = insert 1 (Icc 2 (K+1)) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [eq,sum_insert (by simp)] at logb
  simp only [Rat.cast_inv,Rat.cast_natCast,Nat.cast_one,Nat.cast_add,inv_one] at logb
  have shift : (∑ i ∈ Icc 2 (K+1), (i:ℝ)⁻¹) =
      ∑ t ∈ Icc 1 K, ((t:ℝ)+1)⁻¹ := by
    symm
    refine sum_bij (fun t _ => t+1) ?_ ?_ ?_ ?_
    · intro t ht
      have := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intros
      omega
    · intro i hi
      have := mem_Icc.mp hi
      exact ⟨i-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros
      simp
  rw [shift] at logb
  have bound := sum_le_sum_of_subset_of_nonneg (f := gap n) sub
    (fun i _ _ => gap_nonneg n i)
  rw [sum_image inj] at bound
  unfold B f at bound
  rw [sum_sigma] at bound
  refine le_trans ?_ bound
  calc
    _ ≤ (∑ t ∈ Icc 1 K, ((t:ℝ)+1)⁻¹)/12 := by
      rw [show (K:ℝ)+2 = K+1+1 by ring]
      linarith
    _ = ∑ t ∈ Icc 1 K, 1/(12*((t:ℝ)+1)) := by
      rw [sum_div]
      apply sum_congr rfl
      intros
      rw [one_div,mul_inv_rev,div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      have h := mem_Icc.mp ht
      apply row_gap h.1
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega : 2*t+1 ≤ 2*K+1))
        (by omega : 2*t+2 ≤ 2*K+2)) big

theorem slot_balance {n : ℕ} (hn : 1 ≤ n) :
    forcedWeight n + later n = firstGap n + (1-1/(n:ℝ)) := by
  have dec : debit n = (∑ d ∈ Icc 2 n, firstPay n d) + later n := by
    unfold debit later
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    unfold firstPay
    split
    · rename_i h
      exact (add_sum_erase _ _ h).symm
    · rename_i h
      rw [zero_add,erase_eq_of_notMem h]
  have tot : total n = ∑ i ∈ Ico 1 n, 1/(i:ℝ) := by
    unfold total weight
    refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro i hi j hj e
      have a := mem_Ico.mp hi
      have b := mem_Ico.mp hj
      omega
    · intro i hi
      have := mem_Ico.mp hi
      exact ⟨n-i,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros
      rfl
  have eq : insert n (Ico 1 n) = insert 1 (Icc 2 n) := by
    ext i
    simp only [mem_insert,mem_Ico,mem_Icc]
    omega
  have s := congrArg (fun T : Finset ℕ => ∑ i ∈ T, 1/(i:ℝ)) eq
  change (∑ i ∈ insert n (Ico 1 n), 1/(i:ℝ)) = ∑ i ∈ insert 1 (Icc 2 n), 1/(i:ℝ) at s
  rw [sum_insert (by simp),sum_insert (by simp),Nat.cast_one,div_one] at s
  unfold firstGap gap
  rw [sum_sub_distrib]
  linarith only [balance hn,dec,tot,s]

/-- A bounded exceptional endpoint forces logarithmically growing mass
in the later quotient slots at that same endpoint. -/
theorem forced_recovery {n K : ℕ} {C : ℝ}
    (big : 6*(2*K+1)*(2*K+2) ≤ n) (low : forcedWeight n ≤ C) :
    (Real.log ((K:ℝ)+2)-1)/12 + (1-1/(n:ℝ)) - C ≤ later n := by
  have hn : 1 ≤ n := by nlinarith
  linarith only [slot_balance hn,firstGap_log big,low]

theorem log_control {n : ℕ} (hn : 24 ≤ n) :
    Real.log (n:ℝ) ≤ 24 * firstGap n + (Real.log 24 + 2) := by
  let k := Nat.sqrt (n/24)
  have hk : 0 < k := Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
    (by simpa using hn))
  have lo := (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mp (Nat.sqrt_le (n/24))
  have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mp (Nat.lt_succ_sqrt (n/24))
  change k*k*24 ≤ n at lo
  change n < (k+1)*(k+1)*24 at hi
  let K := k-1
  have e : k = K+1 := by dsimp [K]; omega
  rw [e] at lo hi
  have low := firstGap_log (K := K) (n := n) (by nlinarith)
  have high : (n:ℝ) ≤ 24 * ((K:ℝ)+2)^2 := by
    exact_mod_cast (show n ≤ 24*(K+2)^2 by nlinarith)
  have np : 0 < n := by omega
  have l := Real.log_le_log (by positivity) high
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l
  push_cast at l
  linarith

theorem recovery_bound {n : ℕ} (hn : 2 ≤ n) :
    firstGap n - later n ≤ 1/(n:ℝ) +
      (70 / Real.log 2) * (1 + Real.log (Real.log n / Real.log 2)) := by
  let s := (roughSet n).erase (n-1)
  have ok (m : ℕ) (hm : m ∈ s) : 2 ≤ n-m ∧ n-m < n ∧
      FCReference.Erdos460.Rough n (n-m) := by
    obtain ⟨ne,h⟩ := mem_erase.mp hm
    obtain ⟨mem,r⟩ := mem_filter.mp h
    have a := mem_Ico.mp mem
    refine ⟨by omega,by omega,?_⟩
    rintro ⟨p,hp,le,div⟩
    rw [show n-(n-m) = m by omega] at div
    rcases r with e | r
    · rw [e] at div
      exact hp.ne_one (Nat.eq_one_of_dvd_one div)
    · exact (not_lt_of_ge le) (r p hp div)
  have inj : Set.InjOn (fun m => n-m) (s : Set ℕ) := by
    intro i hi j hj eq
    have a := mem_Ico.mp (mem_filter.mp (mem_erase.mp (show i ∈ s from hi)).2).1
    have b := mem_Ico.mp (mem_filter.mp (mem_erase.mp (show j ∈ s from hj)).2).1
    change n-i = n-j at eq
    omega
  have bd := FCReference.Erdos460.RoughTail.roughTail_le n 2 le_rfl hn
    (s.image (fun m => n-m)) (by
      intro a ha
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
      exact ok m hm)
  rw [sum_image inj] at bd
  simp only [Nat.cast_ofNat] at bd
  have mem : n-1 ∈ roughSet n := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  have dec : forcedWeight n = 1 + ∑ m ∈ s, 1/((n-m : ℕ):ℝ) := by
    unfold forcedWeight weight
    rw [← add_sum_erase _ _ mem,show n-(n-1) = 1 by omega,Nat.cast_one,div_one]
  linarith only [slot_balance (by omega : 1 ≤ n),dec,bd]

open Filter

theorem gap_grows : Tendsto firstGap atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 24, grow.eventually
    (eventually_ge_atTop (24*C + (Real.log 24+2)))] with n hn h
  change 24*C + (Real.log 24+2) ≤ Real.log (n:ℝ) at h
  linarith only [h,log_control hn]

/-- A fixed fractional deficit cannot prove divergence. Later slots
recover asymptotically all of the gap at every endpoint. -/
theorem relative_recovery (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |firstGap n - later n| ≤ ε * firstGap n := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let B := 3360 / (ε * L^2)
  have bp : 0 < B := by unfold B; positivity
  let C := 1 + (70/L)*Real.log B + (ε/48)*(Real.log 24+2)
  filter_upwards [eventually_ge_atTop 24,
    gap_grows.eventually (eventually_ge_atTop (2*(|C|+1)/ε))] with n hn high
  change 2*(|C|+1)/ε ≤ firstGap n at high
  have cap := (div_le_iff₀ he).mp high
  have np : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos np
  have lower : 0 ≤ forcedWeight n := weight_nonneg n _
  have inv : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [slot_balance (by omega : 1 ≤ n),lower,cap,abs_nonneg C,
      (by positivity : 0 ≤ 1/(n:ℝ))]
  · have h := Real.log_le_sub_one_of_pos (show 0 < (Real.log n/L)/B by positivity)
    rw [Real.log_div (by positivity) bp.ne'] at h
    have p := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 70/L)
    have r := recovery_bound (by omega : 2 ≤ n)
    change firstGap n - later n ≤ 1/(n:ℝ) + (70/L)*(1+Real.log (Real.log n/L)) at r
    have eq : (70/L)*((Real.log n/L)/B) = (ε/48)*Real.log n := by
      unfold B
      field_simp
      ring
    have s := mul_le_mul_of_nonneg_left (log_control hn) (by positivity : 0 ≤ ε/48)
    have c := le_abs_self C
    change 1 + (70/L)*Real.log B + (ε/48)*(Real.log 24+2) ≤ |C| at c
    linarith only [p,r,inv,eq,s,c,cap]

/-- Relative recovery is unconditional. The additive remainder is the
exact divergence problem, including the original greedy quantifiers. -/
theorem roughDiverges_iff_additive (b : Bool) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, later n + C < firstGap n := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h (C+1)
    refine ⟨max K 1,?_⟩
    intro n hn
    obtain ⟨A,hA⟩ := greedy_exists b n
    have high : C+1 < forcedWeight n := hK n (by omega) A hA
    linarith only [slot_balance (by omega : 1 ≤ n),high,
      (by positivity : 0 ≤ 1/(n:ℝ))]
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨max K 1,?_⟩
    intro n hn A _
    have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have inv : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
    change C < forcedWeight n
    linarith only [slot_balance (by omega : 1 ≤ n),hK n (by omega),inv]

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.gap_nonneg
#print axioms Erdos460.Quotient.parity_gap
#print axioms Erdos460.Quotient.row_spec
#print axioms Erdos460.Quotient.row_gap
#print axioms Erdos460.Quotient.firstGap_log
#print axioms Erdos460.Quotient.slot_balance
#print axioms Erdos460.Quotient.forced_recovery
#print axioms Erdos460.Quotient.log_control
#print axioms Erdos460.Quotient.recovery_bound
#print axioms Erdos460.Quotient.gap_grows
#print axioms Erdos460.Quotient.relative_recovery
#print axioms Erdos460.Quotient.roughDiverges_iff_additive
