/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Finite limiting-density prefix, with the certified four-prime potential.
-/
module
public import ProperTransfer
@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset SvyableDepthTariff

def densityCutoff (p : ℕ) : ℕ := ⌊(p:ℝ)/primeResidual p⌋₊

theorem densityCutoff_spec (p : ℕ) (hp : 2 ≤ p) :
    p ≤ densityCutoff p ∧
      (primeResidual p/(p:ℝ))*(densityCutoff p:ℝ) ≤ 1 ∧
      1 ≤ (primeResidual p/(p:ℝ))*((densityCutoff p:ℝ)+1) := by
  have hr := primeResidual_pos p
  have hpr : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr1 := primeResidual_le_one p
  have hq : 0 ≤ (p:ℝ)/primeResidual p := by positivity
  have hlow : (p:ℝ) ≤ (p:ℝ)/primeResidual p := by
    apply (le_div_iff₀ hr).mpr
    simpa using mul_le_mul_of_nonneg_left hr1 hpr.le
  refine ⟨(Nat.le_floor_iff hq).mpr hlow, ?_, ?_⟩
  · have h := Nat.floor_le hq
    change (densityCutoff p:ℝ) ≤ (p:ℝ)/primeResidual p at h
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ primeResidual p/(p:ℝ) by positivity)
    calc
      _ ≤ (primeResidual p/(p:ℝ))*((p:ℝ)/primeResidual p) := hh
      _ = 1 := by field_simp [hr.ne',hpr.ne']
  · have h := Nat.lt_floor_add_one ((p:ℝ)/primeResidual p)
    change (p:ℝ)/primeResidual p < (densityCutoff p:ℝ)+1 at h
    calc
      1 = (primeResidual p/(p:ℝ))*((p:ℝ)/primeResidual p) := by field_simp [hr.ne',hpr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)

theorem primeResidual_succ (p : ℕ) :
    primeResidual (p+1) =
      if p.Prime then primeResidual p - primeResidual p/(p:ℝ) else primeResidual p := by
  classical
  unfold primeResidual
  by_cases hp : p.Prime
  · rw [if_pos hp]
    have hset : (Finset.Ico 2 (p+1)).filter Nat.Prime =
        insert p ((Finset.Ico 2 p).filter Nat.Prime) := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1,h2⟩,hq⟩
        by_cases h : q=p
        · exact Or.inl h
        · exact Or.inr ⟨⟨h1,by omega⟩,hq⟩
      · rintro (rfl|⟨⟨h1,h2⟩,hq⟩)
        · exact ⟨⟨hp.two_le,by omega⟩,hp⟩
        · exact ⟨⟨h1,by omega⟩,hq⟩
    rw [hset,Finset.prod_insert (by simp)]
    ring
  · rw [if_neg hp]
    congr 1
    ext q
    simp only [Finset.mem_filter,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,hq⟩
      have hne : q≠p := by rintro rfl; exact hp hq
      exact ⟨⟨h1,by omega⟩,hq⟩
    · rintro ⟨⟨h1,h2⟩,hq⟩
      exact ⟨⟨h1,by omega⟩,hq⟩

def limitingPrefix (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime,
    limitingRowCharge (primeResidual p) p (densityCutoff p)

theorem limitingPrefix_succ (n : ℕ) :
    limitingPrefix (n+1) = limitingPrefix n +
      if n.Prime then limitingRowCharge (primeResidual n) n (densityCutoff n) else 0 := by
  classical
  unfold limitingPrefix
  rw [Finset.range_succ]
  by_cases hp : n.Prime
  · rw [if_pos hp,Finset.filter_insert,if_pos hp,Finset.sum_insert (by simp)]
    ring
  · rw [if_neg hp,Finset.filter_insert,if_neg hp,add_zero]

private theorem primeResidual_small :
    primeResidual 2 = 1 ∧ primeResidual 3 = 1/2 ∧
    primeResidual 5 = 1/3 ∧ primeResidual 7 = 4/15 ∧ primeResidual 8 = 8/35 := by
  have h0 : primeResidual 0 = 1 := by norm_num [primeResidual]
  have h1 : primeResidual 1 = 1 := by rw [show (1:ℕ) = 0+1 by decide,primeResidual_succ,h0]; norm_num
  have h2 : primeResidual 2 = 1 := by rw [show (2:ℕ) = 1+1 by decide,primeResidual_succ,h1]; norm_num
  have h3 : primeResidual 3 = 1/2 := by rw [show (3:ℕ) = 2+1 by decide,primeResidual_succ,h2]; norm_num
  have h4 : primeResidual 4 = 1/3 := by rw [show (4:ℕ) = 3+1 by decide,primeResidual_succ,h3]; norm_num
  have h5 : primeResidual 5 = 1/3 := by rw [show (5:ℕ) = 4+1 by decide,primeResidual_succ,h4]; norm_num
  have h6 : primeResidual 6 = 4/15 := by rw [show (6:ℕ) = 5+1 by decide,primeResidual_succ,h5]; norm_num
  have h7 : primeResidual 7 = 4/15 := by rw [show (7:ℕ) = 6+1 by decide,primeResidual_succ,h6]; norm_num
  have h8 : primeResidual 8 = 8/35 := by rw [show (8:ℕ) = 7+1 by decide,primeResidual_succ,h7]; norm_num
  exact ⟨h2,h3,h5,h7,h8⟩

private theorem densityCutoff_small :
    densityCutoff 2 = 2 ∧ densityCutoff 3 = 6 ∧
    densityCutoff 5 = 15 ∧ densityCutoff 7 = 26 := by
  obtain ⟨h2,h3,h5,h7,_⟩ := primeResidual_small
  constructor
  · unfold densityCutoff; rw [h2]; norm_num
  constructor
  · unfold densityCutoff; rw [h3]; norm_num
  constructor
  · unfold densityCutoff; rw [h5]; norm_num
  · unfold densityCutoff; rw [h7]; norm_num

theorem limitingPrefix_eight :
    limitingPrefix 8 = (725419242731:ℝ)/702742540500 := by
  have hs : (Finset.range 8).filter Nat.Prime = {2,3,5,7} := by decide
  obtain ⟨h2,h3,h5,h7,_⟩ := primeResidual_small
  obtain ⟨l2,l3,l5,l7⟩ := densityCutoff_small
  unfold limitingPrefix
  rw [hs]
  simp [Finset.sum_insert,h2,h3,h5,h7,l2,l3,l5,l7]
  linarith only [fourPrimeHead]

/-- Every finite limiting prefix (not just a numerical cutoff) has uniform
slack below 2. This makes the tail smallness threshold independent of N. -/
theorem limitingPrefix_le (n : ℕ) (hn : 8 ≤ n) :
    limitingPrefix n + limitingPotential (primeResidual n) +
      3*primeResidual n/7 ≤ 199/100 := by
  have step (k : ℕ) (hk : 8 ≤ k) :
      limitingPrefix (k+1) + limitingPotential (primeResidual (k+1)) +
        3*primeResidual (k+1)/7 ≤
      limitingPrefix k + limitingPotential (primeResidual k) + 3*primeResidual k/7 := by
    rw [limitingPrefix_succ,primeResidual_succ]
    by_cases hp : k.Prime
    · simp only [if_pos hp]
      let r := primeResidual k
      have hr := primeResidual_pos k
      have hkR : (7:ℝ) ≤ k := by exact_mod_cast (show 7≤k by omega)
      obtain ⟨hL,hleft,hright⟩ := densityCutoff_spec k hp.two_le
      have hrow := limitingRow_le_potential r k (densityCutoff k) hr hp.two_le hL hleft hright
      have hdiv : 3*(r/(k:ℝ))/(k:ℝ) ≤ 3*(r/(k:ℝ))/7 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
      change limitingPrefix k + limitingRowCharge r k (densityCutoff k) +
        limitingPotential (r-r/(k:ℝ)) + 3*(r-r/(k:ℝ))/7 ≤
        limitingPrefix k + limitingPotential r + 3*r/7
      linarith only [hrow,hdiv]
    · simp [hp]
  have hbase : limitingPrefix 8 + limitingPotential (primeResidual 8) +
      3*primeResidual 8/7 ≤ 199/100 := by
    rw [limitingPrefix_eight,primeResidual_small.2.2.2.2]
    have hlog : -Real.log (8/35:ℝ) ≤ 7/4 := by
      rw [←Real.log_inv]
      calc
        _ ≤ Real.log ((5/4:ℝ)^7) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 7*Real.log (5/4:ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 7/4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5/4:ℝ))]
    unfold limitingPotential
    linarith only [hlog]
  have aux (j : ℕ) : limitingPrefix (8+j) + limitingPotential (primeResidual (8+j)) +
      3*primeResidual (8+j)/7 ≤ 199/100 := by
    induction j with
    | zero => simpa using hbase
    | succ j ih => exact (step (8+j) (by omega)).trans ih
  simpa only [Nat.add_sub_of_le hn] using aux (n-8)

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.densityCutoff_spec
#print axioms Erdos460.CutoffOptimizer.primeResidual_succ
#print axioms Erdos460.CutoffOptimizer.limitingPrefix_succ
#print axioms Erdos460.CutoffOptimizer.limitingPrefix_eight
#print axioms Erdos460.CutoffOptimizer.limitingPrefix_le
