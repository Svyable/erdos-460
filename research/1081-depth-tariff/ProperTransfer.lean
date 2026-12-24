/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT

The charging optimizer modules are imported verbatim from the exact certified
#345 commit 0d5d59b8996be9868dbafa48156edd162b29dc4b.
-/
module
public import ProperCutoffOptimizer
public import RoughTail
public import LimitingTariff

@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset Filter
open ElementaryCoprime ElementaryTail

/-- The density remaining before the prime p is considered. -/
def primeResidual (p : ℕ) : ℝ :=
  ∏ q ∈ (Finset.Ico 2 p).filter Nat.Prime, (1 - (q:ℝ)⁻¹)

theorem primeResidual_pos (p : ℕ) : 0 < primeResidual p := by
  unfold primeResidual
  apply Finset.prod_pos
  intro q hq
  have h := (Finset.mem_filter.mp hq).2.two_le
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast h
  have hq0 : 0 < (q:ℝ) := by linarith
  have h1 : (q:ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hq0]
    linarith
  linarith

theorem primeResidual_le_one (p : ℕ) : primeResidual p ≤ 1 := by
  classical
  unfold primeResidual
  have aux (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
      (∏ q ∈ S, (1-(q:ℝ)⁻¹)) ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hp := hS a (Finset.mem_insert_self _ _)
      have hqR : (2:ℝ) ≤ a := by exact_mod_cast hp.two_le
      have hq0 : 0 < (a:ℝ) := by linarith
      have h1 : (a:ℝ)⁻¹ < 1 := by rw [inv_lt_one₀ hq0]; linarith
      rw [Finset.prod_insert ha]
      calc
        _ ≤ (1-(a:ℝ)⁻¹)*1 :=
          mul_le_mul_of_nonneg_left (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))) (by linarith)
        _ ≤ 1 := by simpa only [mul_one] using sub_le_self (1:ℝ) (inv_nonneg.mpr hq0.le)
  exact aux _ (fun q hq => (Finset.mem_filter.mp hq).2)

theorem factorial_totient_eq (p : ℕ) (hp : 2 ≤ p) :
    ((p-1).factorial.totient : ℝ) =
      ((p-1).factorial : ℝ) * primeResidual p := by
  let Q := (p-1).factorial
  have hQ : Q ≠ 0 := (Nat.factorial_pos _).ne'
  have hset : Q.primeFactors = (Finset.Ico 2 p).filter Nat.Prime := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero hQ, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hq,hqd⟩
      have hle : q ≤ p-1 := hq.dvd_factorial.mp hqd
      exact ⟨⟨hq.two_le,by omega⟩,hq⟩
    · rintro ⟨⟨_,hqp⟩,hq⟩
      exact ⟨hq,hq.dvd_factorial.mpr (by omega)⟩
  have ht := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  push_cast at ht
  rw [hset] at ht
  exact ht

/-- The finite owner density differs from above by at most one wheel.
Only the upper direction is needed for a limsup bound. -/
theorem ownerCount_le_density_plus_period (N p : ℕ) (hpp : p.Prime) :
    (ownerCount N p : ℝ) ≤ (N : ℝ) * (primeResidual p / (p : ℝ)) +
      ((p-1).factorial.totient : ℝ) := by
  let Q := (p-1).factorial
  have hQ : 0 < Q := Nat.factorial_pos _
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hp : 0 < p := hpp.pos
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  let G := (Finset.Icc 1 (N/p)).filter (fun k => Nat.Coprime k Q)
  have hmaps : ∀ m ∈ ownerRow N p, m/p ∈ G := by
    intro m hm
    obtain ⟨hI,heq⟩ := Finset.mem_filter.mp hm
    have hh := Finset.mem_Icc.mp hI
    have hm0 : 0 < m := by omega
    have hd : p ∣ m := heq ▸ Nat.minFac_dvd m
    have hc : Nat.Coprime m Q := by
      exact coprime_factorial_of_minFac_gt (show p-1 < m.minFac by omega)
    have hdiv : m/p ∣ m := Nat.div_dvd_of_dvd hd
    have hcq : Nat.Coprime (m/p) Q := by
      by_contra h
      obtain ⟨q,hq,hqd,hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqd.trans hdiv,hqQ⟩) hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right hh.2⟩,hcq⟩
    exact Nat.div_pos (Nat.le_of_dvd hm0 hd) hp
  have hinj : Set.InjOn (fun m : ℕ => m/p) (ownerRow N p : Set ℕ) := by
    intro m hm n hn he
    have hm' : m ∈ ownerRow N p := hm
    have hn' : n ∈ ownerRow N p := hn
    have hd : p ∣ m := (Finset.mem_filter.mp hm').2 ▸ Nat.minFac_dvd m
    have hd' : p ∣ n := (Finset.mem_filter.mp hn').2 ▸ Nat.minFac_dvd n
    calc
      m = m/p*p := (Nat.div_mul_cancel hd).symm
      _ = n/p*p := by change m / p = n / p at he; rw [he]
      _ = n := Nat.div_mul_cancel hd'
  have hb : ownerCount N p ≤ G.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hc := coprime_prefix_card_le (Q:=Q) (N:=N/p) hQ
  have hu : (unitsBelow Q).card = Q.totient := by
    simp only [unitsBelow, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  rw [hu] at hc
  have hd := hb.trans hc
  have hfloorNat : (p*Q)*((N/p)/Q) ≤ N := by
    calc
      _ = p*(Q*((N/p)/Q)) := by ring
      _ ≤ p*(N/p) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ N := Nat.mul_div_le _ _
  have hfloor : (((N/p)/Q:ℕ):ℝ) ≤ (N:ℝ)/((p:ℝ)*(Q:ℝ)) := by
    apply (le_div_iff₀ (mul_pos hpr hQr)).mpr
    exact_mod_cast (show ((N/p)/Q)*(p*Q) ≤ N by simpa only [Nat.mul_comm] using hfloorNat)
  have hdR : (ownerCount N p:ℝ) ≤ (Q.totient:ℝ)*((((N/p)/Q:ℕ):ℝ)+1) := by
    exact_mod_cast hd
  have ht : (Q.totient:ℝ) = (Q:ℝ)*primeResidual p := factorial_totient_eq p hpp.two_le
  calc
    _ ≤ (Q.totient:ℝ)*((((N/p)/Q:ℕ):ℝ)+1) := hdR
    _ ≤ (Q.totient:ℝ)*((N:ℝ)/((p:ℝ)*(Q:ℝ))+1) :=
      mul_le_mul_of_nonneg_left (add_le_add hfloor le_rfl) (by positivity)
    _ = _ := by rw [ht]; field_simp [hpr.ne',hQr.ne']

/-- A finite ledger eventual bound is enough to force arbitrarily late
returns, regardless of whether the family is generated greedily. -/
theorem properSum_frequently_le_of_eventual_ledger
    (b : Bool) (C B : ℝ) (hC : 0 ≤ C) (hB : C < B)
    (hledger : ∀ᶠ N : ℕ in atTop, cutoffLedger N (optimalCutoff N) ≤ C) (K : ℕ) :
    ∃ n > K, FCReference.Erdos460.properSum b n ≤ B := by
  classical
  by_contra! hn
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.1 hledger
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((K:ℝ)*B/(B-C)) ((N0:ℝ)+1))
  have hgap : (K:ℝ)*B < (N:ℝ)*(B-C) :=
    (div_lt_iff₀ (sub_pos.mpr hB)).mp ((le_max_left _ _).trans_lt hN)
  have hN0R : (N0:ℝ)+1 < (N:ℝ) := (le_max_right _ _).trans_lt hN
  have hNpos : 0 < N := by
    have : (0:ℝ) < N := by linarith [show (0:ℝ) ≤ N0 by positivity]
    exact_mod_cast this
  have hNN : N0 ≤ N := by exact_mod_cast (show (N0:ℝ) ≤ (N:ℝ) by linarith)
  have hKN : K ≤ N := by
    by_contra! h
    have h' : (N:ℝ) ≤ K := by exact_mod_cast h.le
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ B by linarith)
    nlinarith only [hgap,h'',mul_nonneg (show (0:ℝ) ≤ N by positivity) hC]
  let A := FCReference.Erdos460.translates b
  have hbound := proper_prefix_le_optimized_ledger N hNpos A
    (FCReference.Erdos460.translates_admissible b)
  have hmean : (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n) ≤ (N:ℝ)*C := by
    simp_rw [FCReference.Erdos460.properSum_eq]
    exact hbound.trans (mul_le_mul_of_nonneg_left (hN0 _ hNN) (by positivity))
  have hu : (∑ n ∈ Finset.Ioc K N, FCReference.Erdos460.properSum b n) ≤ (N:ℝ)*C := by
    apply le_trans _ hmean
    simp_rw [FCReference.Erdos460.properSum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ioc K N ⊆ Finset.Icc 1 N from fun n h => by
        have hh := Finset.mem_Ioc.mp h
        exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
      (fun n _ _ => by
        unfold Erdos460.properWeight Erdos460.weight
        exact Finset.sum_nonneg fun _ _ => by positivity)
  have hl : (∑ _n ∈ Finset.Ioc K N, B) ≤
      ∑ n ∈ Finset.Ioc K N, FCReference.Erdos460.properSum b n :=
    Finset.sum_le_sum (fun n h => (hn n (Finset.mem_Ioc.mp h).1).le)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hKN] at hl
  linarith only [hl,hu,hgap]

end Erdos460.CutoffOptimizer

#print axioms Erdos460.CutoffOptimizer.primeResidual_pos
#print axioms Erdos460.CutoffOptimizer.primeResidual_le_one
#print axioms Erdos460.CutoffOptimizer.factorial_totient_eq
#print axioms Erdos460.CutoffOptimizer.ownerCount_le_density_plus_period
#print axioms Erdos460.CutoffOptimizer.properSum_frequently_le_of_eventual_ledger
