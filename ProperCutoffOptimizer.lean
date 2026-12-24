/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import ProperMeanTailCap
@[expose] public section

open scoped BigOperators

namespace Erdos460.CutoffOptimizer

/-- Cost for a prime-owner row of normalized mass x with an integer cutoff L. -/
noncomputable def chargeCost (x : ℝ) (p L : ℕ) : ℝ :=
  1 / (L : ℝ) + x * ∑ d ∈ Finset.Ico p L, 1 / (d : ℝ)

/-- The sign of this discrete derivative changes at the reciprocal row density. -/
theorem chargeCost_step (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L) :
    chargeCost x p (L+1) - chargeCost x p L =
      (x - 1 / ((L : ℝ) + 1)) / (L : ℝ) := by
  have hL : 0 < L := hp.trans_le h
  have hs : Finset.Ico p (L+1) = insert L (Finset.Ico p L) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  unfold chargeCost
  rw [hs, Finset.sum_insert (by simp)]
  push_cast
  have hn : (L : ℝ) ≠ 0 := by positivity
  have hn' : (L : ℝ)+1 ≠ 0 := by positivity
  field_simp [hn, hn']
  ring

theorem chargeCost_step_le (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L)
    (hx : x * ((L : ℝ)+1) ≤ 1) :
    chargeCost x p (L+1) ≤ chargeCost x p L := by
  have ht : 0 < (L : ℝ)+1 := by positivity
  have hr : x ≤ 1 / ((L : ℝ)+1) := (le_div_iff₀ ht).2 hx
  have hd := chargeCost_step x hp h
  have hn : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hs : (x - 1/((L : ℝ)+1)) / (L : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hn
  linarith only [hd,hs]

theorem chargeCost_le_step (x : ℝ) {p L : ℕ} (hp : 0 < p) (h : p ≤ L)
    (hx : 1 ≤ x * ((L : ℝ)+1)) :
    chargeCost x p L ≤ chargeCost x p (L+1) := by
  have ht : 0 < (L : ℝ)+1 := by positivity
  have hr : 1 / ((L : ℝ)+1) ≤ x := (div_le_iff₀ ht).2 hx
  have hd := chargeCost_step x hp h
  have hs : 0 ≤ (x - 1/((L : ℝ)+1)) / (L : ℝ) :=
    div_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)
  linarith only [hd,hs]

/-- A local sign change is a global discrete minimum. No analytic tail estimate is needed. -/
theorem chargeCost_minimum (x : ℝ) (hx : 0 ≤ x) {p O : ℕ}
    (hp : 0 < p) (hO : p ≤ O)
    (hleft : x * (O : ℝ) ≤ 1) (hright : 1 ≤ x * ((O : ℝ)+1))
    (L : ℕ) (hL : p ≤ L) :
    chargeCost x p O ≤ chargeCost x p L := by
  by_cases h : O ≤ L
  · have up (d : ℕ) : chargeCost x p O ≤ chargeCost x p (O+d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        apply ih.trans
        have ht : (O : ℝ)+1 ≤ ((O+d : ℕ):ℝ)+1 := by exact_mod_cast (show O+1 ≤ O+d+1 by omega)
        exact chargeCost_le_step x hp (by omega)
          (hright.trans (mul_le_mul_of_nonneg_left ht hx))
    simpa only [Nat.add_sub_of_le h] using up (L-O)
  · have down (d : ℕ) (j : ℕ) (hj : p ≤ j) (he : j+d=O) :
        chargeCost x p O ≤ chargeCost x p j := by
      induction d generalizing j with
      | zero =>
        have hEq : j=O := by omega
        subst j
        exact le_refl _
      | succ d ih =>
        have hl : (j : ℝ)+1 ≤ (O : ℝ) := by exact_mod_cast (show j+1 ≤ O by omega)
        have hh := chargeCost_step_le x hp hj ((mul_le_mul_of_nonneg_left hl hx).trans hleft)
        exact (ih (j+1) (by omega) (by omega)).trans hh
    exact down (O-L) L hL (by omega)

/-- A nonzero finite population c gives the optimal cutoff floor(N/c). -/
theorem finite_cutoff_minimum {p N c : ℕ} (hp : 0 < p) (hc : 0 < c)
    (hN : 0 < N) (hpc : p*c ≤ N) (L : ℕ) (hL : p ≤ L) :
    chargeCost ((c : ℝ)/(N : ℝ)) p (N/c) ≤ chargeCost ((c : ℝ)/(N : ℝ)) p L := by
  have hO : p ≤ N/c := (Nat.le_div_iff_mul_le hc).2 hpc
  have hmul := Nat.div_add_mod N c
  have hmod := Nat.mod_lt N hc
  have h1 : c*(N/c) ≤ N := by omega
  have h2 : N ≤ c*(N/c+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1r : (c : ℝ)*((N/c : ℕ):ℝ) ≤ N := by exact_mod_cast h1
  have h2r : (N : ℝ) ≤ (c : ℝ)*(((N/c : ℕ):ℝ)+1) := by exact_mod_cast h2
  apply chargeCost_minimum _ (div_nonneg (Nat.cast_nonneg _) hNr.le) hp hO _ _ L hL
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hNr).2 (by simpa using h1r)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hNr).2 (by simpa using h2r)

end Erdos460.CutoffOptimizer

#print axioms Erdos460.CutoffOptimizer.chargeCost_step
#print axioms Erdos460.CutoffOptimizer.chargeCost_step_le
#print axioms Erdos460.CutoffOptimizer.chargeCost_le_step
#print axioms Erdos460.CutoffOptimizer.chargeCost_minimum
#print axioms Erdos460.CutoffOptimizer.finite_cutoff_minimum


namespace Erdos460.CutoffOptimizer
open Erdos460 ElementaryCharge

def primesThrough (N : ℕ) : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime

def ownerRow (N p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun m ↦ m.minFac=p)

def ownerCount (N p : ℕ) : ℕ := (ownerRow N p).card

theorem ownerCount_pos {N p : ℕ} (hp : p∈primesThrough N) :
    0 < ownerCount N p := by
  have hi := Finset.mem_filter.mp hp
  apply Finset.card_pos.mpr
  refine ⟨p,Finset.mem_filter.mpr ⟨hi.1,?_⟩⟩
  exact hi.2.minFac_eq

/-- Inject the least-prime owner row into its possible quotients. -/
theorem ownerCount_mul_le {N p : ℕ} (hp : p∈primesThrough N) :
    p*ownerCount N p ≤ N := by
  classical
  have hprime := (Finset.mem_filter.mp hp).2
  have hpos := hprime.pos
  have hdiv (m : ownerRow N p) : p ∣ m.val := by
    have hm := (Finset.mem_filter.mp m.property).2
    have hd : m.val.minFac ∣ m.val := Nat.minFac_dvd _
    simpa only [hm] using hd
  have hquot (m : ownerRow N p) : 1 ≤ m.val / p ∧ m.val / p ≤ N / p := by
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp m.property).1
    have hmpos : 0 < m.val := by omega
    have hd := Nat.le_of_dvd hmpos (hdiv m)
    exact ⟨(Nat.le_div_iff_mul_le hpos).2 (by simpa using hd),Nat.div_le_div_right hm.2⟩
  let q : ownerRow N p → Fin (N/p) := fun m ↦
    ⟨m.val/p-1,by have h := hquot m; omega⟩
  have hi : Function.Injective q := by
    intro m n h
    have he := congrArg Fin.val h
    change m.val/p-1=n.val/p-1 at he
    have hm := (hquot m).1
    have hn := (hquot n).1
    have hq : m.val/p=n.val/p := by omega
    apply Subtype.ext
    calc m.val = m.val/p*p := (Nat.div_mul_cancel (hdiv m)).symm
      _ = n.val / p * p := by rw [hq]
      _ = n.val := Nat.div_mul_cancel (hdiv n)
  have hcard := Fintype.card_le_of_injective q hi
  have hc : ownerCount N p≤N/p := by simpa [ownerCount] using hcard
  have hmul := (Nat.le_div_iff_mul_le hpos).1 hc
  simpa [Nat.mul_comm] using hmul

/-- Group any least-prime-labelled charge by its owner row, without approximating it. -/
theorem owner_group_sum (N : ℕ) (g : ℕ→ℝ) :
    (∑ m∈Finset.Icc 2 N,g m.minFac) =
      ∑ p∈primesThrough N,(ownerCount N p:ℝ)*g p := by
  classical
  calc
    _ = ∑ m∈Finset.Icc 2 N, ∑ p∈primesThrough N,
        if m.minFac=p then g p else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hi := Finset.mem_Icc.mp hm
      have hp : m.minFac∈primesThrough N := by
        have hpm := Nat.minFac_prime (by omega : m≠1)
        have hmpos : 0 < m := by omega
        have hle : m.minFac ≤ m := Nat.le_of_dvd hmpos (Nat.minFac_dvd m)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm.two_le,hle.trans hi.2⟩,hpm⟩
      symm
      rw [Finset.sum_eq_single m.minFac]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · exact fun h ↦ False.elim (h hp)
    _ = ∑ p∈primesThrough N, ∑ m∈Finset.Icc 2 N,
        if m.minFac=p then g p else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [←Finset.sum_filter]
      simp [ownerRow,ownerCount,nsmul_eq_mul]

/-- Outside the active prime rows the cutoff is irrelevant; use 1 to meet positivity. -/
def optimalCutoff (N p : ℕ) : ℕ := max 1 (N/ownerCount N p)

theorem optimalCutoff_eq {N p : ℕ} (hp : p∈primesThrough N) :
    optimalCutoff N p=N/ownerCount N p := by
  have hprime := (Finset.mem_filter.mp hp).2
  have hc := ownerCount_pos hp
  have hl : p≤N/ownerCount N p :=
    (Nat.le_div_iff_mul_le hc).2 (ownerCount_mul_le hp)
  unfold optimalCutoff
  exact max_eq_right (hprime.pos.trans_le hl)

theorem owner_charge_minimum {N p : ℕ} (hp : p∈primesThrough N)
    (L : ℕ) (hL : p≤L) :
    chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (optimalCutoff N p) ≤
      chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p L := by
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  rw [optimalCutoff_eq hp]
  exact finite_cutoff_minimum (by omega) (ownerCount_pos hp) (by omega)
    (ownerCount_mul_le hp) L hL

noncomputable def cutoffLedger (N : ℕ) (L : ℕ→ℕ) : ℝ :=
  ∑ p∈primesThrough N,chargeCost ((ownerCount N p:ℝ)/(N:ℝ)) p (L p)

theorem cutoffLedger_minimum (N : ℕ) (L : ℕ→ℕ)
    (hL : ∀ p∈primesThrough N,p≤L p) :
    cutoffLedger N (optimalCutoff N)≤cutoffLedger N L := by
  unfold cutoffLedger
  exact Finset.sum_le_sum fun p hp ↦ owner_charge_minimum hp (L p) (hL p hp)

/-- The grouping identity recovers exactly the original unnormalized charging objective. -/
theorem cutoffLedger_eq_charge (N : ℕ) (hN : 0<N) (L : ℕ→ℕ) :
    (N:ℝ)*cutoffLedger N L =
      (N:ℝ)*(∑ p∈primesThrough N,1/(L p:ℝ)) +
      ∑ m∈Finset.Icc 2 N, ∑ d∈Finset.Ico m.minFac (L m.minFac),1/(d:ℝ) := by
  have hNr : (N:ℝ)≠0 := by positivity
  rw [owner_group_sum N (fun p ↦ ∑ d∈Finset.Ico p (L p),1/(d:ℝ))]
  unfold cutoffLedger
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold chargeCost
  have hh : (N:ℝ)*((ownerCount N p:ℝ)/(N:ℝ))=(ownerCount N p:ℝ) := by
    field_simp [hNr]
  rw [mul_add,←mul_assoc,hh]

/-- Exact finite optimized majorant for every admissible family; no limiting argument. -/
theorem proper_prefix_le_optimized_ledger (N : ℕ) (hN : 0<N)
    (A : ℕ→Finset ℕ) (hA : ∀ n, Admissible n (A n)) :
    (∑ n∈Finset.Icc 1 N,properWeight n (A n)) ≤
      (N:ℝ)*cutoffLedger N (optimalCutoff N) := by
  rw [cutoffLedger_eq_charge N hN]
  exact proper_prefix_le_charging_budgets N A hA (optimalCutoff N)
    (fun p _ ↦ by unfold optimalCutoff; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

end Erdos460.CutoffOptimizer

#print axioms Erdos460.CutoffOptimizer.ownerCount_pos
#print axioms Erdos460.CutoffOptimizer.ownerCount_mul_le
#print axioms Erdos460.CutoffOptimizer.owner_group_sum
#print axioms Erdos460.CutoffOptimizer.optimalCutoff_eq
#print axioms Erdos460.CutoffOptimizer.owner_charge_minimum
#print axioms Erdos460.CutoffOptimizer.cutoffLedger_minimum
#print axioms Erdos460.CutoffOptimizer.cutoffLedger_eq_charge
#print axioms Erdos460.CutoffOptimizer.proper_prefix_le_optimized_ledger
