/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Population certificate for all admissible families. The explicit uniform
mean cap is distinct from the known zero-liminf result for greedy scans.
-/
module
public import ActualBound
@[expose] public noncomputable section
namespace Erdos460.CutoffOptimizer
open scoped BigOperators
open Finset Filter Erdos460

/-- The mean cap is uniform over every admissible selection, even one
that chooses a different family at each endpoint and depends on N. -/
theorem eventual_proper_prefix_two :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ n, Admissible n (A n)) →
      (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ 2*(N:ℝ) := by
  filter_upwards [eventual_ledger_two,Filter.eventually_ge_atTop (1:ℕ)] with N hN hpos A hA
  have h := proper_prefix_le_optimized_ledger N (by omega) A hA
  calc
    _ ≤ (N:ℝ)*cutoffLedger N (optimalCutoff N) := h
    _ ≤ (N:ℝ)*2 := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := mul_comm _ _

def badEndpoints (N : ℕ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A)

def goodEndpoints (N : ℕ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∀ A : Finset ℕ, Admissible n A → properWeight n A ≤ T)

private def witnessFamily (T : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact if h : ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A
    then Classical.choose h else ∅

private theorem witnessFamily_admissible (T : ℝ) (n : ℕ) :
    Admissible n (witnessFamily T n) := by
  classical
  unfold witnessFamily
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · simp [Admissible]

private theorem witnessFamily_gt (T : ℝ) (n : ℕ)
    (h : ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A) :
    T < properWeight n (witnessFamily T n) := by
  classical
  unfold witnessFamily
  split
  · rename_i h'
    exact (Classical.choose_spec h').2
  · rename_i h'
    exact (h' h).elim

/-- One price is paid for each endpoint, not once for each convention.
The finite witness selection avoids any measurable or maximum API. -/
theorem eventual_badEndpoints_cost :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℝ,
      T*((badEndpoints N T).card:ℝ) ≤ 2*(N:ℝ) := by
  classical
  filter_upwards [eventual_proper_prefix_two] with N hN T
  let A := witnessFamily T
  have hmean := hN A (witnessFamily_admissible T)
  calc
    _ = ∑ _n ∈ badEndpoints N T, T := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ n ∈ badEndpoints N T, properWeight n (A n) := by
      apply Finset.sum_le_sum
      intro n hn
      exact (witnessFamily_gt T n (Finset.mem_filter.mp hn).2).le
    _ ≤ ∑ n ∈ Finset.Icc 1 N, properWeight n (A n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro n _ _
        unfold properWeight weight
        exact Finset.sum_nonneg fun _ _ => by positivity
    _ ≤ _ := hmean

theorem good_add_bad_card (N : ℕ) (T : ℝ) :
    (goodEndpoints N T).card + (badEndpoints N T).card = N := by
  classical
  have hgood : goodEndpoints N T =
      (Finset.Icc 1 N).filter (fun n => ¬∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A) := by
    ext n
    simp only [goodEndpoints,Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro h ⟨A,hA,hlt⟩
      exact (not_lt_of_ge (h A hA)) hlt
    · intro h A hA
      exact le_of_not_gt (fun hlt => h ⟨A,hA,hlt⟩)
  rw [hgood]
  unfold badEndpoints
  have hu :
      (Finset.Icc 1 N).filter (fun n => ¬∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A) ∪
      (Finset.Icc 1 N).filter (fun n => ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A) =
      Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hd : Disjoint
      ((Finset.Icc 1 N).filter (fun n => ¬∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A))
      ((Finset.Icc 1 N).filter (fun n => ∃ A : Finset ℕ, Admissible n A ∧ T < properWeight n A)) := by
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [←Finset.card_union_of_disjoint hd,hu,Nat.card_Icc]
  omega

/-- For all sufficiently large prefixes, at least half the endpoints
have weight ≤4 for EVERY admissible family. -/
theorem eventual_goodEndpoints_four :
    ∀ᶠ N : ℕ in atTop, N ≤ 2*(goodEndpoints N 4).card := by
  filter_upwards [eventual_badEndpoints_cost] with N hN
  have h := hN 4
  have h' : 2*((badEndpoints N 4).card:ℝ) ≤ (N:ℝ) := by linarith
  have hc : 2*(badEndpoints N 4).card ≤ N := by exact_mod_cast h'
  have he := good_add_bad_card N 4
  omega

theorem properSum_le_of_goodEndpoint {N n : ℕ} {T : ℝ}
    (hn : n ∈ goodEndpoints N T) (b : Bool) :
    FCReference.Erdos460.properSum b n ≤ T := by
  classical
  rw [FCReference.Erdos460.properSum_eq]
  exact (Finset.mem_filter.mp hn).2 _ (FCReference.Erdos460.translates_admissible b n)

end Erdos460.CutoffOptimizer
#print axioms Erdos460.CutoffOptimizer.eventual_proper_prefix_two
#print axioms Erdos460.CutoffOptimizer.eventual_badEndpoints_cost
#print axioms Erdos460.CutoffOptimizer.good_add_bad_card
#print axioms Erdos460.CutoffOptimizer.eventual_goodEndpoints_four
#print axioms Erdos460.CutoffOptimizer.properSum_le_of_goodEndpoint
