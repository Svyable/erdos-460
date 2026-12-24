/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
-/
module
public import SharpPopulation
@[expose] public noncomputable section
open Filter Finset
open scoped BigOperators

namespace ProperPopulation

/-- Translated coordinate m=n-d is rough if all prime divisors exceed d. -/
def rough (m d : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → d < p

/-- The full family consists of pairwise coprime positive translates below n. -/
def admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun m => rough m (n-m))

def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n-m:ℕ):ℝ)

/-- Restrict to the proper (non-rough) part. -/
def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)

def badEndpoints (N : ℕ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∃ A : Finset ℕ, admissible n A ∧ T < properWeight n A)

def goodEndpoints (N : ℕ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∀ A : Finset ℕ, admissible n A → properWeight n A ≤ T)

theorem mean_cap :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ → Finset ℕ,
      (∀ n, admissible n (A n)) →
      (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ (19/10)*(N:ℝ) := by
  exact Erdos460.CutoffOptimizer.eventual_proper_prefix_nineteen_tenths

theorem bad_endpoint_cost :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℝ,
      T*((badEndpoints N T).card:ℝ) ≤ (19/10)*(N:ℝ) := by
  exact Erdos460.CutoffOptimizer.eventual_badEndpoints_cost_nineteen_tenths

theorem good_endpoint_fraction :
    ∀ᶠ N : ℕ in atTop, 21*N ≤ 40*(goodEndpoints N 4).card := by
  exact Erdos460.CutoffOptimizer.eventual_goodEndpoints_four_21_40

end ProperPopulation
#print axioms ProperPopulation.mean_cap
#print axioms ProperPopulation.bad_endpoint_cost
#print axioms ProperPopulation.good_endpoint_fraction
