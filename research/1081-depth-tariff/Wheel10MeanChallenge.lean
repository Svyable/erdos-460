/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Modified by Sven Hardy Benson, 2026: definitions copied from
FormalConjectures/ErdosProblems/460.lean (commit a84bc00d47c5d147f24ff94f59c32c1509ceb188)
into the namespace FCReference.Erdos460; the FormalConjecturesUtil import, the
problem statements and their attributes were removed.
-/
module
public import Mathlib
@[expose] public section
namespace FCReference.Erdos460

/-- Selected values through candidate t, including zero when `includeZero` is true. -/
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

/-- Exactly the positive selected values strictly below n. -/
def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

/-- The original subsum condition, including primes equal to a. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

/-- No prime at most a divides n-a; this handles n-a=1 correctly. -/
def Rough (n a : ℕ) : Prop := ¬ Proper n a

noncomputable def totalSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ selected includeZero n, (1 : ℝ) / (a : ℝ)

noncomputable def properSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Proper n), (1 : ℝ) / (a : ℝ)

noncomputable def roughSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Rough n), (1 : ℝ) / (a : ℝ)

end FCReference.Erdos460

/- Actual mean certificate. The definitions above are copied without change from the licensed local FC reference; the Challenge imports only Mathlib. -/
open Filter
open scoped Topology BigOperators
@[expose] public noncomputable section
namespace FCProperMeanWheel10Certificate

def average (b : Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, FCReference.Erdos460.properSum b n)/(N:ℝ)

/-- Existence of the actual mean, with a strictly improved bound in both conventions. -/
theorem actual_average_wheel10_strict (b : Bool) :
    (∃ μ : ℝ, Tendsto (average b) atTop (𝓝 μ) ∧ μ < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000)) ∧
    ∀ᶠ N in atTop, average b N < (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) :=
  by sorry

end FCProperMeanWheel10Certificate

open Finset
namespace AverageTransfers
noncomputable def window (f : ℕ → ℝ) (m k : ℕ) := (∑ i ∈ Icc (m+1) (m+k), f i)/(k:ℝ)
end AverageTransfers
open AverageTransfers FCReference.Erdos460


namespace FCReference.Erdos460
theorem proper_floor (b : Bool) {n : ℕ} (hn : 7 ≤ n) (q : ℕ) :
    (q : ℝ) * (if b then 96 else 1228) ≤
      60 * ∑ i ∈ range (60*q), properSum b (n+i) := by sorry
end FCReference.Erdos460

theorem proper_window_cap (b : Bool) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → window (properSum b) m k <
      (if b then (953990283:ℝ)/1000000000 else 1268494600/1000000000) := by sorry
