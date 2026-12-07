module
public import Mathlib

@[expose] public section

/-!
# Proper-only greedy reciprocal sums: arbitrarily large values on progressions

The original truncated Erdős 460 question concerns the whole sum. Here we
only consider proper selected offsets: the translate has a prime divisor
at most its positive offset. The Boolean specifies whether the initial
translate n must also be coprime to each selected translate.

For every real C, each convention admits an entire positive arithmetic
progression (multiples of M, shifted by 0 or 2) on which every greedy
realization has proper weight > C. This also implies arbitrarily large
values at unbounded inputs. The finite greedy existence theorem prevents
a vacuous universal assertion. No mean bound, pointwise divergence,
zero-liminf claim, or full resolution of #460 is asserted here.

Definitions and theorem types are independently restated from Finite.lean
and Oscillation.lean at the source revision recorded in the profile note.
The Challenge imports no proof module from this project.
-/

open scoped BigOperators
open Filter
namespace Erdos460

/-- A number has no prime factor at most the cutoff (1 is always rough). -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers m=n-a corresponding to the forced rough offsets. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in [1,n). -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates. Larger m means
an earlier offset. With includeZero=true the initial translated integer
n is also required to be coprime to each selected m. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The proper-only sum: the selected offsets with a prime divisor of
their translate no larger than the offset. -/
noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)

/-- Shift by two only when the initial translate is included. -/
def shift (b : Bool) : ℕ := if b then 2 else 0

theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  sorry

theorem proper_forced_of_multiple (b : Bool) {Q y p : ℕ} {A : Finset ℕ}
    (hQ : y + 2 < Q) (hdiv : ∀ q : ℕ, 0 < q → q ≤ y + 2 → q ∣ Q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpy : p ≤ y)
    (hG : Greedy b (Q + shift b) A) :
    Q - p ∈ A \ roughSet (Q + shift b) := by
  sorry

theorem greedy_proper_unbounded_above (b : Bool) (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, ∀ A : Finset ℕ, Greedy b n A → C < properWeight n A := by
  sorry

theorem greedy_proper_large_on_progression (b : Bool) (C : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ Q : ℕ, M ∣ Q → M ≤ Q →
      ∀ A : Finset ℕ, Greedy b (Q+shift b) A →
        C < properWeight (Q+shift b) A := by
  sorry

end Erdos460
