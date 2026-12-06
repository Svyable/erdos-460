module
public import Mathlib

@[expose] public section


/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/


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

/-- A finite greedy set exists for every input and both initial conventions. -/
theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  sorry

theorem rough_forced {b : Bool} {n : ℕ} {A : Finset ℕ}
    (h : Greedy b n A) : roughSet n ⊆ A := by
  sorry

theorem proper_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (A : ℕ → Finset ℕ),
      (∀ n, Admissible n (A n) ∧ roughSet n ⊆ A n) →
      ∀ N ≥ N₀, (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ C * N := by
  sorry

theorem greedy_proper_bounded_subsequence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (A : ℕ → Finset ℕ),
      (∀ n, Greedy b n (A n)) →
      ∀ K : ℕ, ∃ n ≥ K, properWeight n (A n) ≤ C := by
  sorry

theorem greedy_proper_not_tendsto (b : Bool) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Greedy b n (A n)) :
    ¬ Tendsto (fun n ↦ properWeight n (A n)) atTop atTop := by
  sorry

end Erdos460
