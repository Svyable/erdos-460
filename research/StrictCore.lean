import research.UpperBudget

/-! Retain both terms of the strict middle at the same endpoint.
    There is no analytic hypothesis in the two finite bounds. -/

namespace Erdos460.Middle
open Finset

def lowMarks (Y n L : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (band Y n A).filter fun m => ¬ L ≤ n-m

/-- Selected below L plus the arithmetic forced sum at and above L. -/
noncomputable def middleCore (Y n L F : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (lowMarks Y n L A) + weight n (deepBand n L (Nat.sqrt (n-1)) F)

/-- Upper bound for the omitted terms. This quantity has no A input. -/
noncomputable def middleError (n L F B J : ℕ) : ℝ :=
  (B:ℝ) / L + (1 / (J:ℝ)) * charge (primesBelow n) +
    sieveBill n L (Nat.sqrt (n-1)) F B J

theorem strict_slice {Y n L : ℕ} {A : Finset ℕ}
    (h : Admissible n A) (hl : Y < L) :
    ((band Y n A).filter fun m => L ≤ n-m) =
      offsetSlice n L (Nat.sqrt (n-1)) A := by
  ext m
  simp only [band, offsetSlice, mem_filter]
  rw [Nat.le_sqrt']
  constructor
  · rintro ⟨⟨hm,_,hs⟩,ha⟩
    exact ⟨hm,ha,by omega⟩
  rintro ⟨hm,ha,hs⟩
  have hmn := (mem_Ico.mp (h.1 hm)).2
  exact ⟨⟨hm,hl.trans_le ha,by omega⟩,ha⟩

theorem strict_split {Y n L : ℕ} {A : Finset ℕ}
    (h : Admissible n A) (hl : Y < L) :
    weight n (band Y n A) = weight n (lowMarks Y n L A) +
      weight n (offsetSlice n L (Nat.sqrt (n-1)) A) := by
  rw [← strict_slice h hl, add_comm]
  unfold lowMarks weight
  exact (sum_filter_add_sum_filter_not (band Y n A) (fun m => L ≤ n-m)
    (fun m => (1:ℝ) / ((n-m : ℕ) : ℝ))).symm

theorem strict_core_bounds {Y n L F J : ℕ} {A : Finset ℕ} {b : Bool}
    (g : Greedy b n A) (hl : Y < L) (hf : 1 ≤ F) (B : ℕ) (hj : 0 < J) :
    middleCore Y n L F A ≤ weight n (band Y n A) ∧
    weight n (band Y n A) ≤ middleCore Y n L F A + middleError n L F B J := by
  obtain ⟨hlo,hhi⟩ := slice_bounds (D := Nat.sqrt (n-1)) g
    (show 0 < L by omega) hf B J hj
  rw [strict_split g.1 hl]
  unfold middleCore middleError
  rw [add_assoc (weight n (lowMarks Y n L A)) (weight n (deepBand n L (Nat.sqrt (n-1)) F))]
  exact ⟨add_le_add le_rfl hlo,add_le_add le_rfl hhi⟩

/-- Both nonnegative pieces must be bounded on one cofinal family. -/
def CoreSubsequence (L F : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ Y ≥ K, ∃ A : Finset ℕ,
    Greedy true (prim Y) A ∧ middleCore Y (prim Y) (L Y) (F Y) A ≤ C

/-- The uniform arithmetic bound is an explicit input. No exchange
    of subsequences, endpoints or greedy conventions is involved. -/
theorem bounded_iff_core (L F B J : ℕ → ℕ) (N : ℕ) (E : ℝ)
    (hc : ∀ Y ≥ N, Y < L Y ∧ 1 ≤ F Y ∧ 0 < J Y)
    (herr : ∀ Y ≥ N, middleError (prim Y) (L Y) (F Y) (B Y) (J Y) ≤ E) :
    BoundedSubsequence ↔ CoreSubsequence L F := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro K
    obtain ⟨Y,hy,A,g,hC⟩ := h (max K N)
    obtain ⟨hl,hf,hj⟩ := hc Y (le_trans (le_max_right _ _) hy)
    exact ⟨Y,le_trans (le_max_left _ _) hy,A,g,
      (strict_core_bounds g hl hf (B Y) hj).1.trans hC⟩
  rintro ⟨C,h⟩
  refine ⟨C+E,?_⟩
  intro K
  obtain ⟨Y,hy,A,g,hC⟩ := h (max K N)
  have hn : N ≤ Y := le_trans (le_max_right _ _) hy
  obtain ⟨hl,hf,hj⟩ := hc Y hn
  exact ⟨Y,le_trans (le_max_left _ _) hy,A,g,
    (strict_core_bounds g hl hf (B Y) hj).2.trans (add_le_add hC (herr Y hn))⟩

end Erdos460.Middle

#print axioms Erdos460.Middle.strict_slice
#print axioms Erdos460.Middle.strict_split
#print axioms Erdos460.Middle.strict_core_bounds
#print axioms Erdos460.Middle.bounded_iff_core
