import SignedFirstHit
import ShiftTailWeight
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Sqrt

/-!
Exact rational-to-real weight transport and square-root first-round mass
for bounded nontrivial signed wheel shifts. This does not prove the
all-input FirstHitDivergence premise in CausalPeeling.
-/

open scoped BigOperators

namespace Erdos460.CausalPeeling.SignedWheel

open Erdos460.Acquisition Erdos460.Acquisition.ShiftTail

theorem lower_candidate {n k d : ℕ} (h : lower n k d) : Candidate n d := by
  cases k with
  | zero => exact False.elim h
  | succ k => exact h.1

/-- The list/rational and finite-set/real weights count exactly the same
positive offsets, even when the cutoff exceeds the endpoint. -/
theorem minorantCost_cast (n k D : ℕ) :
    (minorantCost n k D : ℝ) = prefixWeight (lower n k) D := by
  classical
  let xs := (List.range n).filter fun d => decide (d≤D ∧ lower n k d)
  have hnodup : xs.Nodup := (List.nodup_range n).filter _
  have he : xs.toFinset = (Finset.Icc 1 D).filter (lower n k) := by
    ext d
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,
      decide_eq_true_eq,Finset.mem_filter,Finset.mem_Icc,xs]
    constructor
    · rintro ⟨hdn,hdD,hL⟩
      exact ⟨⟨by have := (lower_candidate hL).1; omega,hdD⟩,hL⟩
    · rintro ⟨⟨_,hdD⟩,hL⟩
      exact ⟨(lower_candidate hL).2.1,hdD,hL⟩
  calc
    (minorantCost n k D : ℝ) = (xs.map fun d => (1:ℝ)/(d:ℝ)).sum := by
      unfold minorantCost harmonic
      rw [Rat.cast_list_sum,List.map_map]
      congr 2
      funext d
      simp [Rat.ofInt_eq_cast]
    _ = ∑ d ∈ xs.toFinset, (1:ℝ)/d := (List.sum_toFinset _ hnodup).symm
    _ = prefixWeight (lower n k) D := by rw [he]; rfl

theorem positive_first_prefix_lower {M Y s : ℕ} (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s) :
    primeTail s (Y-s)/2 ≤ prefixWeight (lower (M+s) 1) Y := by
  classical
  let P := (Finset.Icc (s+1) (Y-s)).filter Nat.Prime
  let T := P.image (fun p => s+p)
  have hsub : T ⊆ (Finset.Icc 1 Y).filter (lower (M+s) 1) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have hp0 := hp.pos
    have hsp : s<p := by omega
    have hsum : s+p≤Y := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hsum⟩,
      positive_prime_first hw hM hs hsp ((prime_iff_natPrime p).mpr hp) hsum⟩
  have hinj : Set.InjOn (fun p : ℕ => s+p) (P : Set ℕ) := by
    intro p hp q hq he
    change s+p=s+q at he
    omega
  calc
    primeTail s (Y-s)/2 = ∑ p ∈ P, (1 / (p:ℝ))/2 := by
      unfold primeTail P
      rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P, 1 / ((s+p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hsp : (s:ℝ)≤p := by exact_mod_cast (show s≤p by omega)
      rw [div_div,Nat.cast_add]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ∑ d ∈ T, 1/(d:ℝ) := (Finset.sum_image (f := fun d : ℕ => (1:ℝ)/d) hinj).symm
    _ ≤ prefixWeight (lower (M+s) 1) Y := by
      unfold prefixWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro d _ _; positivity)

theorem negative_first_prefix_lower {M Y s : ℕ} (hw : Wheel M Y) (hM : Y<M) (hs : 0<s) :
    primeTail s Y ≤ prefixWeight (lower (M-s) 1) (Y-s) := by
  classical
  let P := (Finset.Icc (s+1) Y).filter Nat.Prime
  let T := P.image (fun p => p-s)
  have hsub : T ⊆ (Finset.Icc 1 (Y-s)).filter (lower (M-s) 1) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      negative_prime_first hw hM hs (by omega) ((prime_iff_natPrime p).mpr hp) hhi⟩
  have hinj : Set.InjOn (fun p : ℕ => p-s) (P : Set ℕ) := by
    intro p hp q hq he
    change p-s=q-s at he
    have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hq' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  calc
    primeTail s Y = ∑ p ∈ P, 1/(p:ℝ) := rfl
    _ ≤ ∑ p ∈ P, 1/((p-s:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<p-s by omega))
        (by exact_mod_cast Nat.sub_le p s)
    _ = ∑ d ∈ T, 1/(d:ℝ) := (Finset.sum_image (f := fun d : ℕ => (1:ℝ)/d) hinj).symm
    _ ≤ prefixWeight (lower (M-s) 1) (Y-s) := by
      unfold prefixWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro d _ _; positivity)


/-- Uniform first-round mass at the exact square-root cutoff used by
FirstHitDivergence, for every bounded positive shift 2 ≤ s ≤ B. -/
theorem positive_first_sqrt_diverges (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 2≤s → s≤B →
        C ≤ prefixWeight (lower (M+s) 1) (Nat.sqrt (M+s-1)) := by
  obtain ⟨K,hK⟩ := primeTail_diverges B (2*C)
  let Z := K+B
  refine ⟨Z*Z+Z+B+1,?_⟩
  intro Y hY M hM hw s hs hsB
  have hZY : Z≤Y := by omega
  have hwZ : Wheel M Z := fun p hp hpZ => hw p hp (hpZ.trans hZY)
  have hMZ : Z<M := by omega
  have htail : primeTail B K ≤ primeTail s (Z-s) :=
    primeTail_mono_both hsB (by dsimp [Z]; omega)
  have hlow := positive_first_prefix_lower hwZ hMZ hs
  have hmass : C ≤ prefixWeight (lower (M+s) 1) Z := by
    have hh := hK K (le_refl K)
    linarith
  have hsqrt : Z≤Nat.sqrt (M+s-1) := Nat.le_sqrt.mpr (by omega)
  exact hmass.trans (prefixWeight_mono _ hsqrt)

/-- The corresponding negative-shift theorem keeps the same square-root
cutoff and permits the shift to vary anywhere in 1 ≤ s ≤ B. -/
theorem negative_first_sqrt_diverges (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 0<s → s≤B →
        C ≤ prefixWeight (lower (M-s) 1) (Nat.sqrt (M-s-1)) := by
  obtain ⟨K,hK⟩ := primeTail_diverges B C
  let Z := K+B
  refine ⟨Z*Z+Z+B+1,?_⟩
  intro Y hY M hM hw s hs hsB
  have hZY : Z≤Y := by omega
  have hwZ : Wheel M Z := fun p hp hpZ => hw p hp (hpZ.trans hZY)
  have hMZ : Z<M := by omega
  have htail : primeTail B K ≤ primeTail s Z :=
    primeTail_mono_both hsB (by dsimp [Z]; omega)
  have hmass : C ≤ prefixWeight (lower (M-s) 1) (Z-s) :=
    (hK K (le_refl K)).trans (htail.trans (negative_first_prefix_lower hwZ hMZ hs))
  have hsqrt : Z≤Nat.sqrt (M-s-1) := Nat.le_sqrt.mpr (by omega)
  exact hmass.trans (prefixWeight_mono _ ((Nat.sub_le Z s).trans hsqrt))

/-- The positive family is certified in the original rational minorant,
with no additional analytic hypothesis. -/
theorem positive_first_minorant_diverges (B C : ℕ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 2≤s → s≤B →
        Rat.ofInt (Int.ofNat C) ≤ minorantCost (M+s) 1 (Nat.sqrt (M+s-1)) := by
  obtain ⟨Y₀,h⟩ := positive_first_sqrt_diverges B (C:ℝ)
  refine ⟨Y₀,?_⟩
  intro Y hY M hM hw s hs hsB
  have hh := h Y hY M hM hw s hs hsB
  rw [← minorantCost_cast] at hh
  exact_mod_cast hh

/-- The negative family is also connected to the rational minorant. -/
theorem negative_first_minorant_diverges (B C : ℕ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 0<s → s≤B →
        Rat.ofInt (Int.ofNat C) ≤ minorantCost (M-s) 1 (Nat.sqrt (M-s-1)) := by
  obtain ⟨Y₀,h⟩ := negative_first_sqrt_diverges B (C:ℝ)
  refine ⟨Y₀,?_⟩
  intro Y hY M hM hw s hs hsB
  have hh := h Y hY M hM hw s hs hsB
  rw [← minorantCost_cast] at hh
  exact_mod_cast hh

#print axioms minorantCost_cast
#print axioms positive_first_prefix_lower
#print axioms negative_first_prefix_lower
#print axioms positive_first_sqrt_diverges
#print axioms negative_first_sqrt_diverges
#print axioms positive_first_minorant_diverges
#print axioms negative_first_minorant_diverges

end Erdos460.CausalPeeling.SignedWheel

