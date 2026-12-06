module
public import ErdosAverageCertificates.Analytic.PoissonTail
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section


/-!
# Elementary-symmetric and Poisson bounds

Finite Rosser-weight errors reduce to sums of products over set families.
This module bounds every fixed-cardinality elementary-symmetric sum by the
corresponding exponential-series term and then bounds cardinality tails by
the Poisson estimates from `Analytic.PoissonTail`.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- The degree-`k` elementary-symmetric sum of the weights `a` on `P`. -/
noncomputable def elementarySum {α : Type*} (P : Finset α)
    (a : α → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard k, ∏ p ∈ T, a p

private theorem elementarySum_insert_succ {α : Type*} [DecidableEq α]
    {x : α} {P : Finset α} (hx : x ∉ P) (a : α → ℝ) (k : ℕ) :
    elementarySum (insert x P) a (k + 1) =
      elementarySum P a (k + 1) + a x * elementarySum P a k := by
  have hdis : Disjoint (P.powersetCard (k + 1))
      ((P.powersetCard k).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro T hTP hTi
    have hTsub := (Finset.mem_powersetCard.mp hTP).1
    rcases Finset.mem_image.mp hTi with ⟨U, _hUP, rfl⟩
    exact hx (hTsub (Finset.mem_insert_self x U))
  have hinj : Set.InjOn (insert x) (P.powersetCard k : Set (Finset α)) := by
    intro U hU V hV huv
    have hxU : x ∉ U := fun h ↦ hx ((Finset.mem_powersetCard.mp hU).1 h)
    have hxV : x ∉ V := fun h ↦ hx ((Finset.mem_powersetCard.mp hV).1 h)
    calc
      U = (insert x U).erase x := by simp [hxU]
      _ = (insert x V).erase x := by rw [huv]
      _ = V := by simp [hxV]
  unfold elementarySum
  rw [show k + 1 = k.succ by omega,
    Finset.powersetCard_succ_insert hx k, Finset.sum_union hdis,
    Finset.sum_image hinj]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hxT : x ∉ T := fun h ↦ hx ((Finset.mem_powersetCard.mp hT).1 h)
  rw [Finset.prod_insert hxT]

private theorem pow_add_linear_le {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {n : ℕ} (hn : 1 ≤ n) :
    s ^ n + (n : ℝ) * a * s ^ (n - 1) ≤ (s + a) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      have hextra : 0 ≤ (n : ℝ) * a ^ 2 * s ^ (n - 1) := by positivity
      calc
        s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * s ^ (n + 1 - 1) ≤
            s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * s ^ (n + 1 - 1) +
              (n : ℝ) * a ^ 2 * s ^ (n - 1) := le_add_of_nonneg_right hextra
        _ = (s ^ n + (n : ℝ) * a * s ^ (n - 1)) * (s + a) := by
          rw [pow_succ]
          norm_num only [Nat.cast_add, Nat.cast_one]
          have hnsub : n + 1 - 1 = n := by omega
          rw [hnsub]
          have hpow : s ^ n = s ^ (n - 1) * s := by
            nth_rewrite 1 [show n = (n - 1) + 1 by omega]
            rw [pow_succ]
          rw [hpow]
          ring
        _ ≤ (s + a) ^ n * (s + a) :=
          mul_le_mul_of_nonneg_right ih (add_nonneg hs ha)
        _ = (s + a) ^ (n + 1) := by rw [pow_succ]

private theorem elementarySum_le_poissonTerm {α : Type*} [DecidableEq α]
    (P : Finset α) (a : α → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (k : ℕ) :
    elementarySum P a k ≤ poissonTerm (∑ p ∈ P, a p) k := by
  induction P using Finset.induction generalizing k with
  | empty =>
      cases k with
      | zero => simp [elementarySum, Finset.powersetCard_zero, poissonTerm]
      | succ k =>
          have hempty : (∅ : Finset α).powersetCard (k + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          rw [elementarySum, hempty]
          simp [poissonTerm]
  | @insert x P hx ih =>
      cases k with
      | zero => simp [elementarySum, poissonTerm]
      | succ k =>
          have hax : 0 ≤ a x := ha x (by simp)
          have haP : ∀ p ∈ P, 0 ≤ a p := by
            intro p hp
            exact ha p (by simp [hp])
          have hs : 0 ≤ ∑ p ∈ P, a p := Finset.sum_nonneg haP
          rw [elementarySum_insert_succ hx]
          calc
            elementarySum P a (k + 1) + a x * elementarySum P a k ≤
                poissonTerm (∑ p ∈ P, a p) (k + 1) +
                  a x * poissonTerm (∑ p ∈ P, a p) k := by
              exact add_le_add (ih haP (k + 1))
                (mul_le_mul_of_nonneg_left (ih haP k) hax)
            _ = (((∑ p ∈ P, a p) ^ (k + 1) +
                  ((k + 1 : ℕ) : ℝ) * a x *
                    (∑ p ∈ P, a p) ^ k) /
                ((k + 1).factorial : ℝ)) := by
              unfold poissonTerm
              rw [Nat.factorial_succ]
              norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp
            _ ≤ ((∑ p ∈ P, a p) + a x) ^ (k + 1) /
                ((k + 1).factorial : ℝ) := by
              gcongr
              simpa using pow_add_linear_le hs hax
                (show 1 ≤ k + 1 by omega)
            _ = poissonTerm (∑ p ∈ insert x P, a p) (k + 1) := by
              simp [poissonTerm, hx, add_comm]

/-- A fixed-cardinality product sum is at most the matching Poisson term. -/
theorem sum_powersetCard_prod_le_poissonTerm {α : Type*} [DecidableEq α]
    (P : Finset α) (a : α → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (k : ℕ) :
    (∑ T ∈ P.powersetCard k, ∏ p ∈ T, a p) ≤
      poissonTerm (∑ p ∈ P, a p) k :=
  elementarySum_le_poissonTerm P a ha k

/-- Sum of all squarefree products whose support has cardinality at least
`K`. -/
noncomputable def elementaryTail {α : Type*} (P : Finset α)
    (a : α → ℝ) (K : ℕ) : ℝ :=
  ∑ T ∈ P.powerset, if K ≤ T.card then ∏ p ∈ T, a p else 0

/-- The full finite elementary-symmetric tail is bounded by a finite Poisson
tail with a harmless universal prefix length. -/
theorem elementaryTail_le_poissonTailPrefix {α : Type*} [DecidableEq α]
    (P : Finset α) (a : α → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (K : ℕ) :
    elementaryTail P a K ≤
      poissonTailPrefix (∑ p ∈ P, a p) K (P.card + 1) := by
  let S : ℝ := ∑ p ∈ P, a p
  let J : Finset ℕ := (Finset.range (P.card + 1)).filter (K ≤ ·)
  have hS : 0 ≤ S := Finset.sum_nonneg ha
  have hfirst : elementaryTail P a K ≤
      ∑ j ∈ J, poissonTerm S j := by
    unfold elementaryTail
    rw [Finset.sum_powerset]
    calc
      (∑ j ∈ Finset.range (P.card + 1),
        ∑ T ∈ P.powersetCard j,
          if K ≤ T.card then ∏ p ∈ T, a p else 0) =
          ∑ j ∈ Finset.range (P.card + 1),
            if K ≤ j then elementarySum P a j else 0 := by
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases hKj : K ≤ j
        · rw [if_pos hKj]
          unfold elementarySum
          apply Finset.sum_congr rfl
          intro T hT
          rw [if_pos]
          rw [(Finset.mem_powersetCard.mp hT).2]
          exact hKj
        · rw [if_neg hKj]
          apply Finset.sum_eq_zero
          intro T hT
          rw [if_neg]
          intro hKT
          exact hKj (by simpa [(Finset.mem_powersetCard.mp hT).2] using hKT)
      _ ≤ ∑ j ∈ Finset.range (P.card + 1),
          if K ≤ j then poissonTerm S j else 0 := by
        apply Finset.sum_le_sum
        intro j _hj
        by_cases hKj : K ≤ j
        · simp only [hKj, ↓reduceIte]
          exact elementarySum_le_poissonTerm P a ha j
        · simp [hKj]
      _ = ∑ j ∈ J, poissonTerm S j := by
        simp [J, Finset.sum_filter]
  have hinj : Set.InjOn (fun j : ℕ ↦ j - K) (J : Set ℕ) := by
    intro i hi j hj hij
    have hiK : K ≤ i := (Finset.mem_filter.mp hi).2
    have hjK : K ≤ j := (Finset.mem_filter.mp hj).2
    change i - K = j - K at hij
    omega
  have hsubset : J.image (fun j : ℕ ↦ j - K) ⊆
      Finset.range (P.card + 1) := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
    have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (by omega)
  calc
    elementaryTail P a K ≤ ∑ j ∈ J, poissonTerm S j := hfirst
    _ = ∑ j ∈ J, poissonTerm S (K + (j - K)) := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      exact (Nat.add_sub_of_le (Finset.mem_filter.mp hj).2).symm
    _ = ∑ l ∈ J.image (fun j : ℕ ↦ j - K),
        poissonTerm S (K + l) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ l ∈ Finset.range (P.card + 1), poissonTerm S (K + l) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro l _hl _hnot
        exact poissonTerm_nonneg hS (K + l))
    _ = poissonTailPrefix S K (P.card + 1) := rfl

/-- Explicit Stirling form of the elementary-symmetric tail bound. -/
theorem elementaryTail_le_two_mul_stirling {α : Type*} [DecidableEq α]
    (P : Finset α) (a : α → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p)
    {K : ℕ} (hK : 1 ≤ K)
    (hhalf : 2 * (∑ p ∈ P, a p) ≤ K + 1) :
    elementaryTail P a K ≤
      2 * (Real.exp 1 * (∑ p ∈ P, a p) / K) ^ K :=
  (elementaryTail_le_poissonTailPrefix P a ha K).trans
    (poissonTailPrefix_le_two_mul_stirling
      (Finset.sum_nonneg ha) hK hhalf)

end

end ErdosAverageCertificates
