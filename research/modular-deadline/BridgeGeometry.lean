import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace Erdos460.ModularDeadline

/-- A finite greedy history in increasing natural order. Only the directed
earlier-to-later conflict relation is needed; symmetry is not assumed. -/
structure OrderedGreedyHistory (V B : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop where
  subset : B ⊆ V
  independent : ∀ b ∈ B, ∀ c ∈ B, b < c → ¬ R b c
  blocker : ∀ c ∈ V, c ∉ B → ∃ b ∈ B, b < c ∧ R b c

/-- The continuous cover-and-conflict constraints for the same ordered rows. -/
structure FractionalHistory (V : Finset ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (y : ℕ → ℝ) : Prop where
  nonneg : ∀ c ∈ V, 0 ≤ y c
  cover : ∀ c ∈ V,
    1 ≤ y c + ∑ b ∈ V.filter (fun b => b < c ∧ R b c), y b
  edge : ∀ b ∈ V, ∀ c ∈ V, b < c → R b c → y b + y c ≤ 1

/-- The actual greedy indicator attains the continuous feasible system. -/
theorem greedy_indicator_fractional {V B : Finset ℕ}
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hG : OrderedGreedyHistory V B R) :
    FractionalHistory V R (fun c => if c ∈ B then 1 else 0) := by
  classical
  have hnonneg : ∀ c, (0 : ℝ) ≤ if c ∈ B then 1 else 0 := by
    intro c
    by_cases hcB : c ∈ B <;> simp [hcB]
  constructor
  · intro c _
    exact hnonneg c
  · intro c hc
    by_cases hcB : c ∈ B
    · have hsum : (0 : ℝ) ≤ ∑ b ∈ V.filter (fun b => b < c ∧ R b c),
          if b ∈ B then 1 else 0 := Finset.sum_nonneg (fun b _ => hnonneg b)
      simpa only [ite_eq_left hcB, add_zero] using
        (_root_.add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hsum)
    · obtain ⟨b, hbB, hbc, hR⟩ := hG.blocker c hc hcB
      have hb : b ∈ V.filter (fun b => b < c ∧ R b c) :=
        Finset.mem_filter.mpr ⟨hG.subset hbB, hbc, hR⟩
      have hsum := Finset.single_le_sum (fun d _ => hnonneg d) hb
      simpa only [ite_eq_left hbB, ite_eq_right hcB, zero_add] using hsum
  · intro b _ c _ hbc hR
    by_cases hbB : b ∈ B
    · have hcB : c ∉ B := fun hcB => hG.independent b hbB c hcB hbc hR
      simp [hbB, hcB]
    · by_cases hcB : c ∈ B <;> simp [hbB, hcB]

/-- Ordered cover rows and pair conflicts already force every rejected
coordinate to zero and every selected coordinate to be at least one. -/
theorem fractional_history_rigidity {V B : Finset ℕ}
    (R : ℕ → ℕ → Prop) [DecidableRel R] (y : ℕ → ℝ)
    (hG : OrderedGreedyHistory V B R) (hy : FractionalHistory V R y) :
    ∀ c ∈ V, (c ∈ B → 1 ≤ y c) ∧ (c ∉ B → y c = 0) := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
      intro hc
      by_cases hcB : c ∈ B
      · refine ⟨?_, ?_⟩
        · intro _
          have hzero : (∑ b ∈ V.filter (fun b => b < c ∧ R b c), y b) = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            obtain ⟨hbV, hbc, hR⟩ := Finset.mem_filter.mp hb
            have hbB : b ∉ B := by
              intro hbB
              exact hG.independent b hbB c hcB hbc hR
            exact (ih b hbc hbV).2 hbB
          have hcover := hy.cover c hc
          rw [hzero, add_zero] at hcover
          exact hcover
        · intro hn
          exact (hn hcB).elim
      · refine ⟨?_, ?_⟩
        · intro h
          exact (hcB h).elim
        · intro _
          obtain ⟨b, hbB, hbc, hR⟩ := hG.blocker c hc hcB
          have hbV := hG.subset hbB
          have hbge := (ih b hbc hbV).1 hbB
          have hedge := hy.edge b hbV c hc hbc hR
          have hsum : 1 + y c ≤ 1 + 0 := by
            calc
              1 + y c ≤ y b + y c := _root_.add_le_add hbge le_rfl
              _ ≤ 1 := hedge
              _ = 1 + 0 := by simp
          have hle : y c ≤ 0 := _root_.le_of_add_le_add_left hsum
          exact le_antisymm hle (hy.nonneg c hc)

/-- Every nonnegative cost objective over the continuous feasible system
is at least the cost of the actual finite greedy history. -/
theorem fractional_history_mass {V B : Finset ℕ}
    (R : ℕ → ℕ → Prop) [DecidableRel R] (y cost : ℕ → ℝ)
    (hG : OrderedGreedyHistory V B R) (hy : FractionalHistory V R y)
    (hcost : ∀ c ∈ V, 0 ≤ cost c) :
    (∑ c ∈ B, cost c) ≤ ∑ c ∈ V, cost c * y c := by
  classical
  have hrig := fractional_history_rigidity R y hG hy
  calc
    (∑ c ∈ B, cost c) ≤ ∑ c ∈ B, cost c * y c := by
      apply Finset.sum_le_sum
      intro c hc
      have hle := mul_le_mul_of_nonneg_left ((hrig c (hG.subset hc)).1 hc)
        (hcost c (hG.subset hc))
      simpa only [mul_one] using hle
    _ = ∑ c ∈ V, cost c * y c := by
      apply Finset.sum_subset hG.subset
      intro c hcV hcB
      rw [(hrig c hcV).2 hcB, mul_zero]

/-- With upper bounds on selected coordinates, the continuous feasible
vector is exactly the greedy indicator on the complete candidate set. -/
theorem fractional_history_indicator {V B : Finset ℕ}
    (R : ℕ → ℕ → Prop) [DecidableRel R] (y : ℕ → ℝ)
    (hG : OrderedGreedyHistory V B R) (hy : FractionalHistory V R y)
    (hupper : ∀ c ∈ B, y c ≤ 1) :
    ∀ c ∈ V, y c = if c ∈ B then 1 else 0 := by
  classical
  have hrig := fractional_history_rigidity R y hG hy
  intro c hc
  by_cases hcB : c ∈ B
  · rw [ite_eq_left hcB]
    exact le_antisymm (hupper c hcB) ((hrig c hc).1 hcB)
  · rw [ite_eq_right hcB]
    exact (hrig c hc).2 hcB

example : OrderedGreedyHistory ({1, 2} : Finset ℕ) {1} (fun _ _ => True) := by
  constructor <;> decide

example (y : ℕ → ℝ)
    (hy : FractionalHistory ({1, 2} : Finset ℕ) (fun _ _ => True) y) : y 2 = 0 := by
  have hG : OrderedGreedyHistory ({1, 2} : Finset ℕ) {1} (fun _ _ => True) := by
    constructor <;> decide
  exact (fractional_history_rigidity (fun _ _ => True) y hG hy 2 (by decide)).2 (by decide)

example (R : ℕ → ℕ → Prop) : OrderedGreedyHistory ∅ ∅ R := by
  constructor <;> simp

example (R : ℕ → ℕ → Prop) [DecidableRel R] (y : ℕ → ℝ) : FractionalHistory ∅ R y := by
  constructor <;> simp

/-- Without the upper box, an isolated selected coordinate may exceed one. -/
example : FractionalHistory ({1} : Finset ℕ) (fun _ _ => False) (fun _ => 2) := by
  constructor <;> simp

example : ¬ (∀ c ∈ ({1} : Finset ℕ),
    (2 : ℝ) = if c ∈ ({1} : Finset ℕ) then 1 else 0) := by
  simp



/-- Summing capacities over any family of possible owners counts each
nonnegative conflict penalty at most twice. No greedy hypothesis is used. -/
theorem capacity_sum_two_penalties {C : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (load cost : ℕ → ℝ) (penalty : (ℕ × ℕ) → ℝ)
    (hpen : ∀ e ∈ E, 0 ≤ penalty e)
    (hcap : ∀ z ∈ C, load z ≤ cost z +
      ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
        (if z = e.2 then penalty e else 0))) :
    (∑ z ∈ C, load z) ≤ (∑ z ∈ C, cost z) + 2 * ∑ e ∈ E, penalty e := by
  classical
  have hsingle (e : ℕ × ℕ) (he : e ∈ E) (v : ℕ) :
      (∑ z ∈ C, if z = v then penalty e else 0) ≤ penalty e := by
    by_cases hv : v ∈ C
    · rw [Finset.sum_eq_single v]
      · simp
      · intro z hz hne
        simp [hne]
      · intro hn
        exact (hn hv).elim
    · have hz : (∑ z ∈ C, if z = v then penalty e else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        have hne : z ≠ v := by
          intro h
          exact hv (h ▸ hz)
        simp [hne]
      rw [hz]
      exact hpen e he
  have htotal : (∑ z ∈ C, ∑ e ∈ E,
      ((if z = e.1 then penalty e else 0) +
        (if z = e.2 then penalty e else 0))) ≤ 2 * ∑ e ∈ E, penalty e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.sum_add_distrib, two_mul]
    exact _root_.add_le_add (hsingle e he e.1) (hsingle e he e.2)
  calc
    (∑ z ∈ C, load z) ≤ ∑ z ∈ C, (cost z +
        ∑ e ∈ E, ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0))) := Finset.sum_le_sum hcap
    _ = (∑ z ∈ C, cost z) + ∑ z ∈ C, ∑ e ∈ E,
        ((if z = e.1 then penalty e else 0) +
          (if z = e.2 then penalty e else 0)) := Finset.sum_add_distrib
    _ ≤ (∑ z ∈ C, cost z) + 2 * ∑ e ∈ E, penalty e :=
      _root_.add_le_add le_rfl htotal

/-- An overlap budget can defeat every scaling of a proposed seed, even
when arbitrary nonnegative conflict penalties are allowed. -/
theorem scaled_seed_obstruction {H O A t P : ℝ}
    (hH : 0 ≤ H) (hA : 0 < A) (hP : 0 ≤ P)
    (hdominates : 2 * H ≤ A) (hload : t * A ≤ O + 2 * P) :
    t * H - P ≤ H * O / A := by
  apply (le_div_iff₀ hA).mpr
  have hmul := mul_le_mul_of_nonneg_left hload hH
  have hgap := mul_nonneg hP (sub_nonneg.mpr hdominates)
  nlinarith

/-- A bounded additional charge cannot repair a uniformly scaled seed
whose overlap budget collapses its net objective. -/
theorem scaled_seed_with_remainder {H O A t P W total : ℝ}
    (hH : 0 ≤ H) (hA : 0 < A) (hP : 0 ≤ P)
    (hdominates : 2 * H ≤ A) (hload : t * A ≤ O + 2 * P)
    (htotal : total ≤ t * H + W) :
    total - P ≤ W + H * O / A := by
  have hseed := scaled_seed_obstruction hH hA hP hdominates hload
  linarith


/-- The overlap threshold is essential to the scalar seed ceiling. -/
example : (3 : ℚ) * 1 ≤ 1 + 2 * 1 ∧
    ¬ (3 * 1 - 1 ≤ 1 * 1 / 1) := by norm_num

/-- At equality in the threshold, the upper ceiling can be attained. -/
example : ((3/2 : ℚ) * 1 - 1) = 1 * 1 / 2 := by norm_num

#print axioms greedy_indicator_fractional
#print axioms fractional_history_rigidity
#print axioms fractional_history_mass
#print axioms fractional_history_indicator
#print axioms capacity_sum_two_penalties
#print axioms scaled_seed_obstruction
#print axioms scaled_seed_with_remainder
end Erdos460.ModularDeadline
