module
public import GreedyShiftSharp

@[expose] public section

/-! Native prefix periodicity transports the actual sharp factor-three
witness to arbitrarily late endpoints in both greedy conventions.
The shell remains fixed; this is not a growing-shell or divergence result. -/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftBudget

theorem primes_through_nine_divide_210 (p : ℕ)
    (hp : p.Prime) (h : p≤9) : p ∣ 210 := by
  interval_cases p <;> norm_num at *

theorem progression_prefix {b : Bool} {k : ℕ} {A : Finset ℕ}
    (hG : Greedy b (43+210*k) A) {a : ℕ} (ha : 0<a) (ha9 : a≤9) :
    43-a ∈ witnessA ↔ 43+210*k-a ∈ A := by
  have hQ : ∀ p : ℕ, p.Prime → p≤9 → p ∣ 210*k :=
    fun p hp h => dvd_mul_of_dvd_left (primes_through_nine_divide_210 p hp h) k
  have hpat := prime_pattern_add (n := 43) (D := 9) (by decide) hQ
  exact greedy_offsets_of_pattern (by decide : 9<43) (by omega)
    (witness_greedy b) hG hpat a ha ha9

theorem progression_mass {b : Bool} {k : ℕ} {A : Finset ℕ}
    (hG : Greedy b (43+210*k) A) :
    selectedWeight (43+210*k) A (Icc 3 9) = (1:ℝ)/6 := by
  have h : selectedWeight (43+210*k) A (Icc 3 9) =
      selectedWeight 43 witnessA (Icc 3 9) := by
    unfold selectedWeight
    apply sum_congr rfl
    intro a ha
    have hb := mem_Icc.mp ha
    have hmem := progression_prefix hG (by omega : 0<a) hb.2
    by_cases hsel : 43+210*k-a ∈ A
    · have hs' := hmem.mpr hsel
      simp [hsel,hs']
    · have hs' : 43-a ∉ witnessA := fun hx => hsel (hmem.mp hx)
      simp [hsel,hs']
  exact h.trans witness_mass

theorem progression_disagreements {b : Bool} {k : ℕ} {A : Finset ℕ}
    (hG : Greedy b (43+210*k) A) :
    ∀ a∈witnessD, (43+210*k-a ∈ A ∧ 43+210*k-(a+3) ∉ A) ∨
      (43+210*k-(a+3) ∈ A ∧ 43+210*k-a ∉ A) := by
  intro a ha
  have hb := mem_Icc.mp (witness_disagreements.1 ha)
  rw [← progression_prefix hG (by omega : 0<a) (by omega : a≤9),
    ← progression_prefix hG (by omega : 0<a+3) (by omega : a+3≤9)]
  exact witness_disagreements.2 a ha

/-- The strict sharp lower test survives at every point of the progression. -/
theorem progression_tariff_sharp {b : Bool} {k : ℕ} {A : Finset ℕ}
    (hG : Greedy b (43+210*k) A) {c : ℝ} (hc : c<3) :
    c*selectedWeight (43+210*k) A (Icc 3 9) <
      ∑ a∈witnessD, (1:ℝ)/a := by
  rw [progression_mass hG,witness_defect]
  linarith

/-- Even eventual uniform improvement at fixed shell L=h=3 fails.
The endpoint grows, but the shell does not. -/
theorem arbitrarily_late_tariff_sharp (b : Bool) {c : ℝ} (hc : c<3) (K : ℕ) :
    ∃ n≥K, ∃ A D : Finset ℕ, Greedy b n A ∧ D⊆Icc 3 6 ∧
      (∀ a∈D, (n-a ∈ A ∧ n-(a+3) ∉ A) ∨
        (n-(a+3) ∈ A ∧ n-a ∉ A)) ∧
      c*selectedWeight n A (Icc 3 9) < ∑ a∈D, (1:ℝ)/a := by
  obtain ⟨A,hG⟩ := greedy_exists b (43+210*K)
  exact ⟨43+210*K,by omega,A,witnessD,hG,witness_disagreements.1,
    progression_disagreements hG,progression_tariff_sharp hG hc⟩

end Erdos460.GreedyShiftBudget

#print axioms Erdos460.GreedyShiftBudget.primes_through_nine_divide_210
#print axioms Erdos460.GreedyShiftBudget.progression_prefix
#print axioms Erdos460.GreedyShiftBudget.progression_mass
#print axioms Erdos460.GreedyShiftBudget.progression_disagreements
#print axioms Erdos460.GreedyShiftBudget.progression_tariff_sharp
#print axioms Erdos460.GreedyShiftBudget.arbitrarily_late_tariff_sharp
