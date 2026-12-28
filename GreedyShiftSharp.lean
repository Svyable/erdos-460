module
public import GreedyUniformShell
public import GreedyScan

@[expose] public section

/-! The sharp pointwise tariff is already attained by the actual
greedy scan in both conventions, not just arbitrary subsets. -/

open scoped BigOperators
open Finset
namespace Erdos460.GreedyShiftBudget

def witnessA : Finset ℕ := {42,41,37,31,29,25,23,19,17,13,11,1}
def witnessD : Finset ℕ := {3,6}

theorem witness_greedy (b : Bool) : Greedy b 43 witnessA := by
  have hsub : witnessA ⊆ Ico 1 43 := by decide
  have hpair : ∀ x∈witnessA, ∀ y∈witnessA, x≠y → Nat.Coprime x y := by
    decide
  have hzero : ∀ x∈witnessA, Nat.Coprime x 43 := by decide
  have hmax : ∀ x∈Ico 1 43, (∀ y∈witnessA, x<y → Nat.Coprime x y) →
      x∈witnessA := by decide
  exact ⟨⟨hsub,hpair⟩,fun x hx _ => hzero x hx,fun x hx _ h => hmax x hx h⟩

theorem witness_scan (b : Bool) : scan b 43 42 = witnessA :=
  scan_eq_greedy (witness_greedy b)

theorem witness_disagreements :
    witnessD ⊆ Icc 3 6 ∧
    (∀ a∈witnessD, (43-a ∈ witnessA ∧ 43-(a+3) ∉ witnessA) ∨
      (43-(a+3) ∈ witnessA ∧ 43-a ∉ witnessA)) := by
  decide

theorem witness_mass : selectedWeight 43 witnessA (Icc 3 9) = (1:ℝ)/6 := by
  have h : (Icc 3 9 : Finset ℕ) = {3,4,5,6,7,8,9} := by decide
  rw [h]
  norm_num [selectedWeight,witnessA]

theorem witness_defect : ∑ a∈witnessD, (1:ℝ)/a = (1:ℝ)/2 := by
  norm_num [witnessD]

/-- Every constant smaller than three fails even for an exact greedy
scan with positive integer offsets and the dyadic shell/shift L=3. -/
theorem actual_tariff_sharp (b : Bool) {c : ℝ} (hc : c<3) :
    ∃ A D : Finset ℕ, Greedy b 43 A ∧ D⊆Icc 3 6 ∧
      (∀ a∈D, (43-a ∈ A ∧ 43-(a+3) ∉ A) ∨
        (43-(a+3) ∈ A ∧ 43-a ∉ A)) ∧
      c*selectedWeight 43 A (Icc 3 9) < ∑ a∈D, (1:ℝ)/a := by
  refine ⟨witnessA,witnessD,witness_greedy b,witness_disagreements.1,
    witness_disagreements.2,?_⟩
  rw [witness_mass,witness_defect]
  linarith

end Erdos460.GreedyShiftBudget

#print axioms Erdos460.GreedyShiftBudget.witness_scan
#print axioms Erdos460.GreedyShiftBudget.witness_greedy
#print axioms Erdos460.GreedyShiftBudget.witness_disagreements
#print axioms Erdos460.GreedyShiftBudget.witness_mass
#print axioms Erdos460.GreedyShiftBudget.witness_defect
#print axioms Erdos460.GreedyShiftBudget.actual_tariff_sharp
