import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A finite wheel charge for severely delayed labels. No distributional
assumptions on the prime offsets or the endpoint. -/
open Finset
namespace Erdos460.Chronology

def wheelResidues (W b s q : ℕ) : Finset ℕ :=
  (range W).filter fun j => W.Coprime (b-s+2*q*j)

theorem wheel_residue_card {W b s q : ℕ}
    (hW : 0<W) (co : W.Coprime (2*q)) :
    (wheelResidues W b s q).card ≤ W.totient := by
  let R := wheelResidues W b s q
  let f := fun j : ℕ => (b-s+2*q*j)%W
  have inj : Set.InjOn f (R : Set ℕ) := by
    intro i hi j hj e
    have c : (b-s+2*q*i) ≡ (b-s+2*q*j) [MOD W] := e
    have v := Nat.ModEq.cancel_left_of_coprime co
      (Nat.ModEq.add_left_cancel' (b-s) c)
    unfold Nat.ModEq at v
    have a := mem_range.mp (mem_filter.mp hi).1
    have b := mem_range.mp (mem_filter.mp hj).1
    rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at v
  have sub : R.image f ⊆ (range W).filter (fun j => W.Coprime j) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW),?_⟩
    exact ((ZMod.coprime_mod_iff_coprime _ _).mpr (mem_filter.mp hi).2.symm).symm
  rw [Nat.totient_eq_card_coprime,← Finset.card_image_of_injOn inj]
  exact card_le_card sub

theorem periodic_wheel_count (P R : Finset ℕ) (W J : ℕ) (_hW : 0<W)
    (rows : ∀ j∈P, j≤J ∧ j%W∈R) :
    P.card ≤ R.card*(J/W+1) := by
  let f := fun j : ℕ => (j%W,j/W)
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro i _ j _ e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change i%W=j%W at e1
    change i/W=j/W at e2
    calc
      i = i%W+W*(i/W) := (Nat.mod_add_div _ _).symm
      _ = j%W+W*(j/W) := by rw [e1,e2]
      _ = j := Nat.mod_add_div _ _
  have sub : P.image f ⊆ R.product (range (J/W+1)) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    refine mem_product.mpr ⟨(rows j hj).2, mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (rows j hj).1)
  rw [← Finset.card_image_of_injOn inj]
  simpa using card_le_card sub

/-- Wheel charge for all actual prime returns in a time window. The wheel
is chosen coprime to the return step, and is smaller than each prime. -/
theorem finite_wheel_charge (P : Finset ℕ) (W b s q J T : ℕ)
    (hW : 0<W) (hb : 0<b) (hq : 0<q) (_hs : s≤b)
    (co : W.Coprime (2*q)) (window : 2*q*J ≤ (T-1)*b)
    (rows : ∀ j∈P, j≤J ∧ W < b-s+2*q*j ∧ (b-s+2*q*j).Prime) :
    (∑ j∈P, (q:ℝ)/((b:ℝ)+2*(q:ℝ)*(j:ℝ))) ≤
    ((W.totient:ℝ)/(W:ℝ))*((T-1:ℕ):ℝ)/2 + (W:ℝ)*(q:ℝ)/(b:ℝ) := by
  let R := wheelResidues W b s q
  have rc : R.card ≤ W.totient := wheel_residue_card hW co
  have rp : ∀ j∈P, j≤J ∧ j%W∈R := by
    intro j hj
    obtain ⟨jl,lo,pr⟩ := rows j hj
    have cop : W.Coprime (b-s+2*q*j) := by
      apply Nat.Coprime.symm
      exact pr.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd hW d
        omega)
    have e : (b-s+2*q*(j%W)) ≡ (b-s+2*q*j) [MOD W] := by
      have t : j%W ≡ j [MOD W] := by simp [Nat.ModEq]
      exact (t.mul_left (2*q)).add_left (b-s)
    refine ⟨jl,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW),?_⟩⟩
    unfold Nat.Coprime at *
    rw [Nat.gcd_comm W _,Nat.ModEq.gcd_eq e,Nat.gcd_comm]
    exact cop
  have card := (periodic_wheel_count P R W J hW rp).trans (Nat.mul_le_mul_right _ rc)
  have cap : (P.card:ℝ) ≤ (W.totient:ℝ)*((J:ℝ)/(W:ℝ)+1) := by
    have floor : (↑(J/W):ℝ) ≤ (J:ℝ)/(W:ℝ) := by
      apply (le_div_iff₀ (by positivity : 0<(W:ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self J W
    exact (by exact_mod_cast card : (P.card:ℝ) ≤ (W.totient:ℝ)*((↑(J/W):ℝ)+1)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have cap2 : (J:ℝ)*(q:ℝ)/(b:ℝ) ≤ ((T-1:ℕ):ℝ)/2 := by
    have win : 2*(q:ℝ)*(J:ℝ) ≤ ((T-1:ℕ):ℝ)*(b:ℝ) := by exact_mod_cast window
    apply (div_le_div_iff₀ (by positivity : 0<(b:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
    nlinarith
  calc
    _ ≤ ∑ _j∈P, (q:ℝ)/(b:ℝ) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show 0≤2*(q:ℝ)*(j:ℝ) by positivity])
    _ = (P.card:ℝ)*((q:ℝ)/(b:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (W.totient:ℝ)*((J:ℝ)/(W:ℝ)+1)*((q:ℝ)/(b:ℝ)) :=
      mul_le_mul_of_nonneg_right cap (by positivity)
    _ = ((W.totient:ℝ)/(W:ℝ))*((J:ℝ)*(q:ℝ)/(b:ℝ))+
        (W.totient:ℝ)*(q:ℝ)/(b:ℝ) := by ring
    _ ≤ ((W.totient:ℝ)/(W:ℝ))*(((T-1:ℕ):ℝ)/2)+(W:ℝ)*(q:ℝ)/(b:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left cap2 (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.totient_le W : (W.totient:ℝ) ≤ W) (by positivity)) (by positivity))
    _ = _ := by ring

end Erdos460.Chronology
#print axioms Erdos460.Chronology.wheel_residue_card
#print axioms Erdos460.Chronology.periodic_wheel_count
#print axioms Erdos460.Chronology.finite_wheel_charge
