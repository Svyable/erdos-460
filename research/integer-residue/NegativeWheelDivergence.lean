import NegativeWheelNormalize
import IntegerResidueDivergence

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.NegativeWheel
open Acquisition IntegerResidue
open scoped BigOperators

/-- A finite reciprocal-prime bill is paid by distinct actual positive owners.
The wheel is billed once: shared prime labels are not counted as new owners. -/
theorem prime_mass_le_wheel_cost {n r M D : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) (hw : Agreement n r M D) (hr : 0 < r)
    (hn : D < n) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ r < p ∧ M < p ∧ M*p ≤ D) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ (M : ℝ) * realCost n S := by
  classical
  have hmem (p : ℕ) (hp : p ∈ P) :
      0 < owner n S p ∧ owner n S p < n ∧ S (owner n S p) := by
    obtain ⟨hpp,hrp,hMp,hpD⟩ := hP p hp
    obtain ⟨k,hs,he0,hen,_,_,_,_⟩ :=
      canonical_owner hg hw hr ((prime_iff_nat p).mpr hpp) hrp hMp hpD hn
    exact ⟨he0,hen,hs⟩
  have hi : Set.InjOn (owner n S) (P : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨hpp,hrp,hMp,hpD⟩ := hP p hp
    obtain ⟨hqp,hrq,hMq,hqD⟩ := hP q hq
    exact canonical_owner_injective hg hw hr
      ((prime_iff_nat p).mpr hpp) ((prime_iff_nat q).mpr hqp)
      hrp hrq hMp hMq hpD hqD hn he
  have htransport := finite_prime_transport P (owner n S) hi hmem
  have hcomp : (∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∑ p ∈ P, (M : ℝ) * (1 / (owner n S p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpp,hrp,hMp,hpD⟩ := hP p hp
    obtain ⟨k,_,he0,_,_,_,_,heb⟩ :=
      canonical_owner hg hw hr ((prime_iff_nat p).mpr hpp) hrp hMp hpD hn
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have he0' : (0 : ℝ) < owner n S p := by exact_mod_cast he0
    have hcap : owner n S p ≤ M*p := le_trans heb (Nat.sub_le _ _)
    have hcap' : (owner n S p : ℝ) ≤ (M : ℝ) * (p : ℝ) := by
      exact_mod_cast hcap
    rw [mul_one_div]
    exact (div_le_div_iff₀ hp0 he0').mpr (by simpa using hcap')
  rw [← Finset.mul_sum] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_left htransport (Nat.cast_nonneg M))

/-- Full threshold escape on the same endpoints for any fixed negative
integer residue and fixed exceptional wheel.  The classical divergence of
prime reciprocals is imported through prime_tail_supply; there is no
averaging, sieve estimate, or unproved asymptotic premise. -/
theorem negative_wheel_escape (r M : ℕ) (hr : 0 < r) (hM : 0 < M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ S : ℕ → Prop,
      Greedy n S → Agreement n r M D → C < realCost n S := by
  classical
  obtain ⟨P,hP,hmass⟩ := prime_tail_supply (max r M) ((M : ℝ)*C)
  let D := M * P.sup id
  refine ⟨D,?_⟩
  intro n hn S hg hw
  have hbounds : ∀ p ∈ P, Nat.Prime p ∧ r < p ∧ M < p ∧ M*p ≤ D := by
    intro p hp
    obtain ⟨hpp,hcut⟩ := hP p hp
    refine ⟨hpp,lt_of_le_of_lt (le_max_left r M) hcut,
      lt_of_le_of_lt (le_max_right r M) hcut,?_⟩
    exact Nat.mul_le_mul_left M (Finset.le_sup (f := id) hp)
  have hbill := prime_mass_le_wheel_cost hg hw hr hn P hbounds
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hprod : (M : ℝ)*C < (M : ℝ)*realCost n S := hmass.trans_le hbill
  nlinarith

/-- The same escape theorem in the repository's translated-mark convention.
Offset zero is excluded by translated_weight_eq; every charged mark remains
strictly below the endpoint. -/
theorem translated_negative_wheel_escape (r M : ℕ)
    (hr : 0 < r) (hM : 0 < M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      TranslatedGreedy n (fun m => m ∈ A) →
      Agreement n r M D → C < translatedWeight n A := by
  obtain ⟨D,hD⟩ := negative_wheel_escape r M hr hM C
  refine ⟨D,?_⟩
  intro n hn A hg hw
  rw [← translated_weight_eq hg]
  exact hD n hn _ (translated_to_greedy hg) hw


/-- The finite bill also holds when the exceptional prime residues are
arbitrary. Normalize the wheel at this same n; its size can only decrease. -/
theorem prime_mass_le_weak_wheel_cost {n r M D : ℕ} {S : ℕ → Prop}
    (hg : Greedy n S) (hw : WeakAgreement n r M D) (hr : 0 < r)
    (hn : D < n) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ r < p ∧ M < p ∧ M*p ≤ D) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ (M : ℝ) * realCost n S := by
  classical
  obtain ⟨K,hKM,hwK⟩ := agreement_normalize hw hr
  have hPK : ∀ p ∈ P, Nat.Prime p ∧ r < p ∧ K < p ∧ K*p ≤ D := by
    intro p hp
    obtain ⟨hpp,hrp,hMp,hpD⟩ := hP p hp
    exact ⟨hpp,hrp,lt_of_le_of_lt hKM hMp,
      le_trans (Nat.mul_le_mul_right p hKM) hpD⟩
  have hbill := prime_mass_le_wheel_cost hg hwK hr hn P hPK
  have hcost : 0 ≤ realCost n S := by
    unfold realCost
    positivity
  have hKM' : (K : ℝ) ≤ M := by exact_mod_cast hKM
  exact hbill.trans (mul_le_mul_of_nonneg_right hKM' hcost)

/-- Full uniform threshold escape allowing arbitrary residues at every
prime dividing the fixed M. The endpoints retain the actual anchored scan
and the full positive reciprocal cost. -/
theorem negative_finite_exception_escape (r M : ℕ)
    (hr : 0 < r) (hM : 0 < M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ S : ℕ → Prop,
      Greedy n S → WeakAgreement n r M D → C < realCost n S := by
  classical
  obtain ⟨P,hP,hmass⟩ := prime_tail_supply (max r M) ((M : ℝ)*C)
  let D := M * P.sup id
  refine ⟨D,?_⟩
  intro n hn S hg hw
  have hbounds : ∀ p ∈ P, Nat.Prime p ∧ r < p ∧ M < p ∧ M*p ≤ D := by
    intro p hp
    obtain ⟨hpp,hcut⟩ := hP p hp
    refine ⟨hpp,lt_of_le_of_lt (le_max_left r M) hcut,
      lt_of_le_of_lt (le_max_right r M) hcut,?_⟩
    exact Nat.mul_le_mul_left M (Finset.le_sup (f := id) hp)
  have hbill := prime_mass_le_weak_wheel_cost hg hw hr hn P hbounds
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hprod : (M : ℝ)*C < (M : ℝ)*realCost n S := hmass.trans_le hbill
  nlinarith

theorem translated_negative_finite_exception_escape (r M : ℕ)
    (hr : 0 < r) (hM : 0 < M) (C : ℝ) :
    ∃ D : ℕ, ∀ n > D, ∀ A : Finset ℕ,
      TranslatedGreedy n (fun m => m ∈ A) →
      WeakAgreement n r M D → C < translatedWeight n A := by
  obtain ⟨D,hD⟩ := negative_finite_exception_escape r M hr hM C
  refine ⟨D,?_⟩
  intro n hn A hg hw
  rw [← translated_weight_eq hg]
  exact hD n hn _ (translated_to_greedy hg) hw

end Erdos460.NegativeWheel

#print axioms Erdos460.NegativeWheel.prime_mass_le_wheel_cost
#print axioms Erdos460.NegativeWheel.negative_wheel_escape
#print axioms Erdos460.NegativeWheel.translated_negative_wheel_escape

#print axioms Erdos460.NegativeWheel.prime_mass_le_weak_wheel_cost
#print axioms Erdos460.NegativeWheel.negative_finite_exception_escape
#print axioms Erdos460.NegativeWheel.translated_negative_finite_exception_escape
