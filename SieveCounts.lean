module
public import Mathlib

@[expose] public section
open scoped BigOperators
namespace Erdos460.SieveCounts

/-- Allowed residues for one offset in a modulus q. -/
def oneAllowed (q d : ℕ) : Finset ℕ :=
  (Finset.range q).erase (d % q)

/-- Allowed residues for both offsets in a modulus q. -/
def twoAllowed (q d e : ℕ) : Finset ℕ :=
  (oneAllowed q d).erase (e % q)

theorem card_oneAllowed {q d : ℕ} (hq : 0 < q) :
    (oneAllowed q d).card = q-1 := by
  unfold oneAllowed
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt d hq)),
    Finset.card_range]

theorem card_twoAllowed {q d e : ℕ} (hq : 0 < q) :
    (twoAllowed q d e).card = if d%q = e%q then q-1 else q-2 := by
  unfold twoAllowed
  by_cases h : d%q = e%q
  · rw [if_pos h, ← h]
    have hnot : d % q ∉ oneAllowed q d := by
      unfold oneAllowed
      exact Finset.notMem_erase _ _
    rw [Finset.erase_eq_of_notMem hnot]
    exact card_oneAllowed hq
  · rw [if_neg h]
    have hm : e%q ∈ oneAllowed q d := by
      unfold oneAllowed
      exact Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_range.mpr (Nat.mod_lt e hq)⟩
    rw [Finset.card_erase_of_mem hm, card_oneAllowed hq]
    omega

/-- The entire product space of independent residue assignments.
For pairwise coprime moduli, CRT identifies this space with residues
modulo the product. No primality is needed for the local counts. -/
def assignments (Q : Finset ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset (fun q : Q ↦ Finset.range q.val)

def surviveOne (Q : Finset ℕ) (d : ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset (fun q : Q ↦ oneAllowed q.val d)

def surviveTwo (Q : Finset ℕ) (d e : ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset (fun q : Q ↦ twoAllowed q.val d e)

theorem card_assignments (Q : Finset ℕ) :
    (assignments Q).card = ∏ q : Q, q.val := by
  simp [assignments, Fintype.card_piFinset]

theorem card_surviveOne (Q : Finset ℕ) (d : ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) :
    (surviveOne Q d).card = ∏ q : Q, (q.val-1) := by
  rw [surviveOne, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro q _
  exact card_oneAllowed (hQ q.val q.property)

theorem card_surviveTwo (Q : Finset ℕ) (d e : ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) :
    (surviveTwo Q d e).card =
      ∏ q : Q, (if d%q.val = e%q.val then q.val-1 else q.val-2) := by
  rw [surviveTwo, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro q _
  exact card_twoAllowed (hQ q.val q.property)

theorem surviveTwo_eq_inter (Q : Finset ℕ) (d e : ℕ) :
    surviveTwo Q d e = surviveOne Q d ∩ surviveOne Q e := by
  classical
  ext x
  simp only [surviveTwo, surviveOne, Fintype.mem_piFinset,
    Finset.mem_inter, twoAllowed, oneAllowed, Finset.mem_erase]
  constructor
  · intro h
    exact ⟨fun q ↦ (h q).2, fun q ↦ ⟨(h q).1, (h q).2.2⟩⟩
  · rintro ⟨hd,he⟩ q
    exact ⟨(he q).1, hd q⟩

/-- Noncoincident residue classes have negative pair correlation. -/
theorem noncoincident_local (q : ℝ) (hq : 2 ≤ q) :
    q*(q-2) ≤ (q-1)^2 := by nlinarith

/-- Coincident residue classes have the precise positive factor
q/(q-1); this is the denominator-cleared local identity. -/
theorem coincident_local (q : ℝ) :
    q*(q-1) = (q-1)*q := by ring

/-- Telescoping majorant for the divisor-product expansion. -/
theorem telescoping_reciprocal (j : ℝ) (hj : 1 < j) :
    1/(j*(j-1)) = 1/(j-1)-1/j := by
  have hj0 : j ≠ 0 := by linarith
  have hj1 : j-1 ≠ 0 := by linarith
  field_simp
  <;> ring

end Erdos460.SieveCounts
