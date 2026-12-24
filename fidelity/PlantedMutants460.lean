/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import FidelityChecks460

/-!
# Erdős #460: planted wrong definitions

Referee step: test the tests.  Each mutant changes one clause of the FC definitions into
a plausible misreading of the source.  Every non-equivalent mutant must fail at least one
frozen test, and does (`*_rejected`).  Mutants that cannot be caught because they are
equivalent to the FC definition are proved equivalent in `FidelityLemmas460`.

| mutant | misreading | caught at |
|---|---|---|
| `selLast` | test only against the last selected value | n = 4, main |
| `selOnA` | test gcd(a_k, a_i) instead of gcd(n - a_k, n - a_i) | n = 3, main |
| `selFlip` | the two conventions swapped | n = 4 |
| `selLe` | scan and sum over 0 < a_i ≤ n | n = 1 |
| `properLtB` | part (ii) with a prime p < a_i | n = 4, [ErGr80] only |
| `properDvdAB` | part (ii) with p ∣ a_i instead of p ∣ n - a_i | n = 3 |
| `polarityFlip` | part (ii) and part (iii) swapped | n = 2 |
| weight `1/(n - a)` | reciprocal of the translate | n = 5 |
-/

open FCReference.Erdos460

namespace Fidelity460.Mutant

/-- Misreading: an admissibility test against the most recent value only.
The second component carries the most recent selected value (if any). -/
def greedyPrefixLastAux (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ × Option ℕ
  | 0 => if includeZero then ({0}, some 0) else (∅, none)
  | t + 1 =>
      let p := greedyPrefixLastAux includeZero n t
      let ok : Bool := t + 1 == 1 || match p.2 with
        | none => true
        | some b => Nat.gcd (n - (t + 1)) (n - b) == 1
      if ok then (insert (t + 1) p.1, some (t + 1)) else p

def greedyPrefixLast (includeZero : Bool) (n t : ℕ) : Finset ℕ :=
  (greedyPrefixLastAux includeZero n t).1

/-- Misreading: coprimality of the values instead of the translates. -/
def greedyPrefixOnA (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefixOnA includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (t + 1) b
      then insert (t + 1) s else s

def selLast : Candidate where
  sel b n := (greedyPrefixLast b n (n - 1)).filter (fun a => 0 < a ∧ a < n)
  properB := fcProperB

def selOnA : Candidate where
  sel b n := (greedyPrefixOnA b n (n - 1)).filter (fun a => 0 < a ∧ a < n)
  properB := fcProperB

/-- Misreading: the convention flag inverted. -/
def selFlip : Candidate where
  sel b n := selected (!b) n
  properB := fcProperB

/-- Misreading: the truncation `a_i < n` relaxed to `a_i ≤ n`. -/
def selLe : Candidate where
  sel b n := (greedyPrefix b n n).filter (fun a => 0 < a ∧ a ≤ n)
  properB := fcProperB

/-- Misreading: a prime strictly below `a_i`. -/
def properLtB (n a : ℕ) : Bool :=
  (List.range a).any fun p => decide (Nat.Prime p) && (n - a) % p == 0

/-- Misreading: the prime divides `a_i` rather than `n - a_i`. -/
def properDvdAB (_n a : ℕ) : Bool :=
  (List.range (a + 1)).any fun p => decide (Nat.Prime p) && a % p == 0

def properLt : Candidate where
  sel := selected
  properB := properLtB

def properDvdA : Candidate where
  sel := selected
  properB := properDvdAB

/-- Misreading: the part (ii) / part (iii) split with its polarity reversed. -/
def polarityFlip : Candidate where
  sel := selected
  properB n a := !fcProperB n a

theorem selLast_rejected : passes selLast = false := by decide +kernel
theorem polarityFlip_rejected : passes polarityFlip = false := by decide +kernel
theorem selOnA_rejected : passes selOnA = false := by decide +kernel
theorem selFlip_rejected : passes selFlip = false := by decide +kernel
theorem selLe_rejected : passes selLe = false := by decide +kernel
theorem properLt_rejected : passes properLt = false := by decide +kernel
theorem properDvdA_rejected : passes properDvdA = false := by decide +kernel

/-- Misreading: the weight `1 / (n - a_i)` of the translate. -/
theorem weight_translate_rejected :
    passesTotals fcCandidate (fun n a => (1 : ℚ) / ((n - a : ℕ) : ℚ)) = false := by
  decide +kernel

/-! The `p < a_i` mutant is caught only by rows of the [ErGr80] convention: in the main
convention it agrees with the FC predicate on every selected value
(`FidelityLemmas460.properLt_iff_proper_of_mem_selected_true`).  Tests on
`properSum true` alone cannot see it. -/

end Fidelity460.Mutant

#print axioms Fidelity460.Mutant.selLast_rejected
#print axioms Fidelity460.Mutant.polarityFlip_rejected
#print axioms Fidelity460.Mutant.selOnA_rejected
#print axioms Fidelity460.Mutant.selFlip_rejected
#print axioms Fidelity460.Mutant.selLe_rejected
#print axioms Fidelity460.Mutant.properLt_rejected
#print axioms Fidelity460.Mutant.properDvdA_rejected
#print axioms Fidelity460.Mutant.weight_translate_rejected
