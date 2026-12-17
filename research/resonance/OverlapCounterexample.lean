import Lean

/-! Actual overlapping composite constraints: the positive signed prefix
is a concrete counterexample, independent of the algebraic mixture model. -/
set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.OverlapCounterexample

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

def allowed (n : Nat) : Bool :=
  n % 6 != 0 && n % 10 != 0 && n % 15 != 0

def survivorCount : Nat :=
  sumN (fun n => if allowed n then 1 else 0) 30

def jointCount (d : Nat) : Nat :=
  sumN (fun n => if allowed n && allowed (n+d) then 1 else 0) 30

def prefixJoint (H : Nat) : Nat :=
  sumN (fun d => jointCount (d+1)) H

/-- Exact actual cyclic residue counts for the first six positive gaps. -/
theorem overlap_counts :
    survivorCount = 22 ∧
    (List.range 6).map (fun i => jointCount (i+1)) = [14,16,16,16,16,19] ∧
    prefixJoint 6 = 97 := by
  decide +kernel

/-- In normalized units the signed prefix is +3/242. This strict natural
number inequality is its denominator-cleared exact certificate. -/
theorem actual_composite_positive_prefix :
    6 * survivorCount * survivorCount < 30 * prefixJoint 6 := by
  decide +kernel

#print axioms overlap_counts
#print axioms actual_composite_positive_prefix

end Erdos460.OverlapCounterexample
