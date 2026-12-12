# Executable causal cut
Parent 4aa543d6e419f12126d103769664bde42d6c2f70.
Core Lean 4.36.0, no Mathlib dependency.
scan implements greedy coprimality selection for arbitrary candidate lists.
For anchored increasing prefixes initialize used=[0] and todo=[1,...,X].
scan_cover proves every candidate below n is either selected or shares
a nontrivial divisor with a final selected mark. scan_rejection retains
an actual earlier-state witness across the entire remaining scan.
fresh_iff gives exact local acceptance; new_disjoint gives divisor novelty.
No ordering hypothesis is needed for the cover theorem; chronological
interpretation requires increasing input. No analytic amortization or
divergence claim. The cover uses divisors, not explicitly prime factors.
Replay: lean -DwarningAsError=true research/causal-cut/Cut.lean

## Unique ownership extension
scan_compatible preserves pairwise coprimality. unique_divisor proves
each nontrivial divisor has at most one distinct owner offset.
anchored_unique excludes positive ownership of anchor divisors.
persistent_unique_witness combines chronological rejection with
unique ownership in the final scan. This does not assert a unique
choice of witness divisor, or bound its reciprocal weight.

## Definition-first specification
Anchored implements the exact strict anchored offset scan; Middle filters
Y<a and a*a<n. weight uses exact rational arithmetic, excluding zero.
Diverges is the all-input target. MiddleTarget and MiddleCountertarget
are separate primorial propositions. primeTest is executable trial
division; equivalence to a library prime predicate has not been proved.
resource_spec and resource_update certify the resource semantics using
all nontrivial divisors (equivalent to coprimality), not a formal prime
factorization theorem. No asymptotic theorem is claimed.
