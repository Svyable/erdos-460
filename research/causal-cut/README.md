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

## Prefix invariant
scan_append certifies composition of consecutive scan segments.
Consumed resources are monotone across arbitrary extensions.
scan_resource_cover says every processed translate other than 1 has
a nontrivial divisor consumed by the end of its prefix.
cut_fresh_exclusion proves no such translate can be fresh again
at any subsequent cut. These are exact finite invariants; they
do not bound the cost of acquiring the covering resources.

## Minimum saturation cost reduction
Admissible covers contain the anchor, are pairwise coprime, use only
candidate offsets and saturate every nonunit translate.
CostFloor avoids infimum machinery: every admissible list must exceed C.
greedy_admissible and cost_transfer certify the finite reduction.
full_floor_reduction certifies FullFloorDiverges -> Diverges.
This is a relaxation: chronological first acquisition is not required.
It is not known here whether the relaxed lower bound holds. In particular
a full-range cover can use offsets n-p for every prime p<n not dividing n,
plus the anchor, so the relaxation must be stress-tested against prime
translates before pursuing an asymptotic lower bound.

## Chronological characterization
ValidTrace describes local decisions; WitnessTrace replaces negative
decisions by explicit earlier divisor witnesses. trace_exact and
witness_trace_exact prove soundness against the executable scan.
trace_exists proves existence of a valid trace for every candidate list.
This restores causality lost by the saturation relaxation. It is a
certificate format, not an asymptotic estimate. The full-range relaxed
cover is suspect: averaging the cost of the prime-translate cover over
n in [N,2N] gives O(1), by the prime counting upper bound and the
harmonic sum bound. Thus the relaxed full-floor divergence is false
in ordinary mathematics; this analytic obstruction is not Lean checked.

## Complete logical bridge
witness_exists establishes completeness for bounded candidate lists.
trace_divergence_equiv proves the all-input witness formulation is
equivalent to the anchored divergence target. trace_middle_equiv
does the same for the middle-band target for any primorial function.
These are unconditional logical equivalences, not proofs of divergence.
The remaining quantitative obligation is a uniform lower bound on
the weight of actual chronological traces. Primorial-only divergence
does not imply all-input divergence. The offset-to-original-statement
translation and analytic middle-band estimates remain uncertified here.

## Arithmetic attack: forced rough translates
Every earlier collision divisor divides the offset gap, hence is at
most the current offset. forced_rough_step certifies unconditional
acceptance of a translate with no nontrivial divisor <= its offset.
forced_by_local_factor generalizes this to a single fresh factor
containing every possible small collision divisor.
The direct rough-number lane cannot simply invoke random sieve density:
for b>sqrt(n), nonunit rough translates are necessarily prime, and
for subpolynomial b the required pointwise short interval estimates
are not supplied by standard global prime counts. No uniform harmonic
lower bound is proved. This isolates a sufficient arithmetic source
of forced owners, independent of the rejection assignment.

rough_global and rough_anchored certify global membership of every
rough offset, not yet the weighted inequality. For n divisible by
every integer <= K, offsets 2..K cannot be rough. This does not
bound the remaining tail and is not a counterexample.

## Integer-scaled cost
scaledWeight uses floor(K/a) for positive offsets. Its append,
single-member lower bound and filter monotonicity are certified.
rough_scaled_lower transfers a forced offset to this integer cost.
This is not yet the aggregate rough-set rational weight inequality,
nor an asymptotic estimate.

## Certified local-factor deadlines and product-capacity separation

Branch: `research/factor-deadline-20261211`.

A new arithmetic certificate for an actual prefix candidate `b` and
factor `p >= 2` of `n-b` is

    every g | (n-b) with 2 <= g <= b satisfies p | g.

If `p` was already consumed, it has an earlier owner. Otherwise no
earlier candidate can block `b`, since any common divisor divides
the positive offset gap and hence is at most `b`; this would force
the unconsumed `p` to divide an earlier translate. Thus `b` must
be accepted, acquiring `p`. This yields an **actual acquired owner
c <= b**; it does not require computing that owner. When `p` does
not divide `n`, the owner is nonzero and certifies

    floor(K/b) <= scaledWeight K (Anchored n).

For two such deadlines `(p,b1)`, `(q,b2)`, if
`Nat.Coprime p q` and `p*q > n`, the owners cannot coincide:
otherwise `p*q | (n-c)` with `0 < n-c <= n`. Therefore the two
integer-scaled costs can be summed without charging one accepted
owner twice:

    floor(K/b1) + floor(K/b2) <= scaledWeight K (Anchored n)

provided `p, q` are not already owned by the zero anchor.
This is formalized as `separated_factor_deadline_scaled_cost`.

Independent `deadline_replay.py` checks exact greedy sequences for
`n=3..240`, small divisor certificates, owner deadlines, and
separated pairs. It also reports a shared-owner case when the
product barrier does not apply. Reproduce with:

    python3 research/causal-cut/deadline_replay.py
    ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true research/causal-cut/Cut.lean

This Lean work certifies a factor-deadline mechanism anticipated
in `research/UnifiedOwnerCover.md`; it is not a new proof of
the analytic prime supply or a claimed solution. In particular,
many distinct prime deadlines below sqrt(n) can still share one
owner: the unresolved mass-transfer problem is to control that
multiplicity across enough scales to force an unbounded sum.
Chojecki's rough-offset sufficient condition is also previously
documented in the Erdős #460 discussion; no novelty is claimed for it.
