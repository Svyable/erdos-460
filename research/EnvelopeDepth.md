# Finalization gate: alternating arithmetic envelope depth

Base c01b29cc932ae8f8bd125f2d5920e0679a4d461d (merged PR #69).
Previous isolated envelope branch 33768b8bec7b22b89bc292a52c9cd0900058139f.
Live PR #43 82acd0e2fa29b1be0364152957af6201ddd0c2ab.
No modification of other branches, no external submission or merge.

## Retire the positive small-excess gate

PR #43's new research/DelayObstruction.md gives a written analytic
obstruction on exact primorials. It localizes the simultaneous-prefix
prime-cover supply to p>2^ceil(Y^(3/4)); for every assignment the
reciprocal mass there is >=c log Y. Its upper sieve on floor(n/p)
uses Suzuki's unconditional exponential-sum estimate over primes,
and gives reciprocal mass O(J+1) for primes having any cofactor
coprime to n at one of the first J+1 quotient hits. Actual ownership
by time Jp implies that condition, not conversely.

For T=o(log Y) take J=ceil(sqrt((T+1) log Y)); the mass with
a<=Jp is o(log Y), and each remaining prime p has T/a<=T/(Jp).
Thus the excess of the remaining fibres is still Omega(log Y).
This survives the narrower paid band in AllInputDeadline.md:
at n=P(Y), log n is comparable to Y, and the discarded owner
ends and high p/a contribute o(log Y) by the same Mertens/height
estimates there. The time-of-use restriction is retained by the
localized simultaneous-prefix construction. In particular the
all-input small-excess target of that note cannot hold if the
written analytic inputs of PR #43 are correct. No independent
analytic or kernel audit of Suzuki's use is claimed here.
Do not keep that target as a plausible sufficient lemma.
This obstruction is not a bounded sequence and does not refute
divergence. A lower bound on prime mass is not an owner-cost bound.

## Certified finite refinement of the arithmetic upper envelope

Use the actual imported Acquisition.Greedy from merged PR69, including
zero in its selected predicate S (zero contributes no reciprocal weight).
For any predicate U containing S on offsets define

  F(U)(d) := d<n and every a<d in U is coprime to d in mark coordinates.
  U_0 := U,   U_(k+1) := U_k intersect F(F(U_k)).

Here the conflict is gcd(n-d,n-a)>1. F is antitone, F(S)=S,
and S subset U_k for every k. The lower envelope F(U_k) is a
subset of S. A single pass computes F(U) from U only; the method
never tests actual selection to decide membership. The initialization
can be the first-deadline arithmetic upper envelope of 33768b8,
including anchor zero and restricting to anchor-eligible offsets.
For a finite prefix through D, later offsets do not affect earlier ones.

**Theorem:** If d in U_(k+1) but d not in S, then there are
e<b<d with b selected, e in U_k but e not selected, and both
pairs (d,b) and (b,e) incompatible. Proof: rejection of d supplies
an actual earlier selected blocker b. Since d survived F(F(U_k)),
b cannot be in F(U_k). Hence some earlier e in U_k conflicts with b.
Since b is genuinely selected, e is not. Recurse. Any error in U_k
has a chain of k alternating steps with 2k strictly decreasing
offset gaps and ends in an error of U_0. Thus d>=2k.
In particular U_k agrees exactly with S below 2k; and if U_0 is
restricted to offsets <n, k=ceil(n/2) suffices for full equality.
This is a finite convergence theorem, not a uniform-in-n rate.
It imports the actual merged rational/greedy acquisition model rather
than defining another unrelated greedy predicate.

If U_0 excludes anchor-ineligible positive offsets, every surviving
defect and intermediate selected blocker is anchor-eligible. For even
primorials all positive such offsets are odd, and any common prime
exceeds Y, so each conflict gap is at least 2 times the least prime
above Y. The written improved prefix bound follows by adding these
gaps, though it is still far too weak to control sqrt(n) with fixed
k. The Lean theorem checks the unconditional 2k bound only.

## Negative route: precise envelope target

For any fixed k (or a specified function k(Y)), a bound on the
reciprocal weight of U_k on the strict primorial middle along an
unbounded sequence Y implies a counterexample to full divergence:
the prefix contributes one, U_k dominates S, and the uniform sieve
tail beyond sqrt(n) contributes O(1). This does not assume that
the envelope discrepancy is bounded. The convergence theorem also
permits an exact reformulation by allowing k(Y) as large as n/2,
but that alone is merely another way to replay the greedy scan.
The useful analytic target is a bounded weight for a shallow
arithmetic envelope, not a vacuous reformulation at full depth.

## Replay and results

Lean 4.36.0, strict warnings-as-errors. Eight new audited declarations
use only standard axioms. Actual parent AcquisitionFixedPoint.lean
is compiled from main at c01b29c. All-input direct gcd test through
floor(sqrt(n-1)) for 2999 n=2..3000; using eligible U_0, at most
two double passes in these fixtures. Independent prime-event test
for primorials Y=13..37 starts from the prior first-deadline envelope.
All seven finite examples close in at most two double passes.
At Y=37, D=2724103, 311 initial errors disappear in one pass.
At Y=31, 76 -> 2 -> 0. Exact integer reciprocal upper enclosures
and counts in envelope-depth-replay.log. These do not imply a
uniform finite depth or bounded weight at untested primorials.

    cd research
    tmp=$(mktemp -d)
    lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean
    LEAN_PATH="$tmp" lean -DwarningAsError=true EnvelopeDepth.lean
    python3 -O envelope-depth-check.py

Remaining wall: a deterministic estimate of the harmonic weight
of the arithmetic upper envelope along an unbounded sequence (or
a different genuinely all-input lower bound on distinct owner times).
No theorem of divergence or boundedness, no solved-status change.
