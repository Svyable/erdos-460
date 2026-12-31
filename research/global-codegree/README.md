# Global quotient codegree and off-diagonal payment

## Exact result and scope

Finite Lean theorem only. Strict anchored Erdős #460 remains open.
Base 845af1dce4134112504e8f0458cb1a33a0131ea5. The source imports
the merged AcquisitionFixedPoint Ledger and RootFibre, not an
unverified branch. No claim of mathematical priority.

After reviewing the current high-degree-core work (#187, #207,
#208), actual weighted cuts (#182, #205), owner-window profiles
(#184, #191, #192, #203), and adjacency (#197), the missing bridge
addressed here is *global* common-label capacity across owners,
followed by a weighted off-diagonal double count. The same-owner
gcd-bucket result in #203 is sharper on one fixed owner, but does
not give a global bill by simply summing individual owner bounds.
This module deliberately forgets owner identity only AFTER actual
edges are supplied; it does not create an edge from a residue test.

## Arithmetic bridge

Fix n, its actual acquisition ledger tau, J>0. For target prime p,
slot j<J with j<floor(n/p), the hit and positive cofactor are
    a_pj = n mod p + jp,    c_pj = floor(n/p)-j.
A legal label q is a distinct prime, q|c_pj, with
    0<tau(q)<a_pj<tau(p).
The edge_actual theorem recovers the true earlier fresh owner,
q and p divisibility of the actual positive mark, and rejection
of that hit. All labels may have different actual owners.
This is a subset interface: Boolean edges may retain any actual
legal options, and completeness is not asserted for arbitrary E.

Take two target primes p,r and A=floor(n/p), B=floor(n/r).
Suppose A-B>=J. For a common label q, the two slots j,k<J give
    q | (A-j)-(B-k)
      = A-B+k-j.
All such differences belong to the positive integer band
    [A-B-J+1, A-B+J-1].
Thus for the ENTIRE distinct common-label set Q_pr, over all
owners, its product divides the product of these 2J-1 integers.
For labels q>=R:
    R^|Q_pr| <= (A-B+J-1)^(2J-1).
In particular, no shared label exceeds A-B+J-1 on separated
windows. The proof uses exact divisibility, not a probability
estimate or assumption that slot profiles agree.

Overlapping windows cannot be swept under the same bound.
If A>=B and q>A-B+J-1, shared edges imply the actual cofactor
is identical on both targets, because a nonzero difference
of magnitude less than q cannot be divisible by q. Hence
    exists c>0, q|c, A-J<c<=B, and A-B<J.
This keeps a genuine exceptional contribution rather than
using the product of a band containing zero.

## Missing aggregate bridge now formalized

Let P,Q be duplicate-free target and label inventories and
E(p,q) a Boolean subgraph of actual legal edges. Put
    degree(q) = # {p in P : E(p,q)}
    d(p) = # {q in Q : E(p,q)}
    C(p,r) = # {q in Q : E(p,q) and E(r,q)}.
If every q in the retained inventory has degree(q)>=K+1,
then for arbitrary nonnegative natural tickets w_p,
    K sum_p w_p d(p)
      <= sum_p w_p sum_{r in P, r!=p} C(p,r).          (1)

Proof: exchange the finite sums in each row. Each incident label
contributes degree(q)-1 at target p, at least K. Multiply by w_p
and sum. Excluding the diagonal matters: the K+1 hypothesis is
necessary when counting only other targets. Natural tickets can
be common-denominator scaled reciprocal or normalized rational
weights; no approximation is needed for finite rational inputs.
No claim that a particular analytic real weighting has yet been
transported through a Mathlib adapter.

actual_off_diagonal_budget composes (1) with the exact global
rank theorem. Supply an integer cap(p,r) such that either the
quotient windows are separated and the explicit power inequality
    (|A-B|+J-1)^(2J-1) < R^(cap(p,r)+1)
holds, or an independent valid upper bound on C(p,r) is supplied.
The theorem then pays K times the entire weighted label incidence
by the weighted sum of these pair capacities, with the diagonal
excluded. It does not replace the high-degree core by an owner-only
or singleton cut. The overlap branch can use #Q as a trivial
capacity; getting a good bound on it is a separate arithmetic task.

## Actual minimal controls

At n=29,J=1,p=11,r=13, both cofactors are 2, and q=2 has actual
owner 1, while the targets are pending. Their quotient gap is zero.
This falsifies no-large-common if separation is dropped.
At n=47,J=2,p=7,r=11, the distinct shared labels 2 and 3 have
actual owner offsets 1 and 2. For q=2 use slots (0,0); for q=3
use (0,1). Quotient gap is 2, band is [1,3], and the product of
these labels is 6. A same-owner-only count does not capture
this global codegree. Both fixtures have kernel-certified complete
greedy masks (not merely hypothesized tau values) and canonical
owner transport. The independent finite search finds these first
in the tested ordering; no global minimality outside that search
is claimed.

## Exact remaining obligation

On the SAME unbounded endpoints with bounded FULL greedy cost,
prove that the weighted pair-capacity bill in (1), divided by
the degree threshold K, is small enough to retire the high-degree
core. The current product caps can be enormous and the overlap
term is not yet controlled; the new theorem alone does not prove
small excess, a divergent lower bound, or a bounded subsequence.
No average, primorial-only inference, or external submission.

## Replay

    bash research/global-codegree/check.sh

Lean 4.36.0, standard axioms only, warnings fatal, kernel checker.
Seventeen named audit declarations include both actual fixtures.
Python verifies independent gcd/factor scans, legal edges,
global products, equal-cofactor exceptions and exact integer
weighted payments including the explicit capacity substitution.
Normal/optimized replays use explicit errors, not assert.
