# Centered bounds for actual owner reuse

## Exact finite target

This extends the signed determinant in PR184 at
7aece55ce81302f044cae08cb3040dede9a97a19. The earlier natural-shift proof
was independently certified at 38aea552a621b5cf2020281294dc676533530d1f.
Its commits remain in the branch history. The current change imports
the signed implementation and adds a centered bound and a coprime-stride
bridge; it does not keep two competing files with the same name.

Fix one anchored endpoint n and its actual acquisition ledger tau.
An owner b is selected at that endpoint. Let p<r be target primes, with
p acquired strictly after b, and take distinct prime labels q owned at b.
For each q, choose positive-cofactor slots i(q), j(q) at p, r:
q divides floor(n/p)-i(q) and floor(n/r)-j(q). Assume their signed
difference i(q)-j(q)=h is constant across the label list. Write Q=product q.

The new centered refinement is

    Q <= |D_h| < pr + |b(r-p)-prh|,

where

    D_h = pr(floor(n/p)-floor(n/r)-h) - (r-p)(n-b)
        = p(n mod r)-r(n mod p)+b(r-p)-prh.

The arithmetic theorem requires only positive coprime strides p<r,
b<=n, p not dividing n-b, and Q dividing both n-b and the signed gap.
Primality and owner incidence are used explicitly to transport this to
the actual acquisition ledger.

For comparison, existing chronology results use the actual legal row offsets

    d_p(q) = n mod p + i(q)*p,
    d_r(q) = n mod r + j(q)*r.

If J>0, both slots are less than J, and BOTH offsets are strictly after b,
then

    Q < Jpr.

If each of the k distinct labels is at least B, then B^k<Jpr.
For a dyadic target block P<p<r<=2P this yields B^k<4JP^2.
A stronger chronological theorem, Q<p(Jr-b), is already certified in
PR190 at 817ab395ae5cd4fa550603c61b8e3e9f43a4d452. PR194 was closed as its
duplicate, and PR184 has added a related chronological capacity adapter.
We removed our weaker Jpr implementation after that duplicate check.
Chronology remains a useful independently checked donor, not a new
contribution or a theorem defined by this module.

The centered results are finite universal theorems. No density argument or search
over possible endpoints is an assumption.

## Backward proof plan

To bound Q it suffices to exhibit a nonzero integer divisible by Q.
Distinct prime labels combine by coprimality. Incidence at the same owner
puts Q in n-b; subtracting the two cofactor congruences puts Q in the
signed quotient gap. Both terms defining D_h are then divisible by Q.

If D_h vanished, reduction modulo p would force p to divide r(n-b).
Coprimality of p and r would force p to divide n-b. In the actual ledger,
freshness and synchrony would acquire p at b. This contradicts the
strictly later acquisition hypothesis. Thus Q<=|D_h|.

For the centered estimate, separate the determinant into a remainder
error E=p(n mod r)-r(n mod p) and a center C=b(r-p)-prh.
Both nonnegative remainder products are strictly less than pr, so
-pr<E<pr. Consequently |D_h|<pr+|C|. Keeping the cancellation inside C
can be strictly better than bounding its two terms separately.

For the chronological estimate, use h=i-j to rewrite exactly

    D_h = p(d_r-b)-r(d_p-b).

Each scaled positive delay lies strictly between 0 and Jpr.
Their difference therefore has absolute value strictly less than Jpr.
This explains the chronological donor and its required row inequalities.
Its own certificate is separate. Our centered theorem does not require
these additional inequalities; it retains the owner-age term inside
the signed center and applies to arbitrary coprime-stride arithmetic.

The fixed displacement is still essential. Different displacement
classes have different determinants. Neither the centered nor the
chronological bound lets their label products be pooled for free.

## Bridge ledger

| Input or bridge | Status in this change |
|---|---|
| One fixed endpoint n and its actual ledger | Explicit hypothesis throughout the owner theorems |
| Owner b is selected; target p is acquired later | Consumed by the nonzero-determinant proof |
| Each label belongs to the same actual owner | Transported to divisibility of n-b |
| Two positive cofactors and one signed slot difference | Transported to the signed gap |
| Distinct prime labels | Transported to divisibility of their product |
| Positive coprime strides | Sufficient for the independent arithmetic layer |
| Both rows strictly after b, both slots below J | Additional hypotheses for the existing chronological donor; not required by the new centered bound |
| Labels at least B | Consumed by the new centered power corollary |
| Aggregate load across displacement classes and target pairs | Unproved |
| Weighted excess on every same bounded-full-cost endpoint sequence | Unproved |
| Analytic demand supply in the parent research branch | Separate written input; not certified by this finite closure |

The bridge inherits the proof plan and only the certified hypotheses
listed above. A valid owner profile on one endpoint cannot be carried
to a neighboring endpoint without checking its actual ledger again.

## Controls and falsifiers

The combined checker also verifies OwnerQuotientRows.lean; its exact arithmetic
adjacency theorem and target-deadline scope are documented in OwnerQuotientRows.md.

The exact checker independently compares the literal greedy GCD scan
with prime-reservation ownership at 799 complete endpoints. It checks
7,783 fixed-displacement profiles, including 6,888 nonzero displacements,
18 profiles with multiple labels, and 12 combinations with multiple
displacement classes. These profiles require both rows after the owner; they do NOT all require
both rows before target acquisition. The new quotient-row theorem includes
that additional deadline explicitly. The centered envelope is strictly smaller than
the crude envelope in 4,416 of those profiles. All 7,783 profiles satisfy
the chronological determinant identity and the existing chronological Jpr consequence. These extra controls do
not assert that this module originated the chronology result.

At n=287, owner1 holds labels11 and13. For p=17,r=19 their slot pairs
are (5,4) and (3,2), so h=1 and Q=143. The determinant is -572; the
centered envelope is644 and the crude envelope is648. This is an actual
two-label owner profile, not an arbitrary divisor fixture.

At the same endpoint, p=5,r=17 produces displacements -3 and2 for those
labels. Their combined product143 exceeds the equal-slot envelope97.
Pooling the classes without paying for their different determinants
would therefore be invalid.

The endpoint perturbation n=287 to288 invalidates the old owner
modulus:143 no longer divides n-1, and the owner assignment changes.
The lateness boundary at n=43,b=1,p=2,r=3 has modulus7 exactly equal
to the unshifted strict envelope7; p is already acquired at b.

Dropping coprimality fails at n=1516,b=1,p=6,r=10,h=0.
The mark1515 is not divisible by6, but the determinant vanishes and
gcd(1515,101)=101 exceeds the proposed envelope64. Both composite and
prime coprime strides are separately exercised by 335,447 arithmetic
cases, of which 260,771 involve a composite stride.

The chronological arithmetic hypothesis also has a direct falsifier:
n=43,b=36,p=2,r=3,J=1,i=j=0. The two positive cofactors share modulus7,
p does not divide n-b, and D=35, but Q=7>Jpr=6. Both row offsets are1,
before b. This is an arithmetic boundary example; b=36 is not claimed
to be an actual owner in that ledger.

Both ordinary and optimized Python execute explicit exceptions on
failure. These checks detect sign, endpoint and hypothesis mutations;
the universal results are supplied by Lean.

## Verification and exact remaining wall

Run bash research/check-centered-owner-profile.sh. The script prints
the current commit, tree and source blobs, compiles the six-module
dependency closure under Lean4.36.0 with warnings fatal, checks17 new (9 centered and8 quotient-row) and33 parent named
audit reports, allows only propext/Classical.choice/Quot.sound,
runs a separate leanchecker process, and replays the exact controls in
ordinary and optimized Python. CI checks out the pull request head.
Read the actual run receipt before calling a committed head green.

The full #460 bill remains the same. With X=log n, the written supply
argument provides demand of order X. For actual positive-owner loads C_b and
the proposed tariff proportional to X/(b sqrt(log X)), the missing
step is an o(X) bound on the summed positive excess, on the SAME
endpoint sequence where the FULL strict reciprocal cost is bounded.
A per-pair label-product bound does not itself control repeated use of
one label, how many target pairs participate, or the weighted load
distributed over all prime blocks.

A promising next bridge would convert the product restrictions into a
weighted incidence bound for the entire owner cover, keeping its actual
admissible rows and same-endpoint mark constraints. No such bridge is
asserted here. A density-one theorem does not supply it.

The fixed signed-profile and chronological results were checked against
concurrent PR184/190/194/199. The centered absolute-value refinement was
still explicitly written-only in PR194 at the duplicate check. The new
scope is its kernel proof, the coprime arithmetic generalization, and
the actual-ledger transport. This is not a historical-priority clearance.

No full resolution, historical priority, main-branch merge, upstream
submission or registry action is claimed. The proof uses the existing
in-repository acquisition and profile modules; no external proof source
has been copied. Their existing provenance and license conditions remain.
