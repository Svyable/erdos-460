# Actual-owner gcd certificates and the rough-label partition

This is an unconditional finite arithmetic restriction on an actual
strict anchored acquisition ledger. It does not prove divergence or a
small weighted Hall deficit. Mathematical priority is not asserted.

## Source and difference from the parent

Parent: PR #184, commit `90310ba5d7c5933b4a55b19ce65422b48b4917cb`.
OwnerProfile.lean has blob `38f63461ac707eb973dab39fa567548afcaed694`.
Its unchanged imports have blobs
`8f72fe48981c6466fd41659726ad9fea33f56ea1` (AcquisitionFixedPoint) and
`9d75bc4bc9282acefff5fa243ea87c29263f85be` (SeedRetirement).
These are MIT-licensed repository sources; existing notices apply.

During this work PR #184 advanced to commit
`7aece55ce81302f044cae08cb3040dede9a97a19`, adding ShiftedOwnerProfile.lean,
blob `1ef6db3cfde6a7fd34422d4d6b30f4e7ba60900c`. That concurrent extension
already proves signed-displacement and arbitrary-profile bounds with the
same 2J-1 inventory. Those mechanisms are therefore credited to that
extension here; they are not presented as a new contribution of this module.
The old OwnerProfile API and its source blob remain unchanged at that head.

The additional interface here is the exact OWNER GCD-bucket divisor
certificate, its pairwise overlap divisor, and the canonical unique bucket
for every rough blocker label at least 2J-1. The integer power envelope
uses (M-1)^(2J-1). Both signed quotient orders are included. No lower bound
on the quotient gap is silently imposed. The determinant part is an
independent implementation supporting this gcd refinement, not a priority claim.

## Exact theorem

Fix one actual Ledger(n,tau), a selected owner b<n, and target primes
p<r with b<tau(p). Fix an integer J>=1. Let Qlist be distinct prime labels
all owned at b. For each q in Qlist choose slots a_q,z_q with

    0 <= a_q,z_q < J,
    a_q < floor(n/p), z_q < floor(n/r),
    q | floor(n/p)-a_q, q | floor(n/r)-z_q.

The last strict inequalities ensure positive cofactors. The theorem
applies in particular to actual earlier blockers of delayed target rows;
it is valid under the weaker displayed hypotheses as well. Different q
may have different slots, and the two slots for one q need not agree.

Put

    G_c = gcd(n-b, |floor(n/p)+J-1-floor(n/r)-c|),
    0 <= c <= 2J-2,
    M = p*r*J + b*(r-p).

The exact arithmetic conclusion is

    product(q in Qlist) | product(c=0..2J-2) G_c.

Each bucket satisfies G_c<M. Therefore

    product(q in Qlist) <= (M-1)^(2J-1).

If every q>=B, the same right side bounds B^(length Qlist).
These are `mixed_owner_product_dvd`, `mixed_owner_product_le` and
`mixed_owner_power_le` in the new Lean module.

For a dyadic target block P<p<r<=2P and b<=2JP, elementary arithmetic
gives M<=6JP^2. Thus the written dyadic consequence is

    B^k <= (6JP^2-1)^(2J-1).

No real logarithmic or asymptotic adapter is claimed as formally checked.

## Certified overlap and canonical rough-label partition

For every c<d the gcd buckets satisfy the stronger exact arithmetic relation

    gcd(G_c,G_d) | d-c, hence gcd(G_c,G_d) <= d-c.

Consequently, for any integer modulus q>=2J-1 and indices c,d<2J-1,

    q | G_c and q | G_d  =>  c=d.

Primality is unnecessary for this uniqueness statement. An actual shared
prime label has a bucket by mixed_owner_product_dvd's incidence argument.
If it is at least 2J-1, that bucket is unique, independently of which legal
slot witnesses are used. This partitions the actual rough labels by
relative slot difference. The named declarations are bucket_overlap_dvd_gap,
bucket_pair_gcd_le_gap and large_label_unique_bucket.

The bucket condition is a necessary arithmetic certificate. A prime
dividing a bucket need not supply legal rows in the actual graph. No
reverse implication or artificial edge completion is claimed.

## Proof

Write t=floor(n/p), s=floor(n/r), A=n mod p and C=n mod r. The parent
identity is

    pr(t-s)+rA = (r-p)(n-b)+pC+b(r-p).

A relative shift j-k replaces the two small sides by

    pC+b(r-p)+pr*k,  rA+pr*j.

They cannot be equal: equality would imply p divides r(n-b), and
coprimality of p,r would imply p divides n-b. Selection at b would then
acquire p, contradicting b<tau(p). If j,k<J, both small sides are below
M. Any common divisor of n-b and |t-s+k-j| therefore lies below M;
otherwise reduction modulo that divisor would force their equality.

For bucket c use j=max(c-(J-1),0), k=max((J-1)-c,0). Both are below J.
For a label q use c=a_q+J-1-z_q. Positive cofactors give divisibility of
the absolute shifted quotient difference, so q divides G_c. Distinct
primality combines these incidences into divisibility of the product of
all buckets. Since n-b>0, all gcd buckets and their product are positive.
Taking their product bounds proves the stated power cap.

For overlap, a common divisor of |x-(y+c)| and |x-(y+d)| divides d-c.
If x is outside the interval, subtract the two distances; if x lies
inside, add them. This gives the exact divisor statement, including both
signed orders and endpoint equalities. Since 0<d-c<2J-1, a common modulus
at least 2J-1 is impossible. The Lean proof covers all three positions.

## Actual controls and hypothesis deletions

At n=463, the actual labels 2, 3, 7, 11 all have owner 1. Target 13 is acquired
at 60 and target 17 at 174. The respective slot pairs are (1,1), (2,0),
(0,6), (2,5), so all listed rows are strictly after owner 1 and before
their target acquisitions. Their label product 462 exceeds the old
equal-slot envelope 225. For J=7 the new exact bucket product is 5588352,
divisible by 462. These are finite actual histories, not asymptotic
#170-range witnesses.

A second actual control uses n=666, b=1, p=17, r=29, J=5 and labels 5, 7, 19,
with slot pairs (4,2), (4,1), (1,3). Product 665 exceeds the old 505 but
divides the new bucket product 23275.
For this same actual owner, G_1=G_6=5 and their gcd equals 6-1.
The small modulus 5 therefore has two gcd buckets; 5<2J-1=9. This is the
threshold-deletion falsifier and a sharp overlap-gap control. It does not
assert that both buckets arise from actual slot pairs for that label.

At n=43,b=1,p=2,r=3,J=1 the determinant is zero and G_0=7 exceeds M-1=6.
Both target primes are already acquired at 1: deleting lateness is false.
At n=43, b=1, p=11, r=13, J=5, the invalid left slot 4 has zero truncated
cofactor. Together with right slot 1 it creates a spurious label 2 hit
whose assigned bucket is not divisible by 2. Positive cofactors matter.
Repeating label 2 six times gives product 64, which does not divide the
J=2 bucket product 42. Distinct labels matter. Empty products are retained.

The Lean controls check the finite arithmetic. The independent checker
reconstructs the actual prefixes twice, by direct pairwise gcd and by
prime reservation, before checking owner and delayed-row assertions.

## Remaining wall

The new logarithmic product cap is about 4J log P. It improves the usual
owner product budget log(n-b)<=log n only in ranges where J log P is
small compared with log n. It constrains many distinct shared labels.
A single blocker can still serve many target primes, and owners can
still be shared across blocks. This theorem does not establish a bound
on total reused weight, maximum weighted cuts, or bounded-full-cost
endpoint sequences. The written analytic supply in PR170 is separate.

## Reproduction and verification scope

    bash research/check-owner-relative-profile.sh

The script builds the exact four-module closure on Lean 4.36.0 with
warnings fatal, audits sixteen named declarations and all imported
reports for only propext/Classical.choice/Quot.sound, invokes a separate
leanchecker process, and runs normal and optimized Python. It prints
source SHA256 values. Exact-head CI is a separate gate.

The independent JavaScript prototype checked 799 endpoints n=2..800,
19453306 bucket bounds, 82948 actual shared-label families, 98274 labels,
13803 multi-label families, 145691 unequal profiles and 11711 families
whose labels satisfy J<q<p with r<2p. The Python checker requires the
same counts. These finite checks do not establish an unbounded limit.

At preparation, the first Lean pass proved every declaration and printed
standard-only reports but failed warnings-as-errors on one unused
hypothesis name. That name was corrected without changing its premise.
The eleven-declaration source then compiled with warnings fatal and exit0.
The five additional overlap/partition declarations and the complete
sixteen-declaration replay have their own check below; certification is
never inherited from the parent or from an interrupted executor.
