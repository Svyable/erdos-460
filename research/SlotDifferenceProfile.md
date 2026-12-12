# Same-owner slot-difference profiles

Status: finite Lean proof with explicit chronological refinement, plus written
profile-partition consequences. Local Lean4.36.0 elaboration of all thirteen
named new declarations has passed with warnings fatal and standard axioms
only. The complete exact-head replay and remote CI are separate gates;
their current evidence is recorded in draft PR #194. No parent proof status
is inherited. No divergence, priority, merge, registry or upstream claim.

Parent: PR #184 at 90310ba5d7c5933b4a55b19ce65422b48b4917cb.
The existing actual ledger and OwnerProfile sources are unchanged. This
extension removes the parent's equal-slot restriction within each fixed
SIGNED slot-difference class. It does not remove the cost of partitioning
different differences.

## Theorem

Fix an actual selected owner b at endpoint n, and distinct primes p<r.
Assume p is still unacquired at b. Set M=n-b, t=floor(n/p), s=floor(n/r).

Let q range over any list of distinct prime labels owned at b. For each q
choose positive-cofactor slots j(q)<t and k(q)<s with
q | t-j(q) and q | s-k(q). Suppose their signed differences are equal to h.
Then, for Q the product of these labels,

    Q < (1+|h|) p r + b(r-p).

Equivalently, any common divisor of M and t-s-h satisfies this bound.
For labels q>=B, the same envelope strictly exceeds B to the number of
labels. No condition on the acquisition time of r is needed.

The Lean statements use two natural numbers u,v and the exact relation
j(q)+v=k(q)+u, representing h=u-v. Their envelope is
(1+max(u,v))*p*r+b*(r-p); choosing u=max(h,0), v=max(-h,0)
gives the displayed sharp-in-this-form bound. Both truncated quotient
differences are carried, so the source never silently assumes t-s-h>=0.

## Why the determinant cannot vanish

Put a=n mod p and c=n mod r. The balanced identity is

    pr(t+v) + (ra+pru)
      = (r-p)M + pr(s+u) + (pc+b(r-p)+prv).

The two parenthesized terms are congruent modulo Q and each is strictly
below the stated envelope. If Q reached that envelope they would be
equal. The identity would force p | rM. Distinct primality gives p | M;
because b is actually selected, p would have been acquired at b. This
contradicts the exact lateness hypothesis.

In signed notation Q divides the NONZERO integer

    Delta_h = pc-ra+b(r-p)-hpr.

The proof uses actual ownership only to certify p does not divide M.
This is a finite arithmetic extension; it assumes no analytic supply,
density statement, favorable owner assignment or bound on whole cost.

## Arbitrary profiles: written partition corollary and its limitation

If all slots satisfy 0<=j,k<J with J>=1, partition common labels into the
2J-1 possible signed differences. Each class has product strictly below

    E = Jpr+b(r-p).

Empty classes have product 1<E as well. Distinctness makes the product of
class products equal to the total label product. Thus arbitrary common
profiles satisfy

    Q_total < E^(2J-1).

For P<p<r<=2P and b<=2JP, E<=6JP^2. Also Q_total divides M, so
Q_total<=M independently. This complete partition argument is written and
tested with exact integers; its list-partition transport is not separately
formalized in this module.

This exponent cost matters. With X=log n, J~(log X)^2 and u=log P, the new
aggregate logarithmic cap is O(J(u+log J)). It improves the trivial O(X)
product cap only in a lower range of u. It does not bound reused weighted
charge or the complete-neighborhood Hall deficiency in #170. In the
dominant high blocks a new way to combine difference classes is still
needed. This theorem does not establish the same-endpoint owner-cover
breakthrough.

## Chronological refinement and written occupied-class consequences

Independent algebraic review gives the sharper centered envelope

    Q_h < pr + |b(r-p)-hpr|.

Indeed |pc-ra|<pr in the signed determinant above. If the class is
nonempty and has an actual representative pair of earlier-owned rows
d_p=a+jp>b and d_r=c+kr>b with j,k<J, then

    Delta_h = p(d_r-b)-r(d_p-b).

The positive terms are respectively less than p(Jr-b) and r(Jp-b);
the latter bound is no larger than the former because p<r and b>=0.
Consequently

    Q_h < p(Jr-b).

This suffix bound is formalized by chronological_modulus_lt and the actual
owner product/power transports. They require explicit representative slots
below J whose two row offsets are later than b. The broader fixed-difference
theorem does not assume these hypotheses. The centered absolute-value bound
and the following partition multiplication remain written. Combining the
bounds and multiplying only over the m OCCUPIED signed differences gives

    Q_total < product over occupied h of
        min(pr+|b(r-p)-hpr|, p(Jr-b)).

In particular Q_total < [Jpr+b(r-p)]^m, with no penalty for empty classes.
This is useful when the actual common labels concentrate in few differences.
It is not an unconditional weighted-excess improvement for arbitrary
one-label-per-slot assignments; their separate label-size/product bounds
may already be stronger.

Chronology also limits which differences can occur: every representative
satisfies floor(b/p)<=j<J and floor(b/r)<=k<J. Hence a nonempty profile
uses at most

    2J-1-floor(b/p)-floor(b/r)

different signed shifts. The nonempty hypothesis makes this expression
positive. The centered envelope, this occupied-shift count and the
list-partition multiplication remain WRITTEN. The thirteen named Lean
declarations include the chronological modulus, product and power bounds,
as well as the explicit failure control for reversed ownership.

## Falsifiers and controls

The parent's actual counterexample n=463, b=1, p=13, r=17 has labels
2,3,7,11, all owned at b. The slot pairs are (1,1), (2,0), (0,6), (2,5),
and every row precedes acquisition of its target. The differences are
0,2,-6,-3. The total label product 462 exceeds the old equal-slot
envelope 225, but every signed class satisfies the new bound. This is
why arbitrary profiles cannot simply be inserted into the old theorem.

Removing lateness still fails: n=43,b=1,p=2,r=3 gives common modulus 7
equal to the h=0 envelope 7, and p is already owned. Repeated labels
cannot be multiplied as distinct prime factors. Moving endpoint43 to44
breaks the prescribed owner-1 bundle; no nearby endpoint transfer is used.

An independent JavaScript replay of the committed algorithm checked
844,662 signed moduli over complete actual anchored gcd scans n=2..220.
It checked 3,695 actual common-owner profile classes: 1,116 positive and
1,073 negative differences, including 2,189 unequal-slot classes. Exact
BigInt products checked the written partition corollary. These finite
counts validate bookkeeping, not an asymptotic theorem.

The committed Python replay checks the centered envelope and chronological
suffix in addition to the earlier cases, including the actual n=110 control.
The complete script runs it in both ordinary and optimized modes; report
only the results actually observed for the committed head.

The chronology hypothesis has a separate actual-history falsifier.
At n=110, owner b=17 owns label3, while target7 is acquired at19 and target17
at93. Their slot0 cofactors15 and6 both contain3, but the corresponding row
offsets5 and8 PRECEDE its ownership. With J=1 the incorrectly applied
chronological envelope is 7*(17-17)=0, below3. Cofactor divisibility and
target lateness alone therefore do not imply the required chronological
incidences. The exact arithmetic boundary is kernel checked; the owner
times are independently checked by the full gcd scan.

## Reproduction and certification boundary

    bash research/check-slot-difference.sh

The script pins Lean4.36.0, compiles the four-source dependency closure
with warnings fatal, audits exactly thirteen new transitive axiom reports
against propext/Classical.choice/Quot.sound, launches a separate
leanchecker, and runs both Python modes. The workflow checks out the
actual pull-request head. Source scanning and a parent green build are
not substitutes for that exact-head result.
