# Slot differences and chronological row heights for Erdős #460

This finite extension is stacked on OwnerProfile at
90310ba5d7c5933b4a55b19ce65422b48b4917cb. It preserves the actual anchored
AcquisitionFixedPoint ledger. Analytic estimates from #170 are not imported.
Compilation and exact-head audit status must be recorded separately.

## Fixed signed differences

At one endpoint n, let b be an actual selected owner, p<r distinct primes,
and b<tau(p). Let Q be the product of distinct prime labels owned at b.
For each label q choose slots j(q)<floor(n/p), k(q)<floor(n/r) such that

    q | floor(n/p)-j(q),    q | floor(n/r)-k(q).

Suppose j(q)-k(q) is the same signed integer h for all labels. Then

    Q < p*r*(|h|+1) + b*(r-p).

The two individual slots may vary with q. Equal slots are only h=0.
The Lean statement represents the two signs by a disjunction of natural
equalities, and explicitly covers quotient-gap subtraction in either order.

Write a=n mod p and c=n mod r. Every q divides the same determinant

    Delta_h = p*c + b*(r-p) - r*a - p*r*h.

The determinant cannot vanish: reduction modulo p would give p | r(n-b);
coprimality forces p | n-b, contradicting that the actual selected owner b
has not yet acquired p. Its absolute value is smaller than the displayed
envelope. Distinct primality combines the divisors into Q.

This needs only the smaller target p to remain unacquired at b. It does not
assert that either target remains unacquired through an entire window.

## Stronger chronological bound

Choose any reference pair j0,k0 with j0-k0=h, both positive-cofactor slots,
and actual offsets

    d_p = n mod p + j0*p,    d_r = n mod r + k0*r

strictly greater than b. Then

    Q < max(r*(d_p-b), p*(d_r-b)).

The same determinant is p*(d_r-b)-r*(d_p-b), and both cross remainders
are strictly positive. The bound can be applied separately to every legal
reference pair; therefore their minimum is available.

If j0,k0<J, the formal corollary is

    Q + p*b < J*p*r.

For labels q>=B this yields

    B^(number of labels) + p*b < J*p*r.

This keeps the owner-height term on the left. It is stronger than simply
adding a triangle-inequality penalty for b to the right side.
No equal-slot, owner-zero, endpoint-average or primorial assumption enters.

## Controls and scope

An actual same-dyadic-block example is n=293047, b=1, p=19, r=31, J=6.
Labels 3,13,17 use slot pairs (3,0), (5,2), (4,1), all with difference 3.
Their product 663 exceeds the old equal-slot envelope 601. Both target
primes remain unacquired through H=186 in the independent gcd replay.
The new bounds apply. This is not a claim that the parent rough-cofactor
or large-blocker hypotheses are satisfied.

Strict late acquisition is substantive even with legal later rows.
At n=421, b=1, p=2, r=3, labels 2,5,7 are all owned at b.
Choose j(q)=k(q)=q and J=8. Every indicated cofactor is positive and
every row is later than b, but the target primes are already acquired.
Here Q=70 and the proposed conclusion without late acquisition would
require 70+2<48. The determinant is zero.

The checker must retain both signs of h, reversed quotient-gap order,
positive and empty label lists, repeated-label rejection, true gcd history,
and the strict row and cofactor boundaries.

## Exact missing implication

The new theorem controls one signed-difference group at one actual owner
and two target primes. It does not bound how many different groups,
target pairs or reused owners occur, or their total reciprocal charge.

A naive partition into 2J-1 possible differences can be too weak: a target
already has at most J slots, and the demanded rough slots are fewer.
Consequently the formal development does not promote this partition to
an aggregate gain.

The same-endpoint arithmetic wall remains the weighted Hall deficiency
or equivalent shared-owner excess for actual legal rows on every
hypothetical unbounded sequence with bounded full selected cost.
Neither that estimate nor the parent written analytic candidate supply
is certified by this module. No divergence theorem or bounded full-cost
sequence follows from the finite bound alone.
