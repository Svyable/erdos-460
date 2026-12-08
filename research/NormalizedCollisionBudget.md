# Log-log renormalization of the blocker capacity

2026-12-07. Follow-up to LongRangeCollisionBudget.md and merged #22.
Written analytic reduction, not a proof of full divergence or a novelty
claim. The purpose is to avoid needing a separate estimate for the
short-quotient exceptional class E1 in that note.

## 1. Full-range normalized prime capacity

Fix 1/3<theta<1/2 and sufficiently large L. For each dyadic X>=L
with 2X<=n use the rough block R_X from LongRangeCollisionBudget.md.
Write t(X)=log log X, and assign target d in [X,2X) the weight

    w(d) = 1/[d t(X)].

This is a different objective for the collision mass, not a claim that
the ordinary unweighted-in-scale collision mass is small.

For a fixed prime p with unique owner a(p), positive or initial zero,
let c_X(p) be the ordinary harmonic mass of rough later hits in this
block whose translate is divisible by p. The established reciprocal
Selberg block estimate gives

    c_X(p) <= C_theta/[p log(2+X/p)]

when the block is nonempty. In detail the quotient interval has length
at most X/p+1; its entries are X^theta-rough. For X/p large choose
the Selberg cutoff floor((X/p)^min(theta/2,1/4)); its squared error
is absorbed into the main bound. For X/p bounded use the trivial
count. Only p<2X and p>X^theta can occur: the first follows from
p<=d-a(p)<2X. Thus

    p/2 < X < p^(1/theta).

Over these dyadic X, the quantity t(X) differs from log log p by
at most a constant depending on theta, for p sufficiently large.
The denominator log(2+X/p) is comparable to 1+j on successive
dyadic blocks above p/2, and there are at most O_theta(log p)
such blocks. Summing the harmonic series gives

    sum_X c_X(p) <= C_theta log(2+log p)/p.

Dividing by the comparable t(X) proves the new normalized budget

    sum_X c_X(p)/t(X) <= C_theta/p.                    (N)

No lower bound on X/p is imposed. In particular p~X and short
quotient intervals are included in (N). No primality independence
or distribution of owner factors is used. Each prime is charged
only once across the entire collection of scales.

More generally, let g(t) be positive nondecreasing for large t,
with g(t+O_theta(1)) comparable to g(t) uniformly as t grows.
For the weight 1/[d t(X) g(t(X))] the same proof gives

    sum_X c_X(p)/[t(X)g(t(X))]
      <= C_theta,g/[p g(log log p)].                   (NG)

Examples g=1 and g(t)=log t suffice below. All statements can be
restricted to any subset of the eligible dyadic blocks and primes.

## 2. The normalized candidate supply still diverges

Use the sharp below-half threshold in #22, with fixed
theta<kappa<1/2. For each block X, let W_X denote the ordinary
selected harmonic weight and C_X(kappa) the distinct rejected
rough target mass with a witness p>X^kappa. Its deficit estimate
implies, uniformly in n for large X,

    W_X+C_X(kappa) >= c_kappa/log X

with some c_kappa>0. It uses no missing-medium-prime hypothesis
because log((1-kappa)/kappa)>0.

Write T=log log n, fix epsilon in (0,1), and take L=ceil((log n)^A)
with A a sufficiently large fixed constant. Sum over dyadic X
in [L,n^epsilon] (complete blocks for large n). Then

    sum_X [W_X+C_X(kappa)]/t(X)
      >= c sum_X 1/[log X log log X]
      >= c' [log T - log log T - O_A,epsilon(1)].       (NS)

The dyadic integral is (1/log 2) times the difference of
log log log X at the two endpoints, up to a bounded error.
At the lower endpoint t(L)=log(A T)+o(1), while the upper
endpoint t(n^epsilon)=T+log epsilon. Thus the right side is
of order log T=log log log n. Dividing by the amplification
has reduced the rate of divergence but has NOT destroyed it.

The normalized selected contribution is <=W(n)/t(L).
The initial-zero prime contribution is negligible: all relevant
p>L^theta (in fact >L^kappa), and sum_{p|n} log p<=log n.
By (N) it is <=C log n/[L^theta log(L^theta)]=o(1) if
A theta>1. Short gaps may also be discarded using the summable
ordinary bound (SG-tail) in LongRangeCollisionBudget.md;
normalization only decreases their mass for large L.

## 3. Collective owner budget, with no short-quotient class

For a positive owner a define, using relevant primes only,

    M_L(a)=sum_{p|n-a, p>L^theta} a/p.

For owners with M_L(a)<=K, summing (N) over their distinct
prime factors gives normalized collision mass <=C K W(n).
The sum bounds a union of targets; duplicate witnesses only
overcount on the upper-bound side.

Assume W(n)<=C0 along a hypothetical sequence n->infinity.
Set U=log T, K=sqrt(U), C=U^(1/4), J=floor(U^(1/4)).
The regular-owner mass is O(C0 sqrt(U))=o(U). By (NS)
the remaining normalized collision mass is >=c U-o(U).

Alternatively classify each positive witness by its acquisition
ratio a/p. For the subfamily a<=Cp with at most J relevant
prime factors q>L^theta satisfying a<=Cq at that owner, the
combined prime sum is <=CJ/a<=sqrt(U)/a; (N) again gives o(U).
Hence after removing initial zero and short gaps, at least
c U-o(U) normalized mass must have witnesses of either type:

    D: a>Cp,
    R: the owner carries >J distinct relevant primes q with a<=Cq.

This is the two-class weighted replacement for the three-class
ordinary-mass obstruction in #25. Short quotient intervals are
NOT eliminated from the ordinary collision mass, but they are
no longer a separate exceptional class in this divergent
weighted-supply argument. The price is slower-growing C,J.
The rich-owner product restriction a<C n^(1/(J+1)) still applies.

A direct necessary condition, avoiding arbitrary thresholds, is

    sum_{a positive selected} M_L(a)/a >= c log T

along any bounded-W sequence for sufficiently large n. In fact
the right side can be restricted to M_L(a)>sqrt(log T), because
the smaller owners account for only o(log T) normalized mass.
This is a collective reciprocal-prime concentration constraint,
not a bound on how many owners are rich.

## 4. Stronger scale-local concentration

Take g(t)=log t in (NG), with t>1. The weighted supply becomes

    sum_X 1/[log X t(X) log t(X)]
      >= c [log log T - log log log T - O(1)].

This still diverges, now of order log log T=log log log log n.
Set

    A_L(a)=sum_{p|n-a, p>L^theta} a/[p log log log p].

Then the normalized collision mass of owners with A_L(a)<=K
is <=C K W(n). Along a bounded-W sequence, the weighted supply
forces

    sum_{a: A_L(a)>sqrt(log log T)} A_L(a)/a
      >= c log log T

for sufficiently large n. This expresses a stronger form of
necessary concentration at the prime scale: each contribution
is discounted by an additional growing log log log p.

The same argument works for any g satisfying section 1 and for
which the integral of dt/[t g(t)] from log(A T) to T tends to
infinity. Divergence of the indefinite integral alone is not
enough for this moving lower endpoint; the explicit interval
condition is required. We do not claim an arbitrary rate of
required growth. Nor is there a proved uniform bound for M_L(a)
or A_L(a) in the difficult subpolynomial range.

## 5. Exact finite regression and what remains

scripts/check_normalized_collision.js verifies a discrete surrogate:
replace log X by its dyadic exponent j and log log X by the bit
length of j. The block kernel is the exact rational
1/[p max(1,1+j-floor(log_2 p)) bitLength(j)].
For fixed theta=2/5 the script checks that the sum of the
normalized kernel over all eligible blocks is at most a
constant times 1/p, even when the quotient is short; it also
checks exact regrouping by unique owners and a finite
regular/exceptional decomposition of those kernel budgets.
Executed exact integer-floor regression: 4,094 dyadic prime exponents,
12,597,238 kernel terms, maximum scaled kernel 1.0051587301587301
(at b=3); all tested below the generous bound 3. Also 1,020 greedy
inputs, 50,154 owners, 49,831 prime budgets and 32,381 eligible
prime-block terms. All grouping and partition checks passed. Integer
flooring tests a discrete surrogate only, not the real analytic Selberg
inequality or its constants.

The high-value unresolved target is now to bound the collective
discounted prime mass of delayed or rich positive owners under
a bounded-W hypothesis. The near-diagonal singularity of the
quotient interval estimate has been absorbed into the weighting
without losing divergent supply. No proof of the remaining
concentration bound is asserted. All classical analytic inputs
and their formalization limitations are inherited from #11/#22/#25.

Sources: https://github.com/Svyable/erdos-460/pull/11 ;
https://github.com/Svyable/erdos-460/pull/22 ;
https://github.com/Svyable/erdos-460/pull/25 .
No root pin, Comparator or registry change.
