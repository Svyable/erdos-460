# Square-root acquisition deficit: sharp linear-sieve transfer

2026-12-07. Written analytic reduction for full pointwise #460, both initial
conventions, based on merged PR #11 and compatible with the independent
factor localization (PR #15) and exact signed dual (PR #14).
No proof of divergence or novelty claim. The classical sharp linear-sieve
constants, not the weaker released Tau Ceti Selberg bound alone, are used
in the critical cancellation below. No new analytic Lean certification.

## 1. Exact finite cover with a gap-sensitive acquisition cutoff

Let X>=2 be an integer and 2X<=n. The target block is the integer offsets
I=[X,2X). Fix 1/3<theta<1/2 and z=X^theta. Write R for the offsets in
I whose positive translate n-d has no prime divisor <=z (1 is rough).
Let a(p) be the unique acquisition offset of p<n, zero if initially used.
Existence and uniqueness follow from greedy prime use and coprimality.

For the medium band z<p<=sqrt(X), partition primes into

    B_X = {p in band : a(p)+p < 2X},    U_X = band minus B_X.

This is an exact necessary cutoff for a prime to BLOCK any offset in I,
not a requirement to be selected there. A blocking prime divides d-a(p),
so d>=a(p)+p. The initial zero owner obeys the same gap rule.

Let N_X(p) be the number of d in R with p|(n-d). Every rough rejected
offset with no divisor in B_X has an earlier blocking prime >sqrt(X);
a smaller prime <=z is impossible, and a medium prime in U_X cannot
block before 2X. Thus, writing S_X for selected offsets in I and K_X
for rejected offsets in R having at least one earlier witness p>sqrt(X),

    |S_X| + |K_X| >= |R| - sum_{p in B_X} N_X(p)
                     = |R| - sum_{z<p<=sqrt(X)} N_X(p)
                           + sum_{p in U_X} N_X(p).                 (1)

The inequality counts distinct target offsets on the left. The union
bound over medium primes may overcount on the right, only in the safe
direction. No probabilistic independence is assumed. The partition and
gap rule also hold for arbitrary subsets of the block, or an externally
specified set of unavailable primes proved to have no earlier owner.

## 2. Sharp cancellation at sqrt(X)

Use the classical dimension-one linear sieve, with the usual normalization

    V(z)=prod_{p<=z}(1-1/p)=(e^(-gamma)+o(1))/log z,
    f(s)=2 e^gamma log(s-1)/s      for 2<=s<=4,
    F(s)=2 e^gamma/s              for 1<s<=3.

Reference: Friedlander--Iwaniec, Opera de Cribro, Theorem 11.12 and
the explicit initial ranges of f,F; see also the statement and formulas
in Terence Tao's notes (Theorem 2 and (10),(11), not the incomplete
proof of Theorem 2 in that post):
https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/
The linear-sieve statement and standard error term are also given in
Lemma 2.5 of Weighted sieves with switching:
https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C

All interval counts have remainder at most one in absolute value
for each modulus. Take level D=floor(X/(log X)^B), with fixed B>3,
so the total unweighted remainder is o(X/log X). The lower-bound
parameter tends to 1/theta in (2,3). Hence, uniformly in interval
location n,

    |R| >= [2 log((1-theta)/theta) - o_theta(1)] X/log X.             (2)

For a medium prime p, the divisible translates have cofactors
(n-d)/p in a consecutive interval of length H=X/p+O(1). Every
cofactor has no prime divisor <=z if the original translate is rough.
Apply the upper linear sieve at level floor(H/(log H)^B).
Writing u=log p/log X, the parameter is (1-u)/theta+o(1), in a
compact subinterval of (1,3) because theta is fixed and
theta<u<=1/2. The standard error estimates are uniform in this
range (in particular H>=sqrt(X)); thus

    N_X(p) <= [2+o_theta(1)] X/[p log(X/p)].                        (3)

These estimates are for arbitrary consecutive positive intervals;
no prime number theorem in short intervals is assumed. Rounding H,
and <=z rather than <z conventions, have negligible errors in these
bounds, which can alternatively be obtained with a cutoff z+1.

By the prime harmonic sum asymptotic and partial summation,

    sum_{X^theta<p<=sqrt(X)} 1/[p(1-log p/log X)]
      = integral_theta^(1/2) du/[u(1-u)] + o_theta(1)
      = log((1-theta)/theta) + o_theta(1).                          (4)

In detail, Mertens' prime harmonic asymptotic gives uniformly for
u in [theta,1/2] the cumulative reciprocal sum log(u/theta)+o(1).
Integrate the bounded smooth function 1/(1-u) against this measure.

The crucial fact: (2) and the summed upper bound (3) over the ENTIRE
medium band have exactly the same leading constant. Hence subtracting
only the active subset B_X in (1) gives

    |S_X| + |K_X|
      >= (2X/log X) sum_{p in U_X} 1/[p(1-log p/log X)]
             - o_theta(X/log X).                                  (5)

The error is uniform in n and the active subset: (3) is uniform,
the total weighted reciprocal mass of the band is bounded, and
(4) concerns all primes, independently of the subset. In particular
one must subtract the upper-envelope weights of B_X, not the actual
counts N_X(p) of U_X from an unrelated estimate.

Writing W_X=sum_{d in S_X}1/d and C_X^>=sum_{d in K_X}1/d,
each offset has weight >=1/(2X). Therefore

    W_X + C_X^>
      >= sum_{p in U_X} 1/[p log(X/p)] - o_theta(1/log X).           (SD)

This is a quantitative necessary tradeoff: missing medium-prime
capacity forces selections or above-square-root collisions.
The equality of constants also exposes the barrier: if every
medium prime is active, the argument yields no positive main term.
One cannot infer a positive uniform density of sqrt(X)-rough hits
from the lower sieve alone.

## 2a. Adaptive threshold strictly beyond the square root

The same proof works with upper band endpoint X^kappa for any fixed
theta<kappa<1-theta. Now s=(1-u)/theta is still in a compact subset
of (1,3); all quotient lengths are at least X^(1-kappa)+O(1).
Define U_X(kappa) using the same gap-sensitive inactivity condition,
and C_X(kappa) as the harmonic mass of distinct rough rejected targets
with an earlier witness p>X^kappa. Then the general identity is

    integral_theta^kappa du/[u(1-u)]
      = log(kappa/(1-kappa)) + log((1-theta)/theta).

Subtracting the active part of this full band from (2), and dividing
by 2X as before, gives

    W_X + C_X(kappa)
      >= [ log((1-kappa)/kappa)
            + sum_{p in U_X(kappa)} 1/[p(1-log p/log X)]
            - o_{theta,kappa}(1) ] / log X.                    (SD-k)

For kappa<1/2 there is a positive baseline even without missing primes;
at kappa=1/2 the baseline vanishes exactly. For kappa>1/2 the baseline
is negative but the missing-prime term can more than compensate.

In particular suppose the missing weighted reciprocal mass in the
original band up to sqrt(X) is >=m0 for a fixed m0>0. Choose a fixed
1/2<kappa<1-theta so close to 1/2 that log(kappa/(1-kappa))<m0/2.
The missing sum can only grow when the band is enlarged. Consequently
for sufficiently large X (uniformly in n),

    W_X + C_X(kappa) >= m0/(3 log X).

Thus substantial medium-prime deficiency can push the necessary
large-prime witness threshold strictly beyond X^(1/2). Along a bounded-W
sequence, if these deficient dyadic scales have divergent harmonic
index mass sum_X 1/log X, so must the mass of above-X^kappa collisions.
This is a conditional transfer, not a proof that such deficient scales
exist or that their larger collisions are impossible.

Combined with the factor-localization estimate at theta0<theta,
the surviving source offsets and their least prime factors must
both exceed X^kappa/Q, after an o(1) loss. The choice of kappa is
fixed in terms of theta,m0; a varying kappa approaching 1-theta
would require an additional uniform endpoint error analysis.

## 3. Amortize primes delayed beyond their square

Fix 0<delta<1/theta-2 and 4<=L<=M<=n/2. Sum (SD) over dyadic
X in [L,M]. Blocks are disjoint. For any prime

    sqrt(L)<=p<=M^(1/(2+delta)),    a(p)>=p^(2+delta),

every dyadic X in [p^2, p^(2+delta)/2] is in [L,M], has
X^theta<p<=sqrt(X), and a(p)+p>=2X. The contribution from this
prime is

    (1/p) sum_{p^2<=2^j<=p^(2+delta)/2}
                      1/(j log 2-log p)
      = [log(1+delta)/log 2 + O_delta(1/log p)]/p.

The integral comparison follows from monotonicity of 1/t; replacing
endpoints by nearest dyadic values changes the sum by O(1/log p).
All other unavailable-prime terms are nonnegative. For sufficiently
large L, we therefore get the convenient uniform bound

    W(n) + sum_{L<=X<=M, X dyadic} C_X^>
        >= c_delta sum_{sqrt(L)<=p<=M^(1/(2+delta)),
                        a(p)>=p^(2+delta)} 1/p
              - e_theta(L) sum_{L<=X<=M, X dyadic} 1/log X,         (6)

where c_delta=log(1+delta)/(2 log 2)>0 and e_theta(L)->0.
For a growing polylogarithmic L and M=n^epsilon with fixed epsilon
in (0,1), the last term is o(log log n).

The cutoff in (6) could be sharpened by retaining the exact
per-prime dyadic kernel in (SD) and using all primes in the band,
rather than just the very delayed subset. If a bounded-weight
sequence has reciprocal mass of square-delayed primes comparable
to log log n in this range, it MUST sustain comparable large-prime
collision mass. Conversely, if W and this large-prime collision
mass are o(log log n), then that square-delayed reciprocal mass
is o(log log n). Neither statement alone rules out bounded W.

## 4. Alignment with previous reductions

PR #15 localizes relaxed-rough collisions with d-dependent cutoff
d^theta. To apply its estimates to the current constant cutoff
X^theta on d in [X,2X), choose any fixed theta0<theta. For all
sufficiently large X, d^theta0 < X^theta. All hits counted here
are therefore relaxed-rough at exponent theta0. With sufficiently
large polylogarithmic L and Q=ceil((log n)^2), that reduction
eliminates initial-zero, high prime-to-offset, and factor-separated
witnesses with o(1) total harmonic loss. In the resulting K_X,
at least one witness can be restricted to

    sqrt(X)<p<=min(d-a, a Q, r(a) Q),     a>0,

where r(a) is the least prime factor of the owner translate.
In particular a>sqrt(X)/Q and r(a)>sqrt(X)/Q.
For hits contributing to (1) through absence of every active
medium divisor, every witness is already above sqrt(X).
Define the balanced large-witness subset of those hits explicitly;
discard hits with only eliminated witnesses by the same union bound.
It is NOT valid to replace K_X by its balanced large-witness
subset without accounting for removed hits, nor to claim that all
rough rejected offsets belong to K_X.

The exact signed-prime finite dual in PR #14 proves there is no
finite LP integrality gap. Equations (SD) and (6) supply an analytic
constraint for its missing uniform certificate. The next
mathematical target is a joint bound on the above-square-root
balanced witnesses and on the missing medium-prime mass across
scales. If the medium band is nearly all acquired, (SD) has
little leverage; if it is substantially unavailable, the large
witnesses can still compensate. We have not proved a contradiction
in either case. In particular (6) cannot be used to infer
divergence from delayed primes without controlling the collision
term. No alteration of the full or proper-only statements.

## 5. Exact finite regression

scripts/check_half_scale_acquisition.js was executed in JS with
exact small-integer counts for n=3..1024 and 2048,4096,8192,
both conventions, theta=2/5 (integer cutoff z=floor(X^(2/5))).
Results: 2050 inputs, 14428 blocks, 200082 rough hits, 36832
medium incidences (6 inactive and 36826 active), 164190 hits with
no active medium divisor (127310 selected, 36880 rejected with
large witnesses). All finite inequalities passed. The sharper
gap cutoff did not remove any additional medium incidences in
this range; do not infer a quantitative gain from this test.

A separate exact BigInt gcd test of 16 constructed CRT prefixes
uses n=1+k*prod_{q<=2X-1,q!=p} q with n=3 mod p, p>=5.
The selected prefix is computed without factoring the enormous n.
The chosen medium prime is never acquired by the end of the prefix.
Among 88 rough p-hits, 78 have no active medium factor and all
their earlier blockers have primes >sqrt(X); the other 10 have
an active medium factor. This exercises the missing-prime case
that is rare in the ordinary scan. These tests check the finite
cover only, not the analytic linear-sieve constants, convergence,
or any asymptotic inequality.

Dependencies: PR #11 https://github.com/Svyable/erdos-460/pull/11 ;
PR #14 https://github.com/Svyable/erdos-460/pull/14 ;
PR #15 https://github.com/Svyable/erdos-460/pull/15 .
No root dependency changes. No independent referee report.
