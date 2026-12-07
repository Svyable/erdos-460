# Reciprocal Selberg specialization and localized blocker load

2026-12-07. Follow-up to PR #11 and PR #10 (immutable head
aea81be2ce6ef3f125f3c9872e15253961fa315f). Written deductions, a Lean
interface candidate and exact-rational finite regression, not a proof of
Erdos 460 or a certified port. Root toolchain and registry targets unchanged.

## 1. Specialize the released upper sieve to a consecutive interval

For integers b >= 0, H >= 0, let A = {b+1,...,b+H}, with unit weights,
X = H, nu(d) = 1/d for d>0 (nu(0)=0), and P the product of primes <= z,
where z is a positive integer. P is squarefree. The exact remainder for
every d|P is

    R_d = floor((b+H)/d) - floor(b/d) - H/d,   |R_d| < 1.

No uniform distribution assumption is needed. Coprime(P,m) means every
prime factor of m exceeds z (including m=1). Use the released Tau Ceti
normalized weights at the same cutoff z. On supported squarefree indices
g(d)=selbergTerms(d)=prod_{p|d} 1/(p-1), G=sum_{d<=z,d|P} g(d).
Tau Ceti proves G >= log z. Its weight is

    lambda_d = mu(d) d/G * sum_{l<=z,d|l,l|P} g(l).

Here is a direct sharp weight bound for the reciprocal-density case.
For d<=z dividing P, write l=dm, (m,d)=1. For every such m, all em
with e|d occur in the normalizer, and the (e,m) pairs are distinct
by unique prime factorization. Hence

    G >= sum_{m<=z/d,m|P,(m,d)=1} g(m) sum_{e|d} g(e)
      = d*g(d) * sum_{m<=z/d,m|P,(m,d)=1} g(m).

The equality uses prod_{p|d}(1+1/(p-1))=d*g(d). Thus |lambda_d|<=1;
off support or above cutoff it vanishes. In the released lambdaSquared
definition each ordered pair of supported indices contributes to exactly
one coefficient at lcm(d,e), a divisor of P. Triangle inequality and
|R_q|<1 give

    errSum(lambdaSquared(lambda)) <= (sum_{d<=z,d|P}|lambda_d|)^2 <= z^2.

Therefore, for z>=2, uniformly in the interval location,

    # {m in A : gcd(m,P)=1} <= H/log z + z^2.

This is a written specialization of the classical Selberg upper sieve,
not a new general sieve theorem. Lean probe constructs the reciprocal unit
sieve and exposes the logarithmic bound with the remainder explicit; the
floor count and weight/error simplification above are not yet Lean proved.
The exact-rational Python test checks 7,800 small intervals, the normalizer,
weight bound, quadratic identity and explicit remainder. It is not a proof.

## 2. Improved per-prime collision capacity

Fix 0<theta<1/2, input n, positive relaxed-rough offset d<n satisfying
P^-(n-d)>d^theta, and any earlier selected owner a>=0 with prime p dividing
n-a and n-d. (The initial zero owner is allowed.) Then d>=a+p and
d<p^(1/theta). On a dyadic block X<=d<2X, the p-hits correspond to
a consecutive interval of positive cofactors (n-d)/p of length H<=X/p+1.
Every relaxed-rough hit has a cofactor with no prime <= X^theta, since
any such prime would also divide n-d. For H sufficiently large, choose
z=floor(H^min(theta/2,1/4)); since H<=X+1, z<=X^theta for large X.
Section 1 gives a uniform O_theta(H/log(2H)) count, with bounded H
absorbed by a constant. The map H/log(2H) is increasing for H>=2;
the H=0,1 cases are absorbed as well. Since p<=d<2X, X/p>1/2, so
the harmonic load in the block is at most

    C_theta / [p log(2+X/p)].

This counts a superset of actual rejected hits; summing over owners remains
a valid union bound. The selected translates are pairwise coprime,
so each prime has at most one owner in each convention.

Summing the displayed bound over dyadic X from (a+p)/2 to p^(1/theta)
gives, for all p>=2,

    total load(a,p) <= C_theta log(2+log p)/p.

The dyadic index above p is j, and the denominator is comparable to 1+j;
there are O_theta(1+log p) such indices. This replaces the previous
O_theta(log p/p) raw capacity in PR #10. More precisely, when a+p is
below p^(1/theta), the dyadic harmonic sum yields

    load(a,p) <= (C_theta/p) *
      [1 + log((1+log(p^(1/theta)/p))/(1+log(1+a/p)))].

When a+p>=p^(1/theta) the load is zero. In particular for any fixed
delta>0, owners a>=p^(1+delta) have load O_{theta,delta}(1/p).
This improvement alone cannot sum all used primes to o(log log n).

## 3. Eliminate the ultra-late region with a summable tail

Fix 0<=beta<1. Call a prime owner ultra-late when

    a >= p^(1/theta) exp(-(log p)^beta).

Every blocked offset lies between this lower threshold and p^(1/theta).
For large p there are O(1+(log p)^beta) intersecting dyadic blocks, and
each has log(2+X/p) >= c_theta log p. Thus the total load per such prime is

    O_{theta,beta}(1/[p (log p)^(1-beta)]).

Because owners are unique, summing over *all* primes is an upper bound
independent of n and greedy weight. Chebyshev's upper bound on prime
counts on [2^j,2^(j+1)) makes the sum comparable to
sum_j j^(-(2-beta)), which converges. Restricting to offsets d>=L
forces p>L^theta; the tail is O_{theta,beta}((log L)^(beta-1)) as L tends
to infinity. The same estimate holds for hits satisfying the lower
threshold on d itself, even with an earlier owner. In particular that
near-cutoff strip contributes o(1) above polylogarithmic L.

This is an all-input collision elimination, not a density-one argument.
It does not eliminate the much wider range a<p^(1/theta) exp(-(log p)^beta).

## 4. Sharper height-budget bound and remaining obstruction

Write W for the full positive greedy weight. For d>=L and p>aQ with
a>0, use p>L^theta and the per-prime bound from section 2. For sufficiently
large L the ratio log(2+log p)/log p is decreasing, so the prime-factor
log budget at each owner gives

    load(high ratio) <= C_theta (log n)/Q *
                         [log(2+log L)/log L] * W.

For initial owner a=0, replace W/Q by 1/L^theta using p>L^theta.
These are improvements to the corresponding raw capacity bounds in PR #10.
For example Q=log n now gives o(1) above growing L on a bounded-W sequence.
Choose L=(log n)^A with A theta>1 for the initial owner. The relaxed lower
sieve still supplies c_theta log log n - O(log log log n) above L.

Thus along a hypothetical bounded-W sequence, the divergent remaining
collision mass must come from positive owners with

    d^theta < p <= a log n,   a < d < p^(1/theta),
    d < p^(1/theta) exp(-(log p)^beta).

The final condition is a restriction on hits, stronger than only excluding
ultra-late owners. This shrinks the region but does not prove the missing
global bound. In particular even the delayed-load O(1/p) can sum like
log log n over unrestricted prime owners. The quotient-sieve prerequisite
cover of PR #10 must be combined with the new block-level capacities;
do not treat the distinct prime ownership as statistical independence.

## Evidence and provenance

- Released Tau Ceti Selberg source, commit e0e414ce57522ba17560057ad0d7f2edab91bf0c:
  https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve.lean
- Normalizer bounds at the same commit:
  https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve/Bounds.lean
- Existing lower-sieve and delay constraints: https://github.com/Svyable/erdos-460/pull/10
- No priority claim; prior-art comparison incomplete. No independent kernel
  replay or exact-head Lean success asserted for this extension.
