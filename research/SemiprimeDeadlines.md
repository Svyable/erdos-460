# Semiprime deadlines and a deduplicated large-prime owner certificate

2026-12-07. A new written reduction for the full pointwise truncated
Erdos #460 question, in either initial convention. No solution, novelty
or formal certification claimed. Builds on the delayed-prime reductions
in PR #10 and the Tau Ceti pilot PR #11.

## 1. Exact semiprime deadlines

For p<n prime let a(p) be its unique acquisition offset, including
zero if that convention is used and p divides n. Existence follows
because the translate p itself must be accepted unless p is already
used. Uniqueness follows from pairwise coprimality.

For primes p,q (not necessarily distinct) with pq<n let d=n-pq.
Then

    min(a(p),a(q)) <= d.

Indeed at offset d either the semiprime is selected, or an earlier
selected translate (or initial zero) shares a prime factor p or q.
If a(p)>d, the stronger conclusion a(q)<d holds, since selection
at d would acquire p as well.

In particular if d<q, then a(p)<=d. Otherwise a(q)<d and q divides
the positive gap d-a(q), an impossibility. This includes initial
zero. The same argument works for any translate p^k v whose prime
factors other than p exceed d. This is an unconditional finite
deadline certificate, not an independence or sieve assertion.

## 2. Pointwise acquisition bound from classical prime gaps

Let alpha=21/40=0.525. Baker-Harman-Pintz (2001, Theorem 1) gives
a prime in [x-x^alpha,x] for all sufficiently large real x.
Take x=n/p-1 (so pq<n even if n/p is prime), obtaining q with

    n/p - 1 - (n/p-1)^alpha <= q <= n/p-1,
    0<d=n-pq <= p(1+(n/p)^alpha) <= 2 n^alpha p^(1-alpha).

Uniformly for p<=n^(19/59-epsilon), for any fixed epsilon>0 with
19/59-epsilon>0, q>=n/(2p) for all sufficiently large n, and

    d/q <= 4 n^(-(1-alpha)) p^(2-alpha)
         <= 4 n^(-(2-alpha)epsilon) -> 0.

Here (1-alpha)/(2-alpha)=19/59. By section 1, for every such prime,

    a(p) <= 2 n^(21/40) p^(19/40).

In particular all primes <=n^(19/59-epsilon) have been acquired
by the following exponent:

    21/40 + (19/40)*(19/59-epsilon)
      = 40/59 - (19/40)epsilon.

Thus the latest possible acquisition for this range is at most
2 n^(40/59 - 19 epsilon/40). This bound includes initially used
primes trivially. The classical prime-gap theorem is an external
analytic input, not part of our Lean development. We deliberately
use the established 2001 exponent, not a claim about the latest record.

More generally any uniform prime-gap exponent alpha in (0,1)
gives the threshold (1-alpha)/(2-alpha) and the analogous bound.
This excludes polynomially late acquisitions for small primes;
it does not exclude all delayed blockers, and does not directly
bound their later collision load.

## 3. Amortized prerequisite accounting without double charging

Take any finite collection of semiprime deadline edges (p,q,d),
d=n-pq>0, for which a(p)>d and a(q)>0. Such edges arise whenever
a delayed-prime quotient in the previous reduction is itself prime.
For every distinct q define D_q=min of the incident deadlines.

By section 1, a(q)<D_q. For arbitrary q the arithmetic height
bound at each selected positive owner yields the weighted certificate

    sum_q log(q)/D_q <= (log n) W(n).

Indeed group the left side by actual owners a; each group's cost
is <=(1/a) sum_{q|n-a}log q <= log(n)/a. No repeated charge for q
across windows or p is allowed: use its earliest deadline only.

For q>sqrt(n) a much stronger certificate holds:

    W(n) >= sum_{distinct q>sqrt(n)} 1/D_q.

Distinct q in this range cannot share any selected translate:
their product would exceed n, while each selected translate is <n.
This accounts for the large-prime cascade in units of actual selected
offsets, not just reciprocal prime mass. Initial-zero owners must
be excluded (they contribute no positive weight); at most one
such large prime can divide n.

For any finite edge collection with deadlines <=D, each fixed
q can occur at most floor((D-1)/q)+1 times, because the deadlines
for distinct p are spaced by q. Therefore, for q>sqrt(n), one
also has

    W(n) >= sum_edges 1/[d (floor((D-1)/q)+1)].

For multiple scales, taking earliest deadline per q gives a sharper
certificate than summing independent per-scale lower bounds.
If the same q is charged at multiple scales, the global minimum
deadline is used, never a sum of separate charges.

## 4. What would close the problem, and what does not

If for every fixed C and all sufficiently large n with W(n)<=C
one could produce delayed-prime semiprime edges whose distinct
q>sqrt(n) deadline cost exceeds C, pointwise divergence would
follow. No such uniform construction is proved.

The lower linear sieve from PR #10 supplies rough quotients, not
necessarily prime quotients, and cannot be substituted for a
short-interval prime lower bound. A short-interval existence
theorem at polynomial scales is not enough to give divergent
harmonic mass. This is the precise limitation of this route.
The prior reciprocal Selberg bound remains applicable to all
rough quotients and the medium/large alternative.

## 5. Evidence

scripts/check_semiprime_deadlines.py was executed locally with
Python exact rational arithmetic for 3<=n<=2048 and both conventions.
4,092 greedy inputs, 992,668 semiprime edges with q>sqrt(n),
224,586 forced deadlines (d<q), 1,407 charged edges, 25 repeated
large-prime charges deduplicated. All assertions passed. The largest
observed certificate/full-weight ratio was 0.0764609503003823;
the certificate is presently weak on these small inputs and
is not numerical evidence of divergence.

The finite Lean candidates isolate the strict earlier-q witness and
the impossible-large-q obstruction. These require exact-head CI.
The analytic prime-gap bound and amortized cost inequalities are written.

External source:
R. C. Baker, G. Harman, J. Pintz, The difference between consecutive
primes, II, Proc. London Math. Soc. 83 (2001), 532-562,
https://doi.org/10.1112/plms/83.3.532 .
Related work: https://arxiv.org/abs/2606.17955 ;
https://www.erdosproblems.com/forum/thread/460 .
No novelty claim; full prior-art comparison remains incomplete.
