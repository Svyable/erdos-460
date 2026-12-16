# Activation-sensitive owner capacity and local saturation

Follow-up to merged #22 and the written normalization in PR #25.
Written analytic reduction for pointwise Erdős #460, either initial
convention. No proof of divergence, new analytic Lean certification,
or priority claim.

## 1. Audit: raw collective reciprocal mass is not the obstruction

Write a(p) for the unique acquisition offset of a prime p<n, zero
when the initial convention uses p|n. Every such prime is acquired
by the end, because the translate p itself would otherwise be
selected. For any cutoff P0, the raw complexity from PR #25 satisfies

    sum_{a>0 selected} (1/a) sum_{p|n-a, p>P0} a/p
      = sum_{P0<p<n, a(p)>0} 1/p.

For P0=(log n)^(A theta), Mertens' prime harmonic sum shows that
the right side is log log n - log log log n - O_A,theta(1).
Indeed the removed initially owned mass is <= log n/(P0 log P0),
which is o(1) for A theta>1. Thus the raw necessary lower bound
of order log log log n in #25, by itself, is automatic. Even an
upper restriction p<=2 n^epsilon for fixed epsilon leaves its
leading order unchanged if all those primes are counted regardless
of their acquisition times.

The refined statement about complexity restricted to expensive
owners is not automatically the same identity. Nevertheless any
successful upper bound must retain which primes are able to block
the rough targets in the relevant scales. The raw reciprocal sum
alone cannot be bounded by O(W) on a hypothetical bounded-W sequence
without already proving divergence. This note corrects the focus,
not the valid normalized supply or per-prime inequality in #25.

## 2. Acquisition-time attenuation

Fix 1/3<theta<kappa<1/2. For each complete dyadic block X<=d<2X
let R_X be its X^theta-rough offsets, and let c_X(p) be the ordinary
harmonic mass of later rough hits divisible by p in that block,
with p>X^kappa. The reciprocal Selberg interval estimate from
#11/#25 gives, uniformly in n,

    c_X(p) <= C_theta/[p log(2+X/p)].

This follows by bounding the consecutive interval of quotients
(n-d)/p, of length <=X/p+1, with cutoff
floor((X/p)^min(theta/2,1/4)); the squared error is absorbed
for X/p large, and the trivial count handles X/p bounded.

A positive-gap witness necessarily has

    a(p)+p < 2X,       X < p^(1/kappa).                 (support)

This is valid for a=0 as well. In particular the capacity is zero
if a+p >= 2 p^(1/kappa). Retain the support before summing, rather
than treating a late owner as if it could have blocked earlier hits.

For sufficiently large p put

    t_p = log log p,
    v(a,p) = 1 + log(1+a/p),
    rho(a,p) = [1 + log_+(log p/v(a,p))]/t_p,

where log_+(x)=max(0,log x). On the support, t(X)=log log X
differs from t_p by O_kappa(1). Also log(2+X/p) is comparable
to 1+max(0,log(X/p)), whose lower bound on the support is
c v(a,p) and whose upper bound is O_kappa(log p).
For the lower bound, use X>(a+p)/2, so log(2+X/p) is
at least log(2+(1+a/p)/2), which is comparable to v.
The dyadic spacing of log(X/p) is log 2. The initial bounded
range X/p<1 contains at most one dyadic block; otherwise compare
the decreasing reciprocal kernel with its integral. The sum
is at most C_kappa[1+log_+(log p/v)]. Consequently

    sum_X c_X(p)/t(X) <= C_theta,kappa rho(a(p),p)/p.     (A)

With an additional normalization log t(X), the corresponding
upper bound is C rho(a(p),p)/(p log t_p). Constants absorb the
bounded additive difference in the log-log arguments. These
are upper bounds on the entire eligible support, so hold for
every subset of blocks, including a restricted prefix.

The attenuation is significant for polynomial delays:
if a>=p^(1+delta) for fixed delta>0, rho<=C_delta/t_p.
More generally a>=p exp((log p)^beta) for 0<beta<1 implies
rho<=1-beta+O(1/t_p). The crude O(1/p) normalized bound from
#25 is recovered since rho=O(1). None of these observations
alone controls a/p, which can be very large.

## 3. Restrict to genuine activation windows and localize the source

Let T=log log n, L=ceil((log n)^A), and M=n^epsilon for a fixed
0<epsilon<1. Use the complete dyadic blocks L<=X<=M; for large n
they all satisfy 2X<=n. Take Q=ceil((log n)^2), with A kappa>4.
Define the eligible prime set F by the following conditions:

    a(p)>0, p<=a(p) Q,
    there exists a dyadic X in [L,M] with
      X^kappa<p, a(p)+p<2X.

Thus F depends on acquisition time, not just on eventual ownership.
The support implies p>L^kappa and a<p^(1/kappa)*2; p<=a Q
implies log a>=log p-log Q>=c log p, uniformly for large n
by the chosen A. Hence t(a)=log log a and t_p differ by at most
a fixed constant D. The same is true of t(X) and t_p whenever
p can witness a target in X. All these t values tend to infinity.

The discarded initial-zero and high-ratio witnesses have small
total normalized mass. For the former (A) bounds it by
C sum_{p|n,p>L^kappa} 1/p <= C log n/(L^kappa log(L^kappa)).
For the latter, sum the crude bound C/p in (A) at each positive
owner with p>aQ. Since the product of its distinct primes divides
n-a, the count of relevant prime factors is <=log n/log(L^kappa).
Consequently its normalized mass is <=
C log n/(a Q log(L^kappa)), and the total is at most

    C log n/(Q log(L^kappa)) W(n).

Both are o(1) on a bounded-W sequence. The same bounds apply with
the extra log t discount. There is no need to assume #15 is merged
or invoke its factor-separated estimate for this step.

For each positive owner define the activation-sensitive complexity

    B_n(a) = sum_{p in F, a(p)=a} (a/p) rho(a,p).

Unlike the raw sum in section 1, the full total B_n(a)/a retains
the finite activation support and the delay attenuation. It is
still an upper-envelope budget, not an exact count of collisions.

Call an owner locally regular if B_n(a)<=log t(a), and call the
others exceptional. Owners with no eligible factors contribute
zero and may be omitted (so t(a) need not be evaluated for a=1).
For each locally regular owner, using (A) and the extra discount,

    total over all its p and X of c_X(p)/(t(X) log t(X))
       <= C B_n(a)/(a log t(a)) <= C/a.               (R)

Thus the total weighted regular collision mass is O(W).
This uses a growing threshold at the OWNER scale, not a
global threshold chosen from n. It is valid even when the
number of eligible factors is large but their attenuated
reciprocal contribution is small.

## 4. A local saturation requirement, not just a global lower bound

For each integer k, let J_k be the dyadic blocks in [L,M] with
k<=t(X)<k+1. Use only complete slabs, meaning all dyadic blocks
whose t lies in that range belong to [L,M]. Their indices k
range from log(A T)+O(1) to T+O_epsilon(1).

The below-half sharp sieve deficit of merged #22 gives, uniformly
for all sufficiently large X,

    W_X+C_X(kappa) >= c/log X,

where C_X(kappa) counts distinct rejected rough targets with a
witness p>X^kappa. On any complete slab the dyadic sum of
1/log X is bounded below by a positive absolute constant:
write X=2^j, so the j range is
[e^k/log 2,e^(k+1)/log 2), and compare the reciprocal sum
with its integral. Therefore

    sum_{X in J_k} (W_X+C_X(kappa))/t(X) >= c0/k          (S)

for a fixed c0>0 and large k.

Define an explicit exceptional upper-envelope capacity

    E_k = sum_{p in F, owner exceptional}
          sum_{X in J_k, X^kappa<p, a(p)+p<2X}
                  1/[p t(X) log(2+X/p)].

All summands correspond to actual allowable activation windows.
This quantity can be calculated from the owner map without
counting the individual target collisions. The bound in section 2
gives exceptional normalized collision mass in J_k <=C1 E_k.
It is also bounded by C sum rho(a(p),p)/p over eligible exceptional
primes with t_p in [k-D,k+1+D], but the displayed local kernel
is at least as informative for restricted slabs. No lower bound
on actual collisions follows from a large E_k alone.

Call a complete slab deficient if E_k<c0/(2 C1 k).
On every deficient slab, (S) implies

    c0/(2k) <= normalized selected mass
                + normalized regular collision mass
                + normalized discarded-witness mass.

This follows by covering the distinct rejected targets by the
union of witness classes. Summing all class incidences is only
an upper bound; no disjointness of witnesses is required.
Divide each inequality by log(k+1). On the slab this factor
is comparable to 1/log t(X). Sum over deficient slabs and use
(R), disjointness of target blocks, and the discarded bounds:

    sum_{k deficient} 1/[k log(k+1)] <= C W(n) + o(1).    (LS)

Here the o(1) is asserted along bounded-W sequences; more
generally keep the displayed height terms. Constants depend
on the fixed theta,kappa,A,epsilon and not on n.

The weight of ALL complete slabs is

    sum_{k complete} 1/[k log(k+1)]
       = log log T - log log log T + O_A,epsilon(1),

which tends to infinity. Thus on a hypothetical bounded-W
sequence, deficient slabs carry a bounded amount of this
measure. In relative terms almost all the divergent weighted
slab measure must satisfy

    E_k >= c0/(2 C1 k).

This is a stronger local necessary condition than merely
requiring a large total reciprocal-prime sum. It forces
activation-sensitive exceptional capacity repeatedly across
log-log scales, not just in one cluster of prime sizes.
It does NOT claim the fraction of slabs by ordinary count
tends to one, nor that E_k measures actual collision mass.

## 5. Precisely what is not proved

To close the conjecture, one could prove that along a bounded-W
sequence there are deficient slabs with unbounded total
1/[k log(k+1)] measure. This would contradict (LS).
Alternatively, control the net signed-dual penalty from the
exceptional owners rather than their full upper envelope.
The arithmetic-height restriction alone does not show either:
the relevant offsets can be subpolynomial in n, and a translate
can have many prime factors in its activation window. We have
not established an all-input upper bound on E_k that forces
deficiency on a divergent set of slabs.

The finite regression uses a bit-length surrogate for the
logarithmic attenuation kernel, checks suffix bounds at every
tested acquisition cutoff, and verifies support and budget
regrouping on actual greedy inputs. It does not validate the
analytic Selberg estimate or the existence of deficient slabs.
Executed regression: 2,569,890 suffix cutoffs (prime dyadic exponents
3..2048), 2,046 empty-support checks, 1,026 greedy inputs (n=3..512
and 1024,2048,4096, both conventions), 3,961 eligible prime budgets,
11,005 active prime-block terms, 52,177 owner checks, and 1,091 discrete
slab regroupings. All assertions passed. Among 21,862 above-band
witness incidences, 10,477 were eligible under the fixed small test
thresholds and all had a matching activation row; the other 11,385
were explicitly excluded. The discrete local regular/exceptional
classification is a proxy, not a numerical test of (LS). The suffix
bound is also elementary: sum_{r=v..N} 1/r <= 1+log(N/v), and the
bit length of ceil(N/v), times 2, dominates this expression. The
script checks integer-floor versions, with an intentionally generous
constant; it does not calibrate analytic constants.
All asymptotic statements are written, not Lean-certified.

Sources: merged #11 https://github.com/Svyable/erdos-460/pull/11 ;
merged #22 https://github.com/Svyable/erdos-460/pull/22 ;
written normalization #25 https://github.com/Svyable/erdos-460/pull/25 .
No root dependency, production statement, or upstream submission change.
