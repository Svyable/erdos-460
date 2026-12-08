# Long-range collision budget and growing-complexity obstruction

2026-12-07. Follow-up to merged PR #22 (squash 9d293f541d98e8784e08567eb70ce958e71506b1).
This note gives written analytic reductions for full pointwise #460, both
initial conventions. No new analytic Lean certification, priority, or
pointwise solution claimed. Uses the reciprocal Selberg interval bound
from merged #11, the sharp linear-sieve deficit from merged #22, and
the factor/height localization of #15 (still a separate research PR).

## 1. Uniform small-gap suppression

Fix 1/3<theta<1/2. Let X>=2 be dyadic with 2X<=n, and let R_X be the
positive offsets X<=d<2X with n-d free of prime factors <=X^theta.
A blocking witness is (a,p), where a<d is the unique owner of prime p,
including a=0 in the initial-zero convention. Then p divides d-a and
p>X^theta. For 1<=H<=X define C_X(H) to be the harmonic weight of
distinct rejected rough targets having some witness with d-a<=H.

For each prime p in (X^theta,H], its owner is unique. The corresponding
target translates divided by p lie in a consecutive positive integer
interval of length at most floor(H/p)+1, and are X^theta-rough.
The reciprocal Selberg bound from ReciprocalSelbergBlockers.md, at cutoff
floor((H/p)^eta) with eta=min(theta/2,1/4), and the trivial bound when the
cutoff is small, give the uniform estimate

    # hits for this p <= C_theta H/[p log(2+H/p)].

The w^2 error is absorbed because eta<=1/4; log w is comparable to
log(2+H/p) for sufficiently large H/p, and w<=X^theta. The interval
may be shorter; use its actual length in the remainder and bound its
main mass by H/p+1. For H<X^theta there are no such witnesses.

Group the primes in dyadic bins H/2^(j+1)<p<=H/2^j, truncated at
X^theta. For bins intersecting this range, the Chebyshev upper prime
count gives sum 1/p <= C_theta/log X (for large X; the partial bin is
bounded by the enclosing bin). On each bin log(2+H/p)>=c(1+j).
There are O(1+log(H/X^theta)) bins. Thus

    C_X(H) <= C_theta (H/X) *
              log(2+log(H/X^theta))/log X.                  (SG)

Here and below a bin sum counts all witnesses, so it upper bounds the
weight of distinct targets even when they have multiple witnesses.
No height budget or bound on W is required.

For B>2 choose H_X=floor(X/(log log X)^B) at sufficiently large X.
Then the total small-gap mass on dyadic blocks X>=L is

    <= C_theta,B sum_{j>=log_2 L} (log j)^(1-B)/j
    <= C_theta,B (log log L)^(2-B) = o(1).                   (SG-tail)

If we restrict the witness band to p<=X^(1-delta) for fixed delta>0,
one can take B>1: log(H_X/p)>=delta log X/2 for large X, and the
prime harmonic mass of (X^theta,X^(1-delta)] is bounded. This
sharper variant is optional; (SG-tail) holds without a band cap.
In particular the gap restriction is stronger than merely removing
a fixed power-sized gap X^beta, beta<1.

## 2. Amortized interior quotient budget, uniform in a moving cutoff

Fix theta as above, and let 0<delta<=1/4 (possibly depending on n).
Consider witnesses in the interior band

    X^theta < p <= X^(1-delta).

For a fixed p and its unique owner a(p), the ordinary block capacity
proved in #11 is <=C_theta/[p log(2+X/p)] in harmonic weight.
Its use for the constant cutoff X^theta is direct: cofactors are
X^theta-rough and the interval has length <=X/p+1.

Only dyadic X with

    log p/(1-delta) <= log X < log p/theta

can contribute. Put t=log X-log p. The dyadic spacing in t is log 2,
and t ranges between delta log p/(1-delta) and
(1/theta-1) log p. If delta log p>=1, comparison of the decreasing
function 1/t with its integral gives

    sum over these X 1/log(2+X/p)
      <= C_theta [1+log(1/delta)].                           (IB)

Indeed the first term is <=1, the integral is at most
(1/log 2) log(((1/theta)-1)(1-delta)/delta), with harmless constants
for empty ranges. Consequently one p contributes, across ALL such
blocks, at most C_theta (1+log(1/delta))/p. The constant is
independent of delta as delta tends to zero subject to delta log p>=1.
This removes the generic log log p amplification in the interior
and is a global budget, not a bound charged independently at each scale.

Let P0=L^theta and define for each positive selected owner a

    M_L(a) = sum_{p|n-a, p>P0, p prime} a/p.

The finite sum counts distinct prime factors. For any family of such
owners with M_L(a)<=K, all their interior collision mass over
dyadic X>=L is bounded by

    C_int(K,delta) <= C_theta K (1+log(1/delta)) W(n),       (IC)

provided delta log P0>=1. This follows from summing (IB) over
p owned by a, using sum 1/p=M_L(a)/a, then over owners. No charge is
duplicated across dyadic scales. Initial zero is not included in (IC).

The quantity M_L(a) is an owner cost-amplification budget, not the
number of factors. A simpler sufficient condition for a subfamily
of witnesses is a<=Cp and at most J distinct contributing primes
at that owner; then their summed a/p is at most CJ, giving the same
bound with K=CJ. One may use a restriction to the actual relevant
prime band (p<=M if targets d<M) instead of all prime factors.

## 3. Three exceptional classes with growing thresholds

Let T=log log n, take a fixed sufficiently large A, L=ceil((log n)^A),
and sum over complete dyadic blocks L<=X<=n^epsilon for any fixed
0<epsilon<1. For large n choose

    delta=T^(-1/4),    C=T^(1/4),    J=floor(T^(1/4)).

Assume for contradiction that W(n) stays bounded along a sequence.
For witnesses with p<=X^(1-delta), a<=Cp, and an owner having at most
J distinct prime factors q>L^theta with a<=Cq, (IC) gives total mass
O_theta(T^(1/2) log T W)=o(T). The condition delta log P0>=1
holds since log P0>=A theta T. The same estimate also follows by
classifying owners with M_L(a)<=T^(1/2), without the separate C,J.

There is a uniform divergent supply of above-band witnesses even
WITHOUT assuming missing medium primes. Use equation (SD-k) in
HalfScaleAcquisitionDeficit.md with any fixed theta<kappa<1/2.
Its baseline log((1-kappa)/kappa)>0 and nonnegative missing term yield

    W(n) + sum_{L<=X<=n^epsilon} C_X(kappa)
       >= c_kappa log log n - O_{theta,kappa,A,epsilon}(log log log n+1)
          - o_theta,kappa(log log n),                       (S)

where C_X(kappa) counts distinct rough rejected targets with a witness
p>X^kappa. This follows by summing 1/log X over the dyadic indices;
the uniform error tends to zero with L. It does not presume a
positive missing-prime mass. If the hypothesis of PR #22 section 2a
holds, the threshold can instead be pushed above 1/2 on the deficient
scales, using their explicit weighted-index mass in place of T.

Use the earlier initial-owner height bound and (SG-tail) to discard
initial zero and short-gap witnesses with o(1) total loss. Use (IC)
to discard the regular positive witnesses with o(T) loss on a
bounded-W sequence. Discarding a witness class means removing the
targets with any witness of that class by an upper bound on their
union; a remaining target has no such witness. Consequently
the union of the following exceptional long-range positive-witness
classes MUST carry >=c T-o(T) harmonic mass on that sequence:

    E1: p > X^(1-delta) (short quotient interval);
    E2: a > C p (growing acquisition-delay ratio);
    E3: owner a has >J distinct prime factors q>L^theta
        with a<=Cq (growing multiplicity of comparable/larger primes).

Equivalently, after E1, the exceptional owners must have
M_L(a)>T^(1/2), using the alternative classification in section 2.
The two classifications are separate sufficient exclusions; do not
assert they are logically identical. They can be combined by
discarding both regular classes, since each has o(T) cost.
All these are necessary obstructions, NOT assertions that any
one individual exceptional class carries a specified fraction.
At least one class must carry >=(c/3)T-o(T) on a subsequence.

If we also invoke the written high-ratio/factor-separation bounds
in PR #15, at a weaker fixed exponent theta0<theta, all surviving
witnesses satisfy p<=min(d-a,a Q,r(a) Q) with Q=ceil((log n)^2),
and a,r(a)>=X^kappa/Q (r(a) the least prime factor of n-a).
The polylogarithmic L can be chosen sufficiently large for those
bounds as well. This is compatible with the current constant
cutoff X^theta because d<2X implies d^theta0<X^theta eventually.
No use of #15 is required for (SG), (IB), (IC), or the three-class
necessary obstruction. If #15 is used, its written status remains.

There is one additional arithmetic restriction on E3. For J+1
distinct such primes, each q>=a/C, so

    (a/C)^(J+1) <= product of these primes <= n-a < n.
    Hence a < C n^(1/(J+1)).

This is useful for locating the exceptional owners, not by itself
a contradiction: the remaining target scales may be subpolynomial.

## 4. What would settle the pointwise problem

The former question "control all balanced large-prime collisions"
has now been narrowed to these exceptional classes. A uniform
o(T) upper bound on their union along bounded-W sequences would
contradict (S). Alternatively, a uniform certificate controlling
only their net signed-dual penalty could suffice. There is NO
proof of those bounds here.

The short-quotient class cannot be ignored merely because its prime
exponent band shrinks: the harmonic multiplier in the upper sieve
becomes singular near p~X, and summing only prime reciprocal mass
does not bound its collisions. Late owners can have very little
reciprocal weight but substantial collision capacity. Large
multiplicity is constrained by arithmetic height, which is not
uniformly bounded at subpolynomial scales. These are real remaining
difficulties, not formalization tasks.

## 5. Regression and sources

The accompanying exact integer JS regression tests finite spacing,
deduplicated short-gap capacities, interior/exception partitions,
and the arithmetic product restriction on multiplicity. It is
not an empirical validation of sieve constants or a proof of the
asymptotic estimates. The analytic derivations remain written.

Executed regression at fixed test thresholds theta=2/5, kappa=9/20,
delta=1/4, C=2, J=1, H=floor(X/2), both initial conventions:
2,050 inputs, 14,428 complete dyadic blocks, 200,082 rough targets,
65,359 above-band rejected targets, 1,815 short-gap targets and 1,785
nonempty prime-spacing checks. After zero and short-gap exclusions,
4,043 targets had a regular witness and 52,782 had only exceptional
above-band witnesses (10,788 E1, 15,069 E2, 42,918 E3; overlapping).
7,412 rich-owner product-height checks passed. Counts across all
inputs and scales are not asymptotic frequencies. The test deliberately
uses small fixed thresholds rather than the moving asymptotic cutoffs.
The two Lean candidates formalize raw short-gap cardinality and its
finite aggregate over distinct prime labels; CI is required.

Sources:
- #11 reciprocal Selberg and unified dual: https://github.com/Svyable/erdos-460/pull/11
- #22 sharp linear sieve and adaptive cutoff: https://github.com/Svyable/erdos-460/pull/22
- #15 optional factor localization: https://github.com/Svyable/erdos-460/pull/15
- classical sieve formulas: https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/
- prior density-one result: https://arxiv.org/abs/2606.17955

No alteration to root dependency pins, Comparator, registry statements,
or upstream submission. Prior-art comparison incomplete.
