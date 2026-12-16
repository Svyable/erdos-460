# Localize the owner factors and the divergent scales

2026-12-07. Follow-up to merged PR #11. Written analytic reductions, using the
classical upper/lower linear sieve and the reciprocal Selberg interval estimate
in ReciprocalSelbergBlockers.md. The finite regression is exact integer arithmetic;
the asymptotic statements are not Lean-certified. No solution or priority claim.

## 1. Uniform dyadic upper bound for every admissible set

Let S be any set of positive offsets a<n whose positive translates n-a are
pairwise coprime (greediness is unnecessary). Write r(a) for the least prime
factor of n-a, with r(a)=infinity when n-a=1.

For X>=2, on [X,2X) the number of selected offsets with r(a)<=z is at
most pi(z): the map a -> r(a) is injective on these offsets, since sharing
a prime factor violates coprimality. The other offsets are counted by the
z-rough integers in the interval of translates of length at most X.
Use z=floor(X^(1/4)) for large X. The reciprocal Selberg estimate from
ReciprocalSelbergBlockers.md gives

    # {a in S : X<=a<2X} <= pi(z) + X/log z + z^2
                         <= C X/log X.

Constants cover bounded X and n<=2. Hence the harmonic weight of a
dyadic block is O(1/log X), uniformly in n and S. In particular

    W(n) <= C (1+log log(n+2)),
    sum_{a in S, a>=n^epsilon} 1/a <= C (1+log(1/epsilon))

for fixed 0<epsilon<1; sum the reciprocal dyadic indices, allowing a
partially intersecting block. Thus the full divergence question is equivalent
to divergence of the prefix below n^epsilon for every fixed epsilon>0
(and proving it for any one fixed epsilon is sufficient).

This is an upper localization, not a lower bound. Polynomial-length
prime-gap acquisition deadlines from SemiprimeDeadlines.md do not remove
any candidate columns in the sub-n^epsilon prefix if epsilon<21/40:
the BHP upper deadline is itself at least n^(21/40).

## 2. The small-factor part is uniformly summable

For fixed B>0 and sufficiently large X, offsets in [X,2X) with
r(a)<=a/(log a)^B have r(a)<=2X/(log X)^B. Injectivity of r and the
classical Chebyshev upper bound pi(t)<=C t/log t give

    # such owners <= C_B X/(log X)^(B+1),
    sum_{a>=L, r(a)<=a/(log a)^B} 1/a <= C_B/(log L)^B.

Use the dyadic sum of j^(-B-1) for L sufficiently large. This is uniform
in n and both conventions, indeed all admissible sets. Consequently
pointwise divergence is equivalent to divergence of the selected
near-rough weight r(a)>a/(log a)^B for any fixed B>0. These are not
forced-rough offsets: r(a) can still be <=a. No uniform lower sieve at
this near-linear cutoff is asserted.

A useful limitation on an earlier proof direction: for the raw distinct-large
semiprime deadline certificate in SemiprimeDeadlines.md, every positive
earlier q-owner satisfies q | d-a(q), so d>=q+1. Its earliest raw deadline
D_q also exceeds q. Therefore

    sum_{q>sqrt(n)} 1/D_q <= sum_{sqrt(n)<q<n} 1/q = O(1).

The final upper bound follows by Chebyshev and summing dyadic prime bins.
The raw large-prime deadline certificate alone cannot diverge. This does
not bound the refined gap deadline d-q, which may be much smaller, nor
all possible signed certificates. Focus on subpolynomial offset scales.

## 3. New factor-localized collision bound

Fix 0<theta<1/2. Consider a rejected positive offset d>=L with n-d
having no prime factor <=d^theta. A witness (a,p) consists of a selected
earlier owner (including initial zero when used) with p|n-a and p|n-d.
The gap d-a is a positive multiple of p; thus

    d^theta < p <= d,  d < p^(1/theta).

Section 2 of ReciprocalSelbergBlockers.md bounds the total harmonic load
of one owner-prime pair over all such offsets by

    K_theta log(2+log p)/p.

That upper bound retains roughness of the cofactor (n-d)/p, and follows
by applying the reciprocal Selberg estimate on dyadic offset blocks and
summing O(1/[p log(2+X/p)]). We invoke it as a written deduction, not as
a formalized asymptotic theorem.

Choose Q>=2. Call a positive witness factor-separated when p>Q*r(a).
Group these witnesses by dyadic prime bins P<=p<2P, P=2^j. Only
P>L^theta/2 can appear. Each owner in such a bin has r(a)<2P/Q.
The least primes of different selected owners are distinct. Thus there
are at most pi(floor((2P-1)/Q)) such owners when Q is a positive integer;
for real Q use pi(floor(2P/Q)) as a slightly weaker bound. Each owner
has at most log(n)/log(P) distinct prime factors in the bin, by the
arithmetic height budget (their product divides n-a<n).

Assume L is large and Q<=L^(theta/2), so log(P/Q) is comparable to
log(P) uniformly over relevant bins, with constants depending on theta.
The Chebyshev bound and the per-prime capacity give

    total bin load <= C_theta (P/[Q log P])
                  * (log n/log P) * log(2+log P)/P
                 = C_theta (log n)/Q * log(2+log P)/(log P)^2.

Sum over j>=floor(log_2(L^theta))-1. The elementary integral estimate
sum_{j>=J} log(2+j)/j^2 = O(log(2+J)/J) gives the all-input estimate

    factor-separated rejected mass above L
      <= C_theta (log n)/Q * log(2+log L)/log L.       (FL)

Here the mass is the union of hits having at least one factor-separated
positive witness. Summing all witnesses is safe overcounting. No bounded-W
assumption or distribution of the owners is needed. Prime factors of
the same owner may be heavily correlated; the proof does not assume
independence. The initial zero owner is handled separately.

## 4. Combine with the offset-ratio and initial-owner exclusions

Take Q=ceil((log n)^2) and L=ceil((log n)^A) for fixed A with A theta>4
and A sufficiently large that Q<=L^(theta/2). Formula (FL) is o(1).
The initial owner load is O_theta(log n * log(2+log L)/(L^theta log L))
by the height bound and p>L^theta. For positive witnesses p>aQ, the
height-localized bound from ReciprocalSelbergBlockers.md is

    C_theta (log n)/Q * log(2+log L)/log L * W(n).

Section 1 makes it o(1) uniformly, without a bounded-W hypothesis.
Consequently the relaxed lower-sieve supply above L (PR #10) gives
the following more restrictive obstruction:

    W(n) + C_balanced(n)
       >= c_theta log log n - O_theta,A(log log log n+1) - o(1),

where C_balanced counts only rejected relaxed-rough offsets d>=L
having at least one positive witness satisfying simultaneously

    d^theta < p <= min(d-a, a Q, r(a) Q),
    p | n-a, p | n-d,  a<d.

We may also discard the ultra-late hit strip from the previous note
with o(1) loss. The initial zero and high-ratio mass are counted at
most by the excluded unions, so there is no hidden lower-bound addition.

In particular for any fixed 0<kappa<theta, choose A also satisfying
A(theta-kappa)>2. Then every surviving owner obeys

    r(a)>d^theta/Q > d^kappa >= a^kappa

for sufficiently large n. The middle strict inequality follows from
d>=L and Q<=2(log n)^2. Thus the remaining collisions have an
a^kappa-rough selected source and a d^theta-rough rejected target.
This closes the factor-localization reduction, not the divergence proof.
We can restrict the relaxed lower-sieve supply to d<n^epsilon for
any fixed epsilon>0 with only an O_theta,epsilon(1) loss in the lower
bound (sum its dyadic lower estimates up to n^epsilon directly).

## 5. Next precise analytic obligation

Show that the balanced-owner collision mass in section 4 is
o(log log n) along every sequence with W bounded, or construct an
explicit signed dual on this restricted graph with divergent total.
All initial-zero, high owner-offset-ratio and high within-owner-factor
ratio witnesses have now been removed uniformly. Small-factor selected
owners have summable weight, but they may still block many targets;
one cannot replace their total collision load by their weight without
a new argument. In particular (FL) only handles a large ratio between
a blocking prime and the least prime of its owner, not the entire
delayed-prime region. The balanced case is open.

The finite test scripts/check_owner_factor_localization.js checks the
small-factor injection, exact bin cardinality and product/height caps,
and union mass <= sum of pair capacities for theta=1/3, both conventions,
n=3..512, Q=2,4,8. Observed run: 1020 inputs; 4837 nonempty bin tests;
24576 small-factor tests; 5927 factor-separated owner-prime pairs;
14783 rejected hits with a separated witness (9240 with only separated
witnesses and 5543 with mixed witnesses; counts include repeated Q).
These are exact finite checks of combinatorial inequalities, not a test
of the asymptotic Selberg or Chebyshev estimates.

Sources: PR #10 https://github.com/Svyable/erdos-460/pull/10 ;
merged PR #11 https://github.com/Svyable/erdos-460/pull/11 ;
Tau Ceti release e0e414ce57522ba17560057ad0d7f2edab91bf0c;
Kevin Ford's sieve lecture notes https://ford126.web.illinois.edu/sieve2023.pdf .
Prior-art comparison incomplete; do not claim novelty.
