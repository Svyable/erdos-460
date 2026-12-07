# Exact signed-prime duals and the prefix obstruction

2026-12-07. Follow-up to the merged Tau Ceti pilot (PR #11,
merge 70036b8b189ec024975f178cf61a8ed2dccc2ee9).
This is an all-finite-input written exactness theorem and executable
regression, not an asymptotic solution of Erdős #460 or a priority claim.

## 1. Finite prefix formulation

Fix n>=2 and 1<=D<n. Let E be the offsets 1..D, deleting offsets whose
translate shares a prime with n if initial zero is used. Let S be the
greedy selected positive offsets in E. Define C(d)={a in E: a=d or
(a<d and gcd(n-a,n-d)>1)}. Let F be the primes occurring in eligible
translates. Give each offset any nonnegative real cost c(a) (in
particular 1/a). The following LP has optimum sum_{a in S} c(a):

    minimize sum_a c(a) x_a
    x_a >= 0
    sum_{a in C(d)} x_a >= 1           (d in E)
    sum_{a in E: p|n-a} x_a <= 1       (p in F).

The packing inequalities suffice; full prime acquisition equalities
are unnecessary, so the statement applies to prefixes. Indeed S is
feasible. Induct in increasing offset order. If d is rejected,
an earlier selected offset sharing a prime has x>=1, forcing x_d=0.
If d is selected, all earlier columns covering d were rejected
(because selected translates are pairwise coprime), hence x_d>=1.
For every selected translate >1 the prime packing inequality also
forces x_d<=1; the translate 1 has no prime, but excess mass there
cannot improve a nonnegative cost. Thus the LP is exact even for
zero cost and neither an integrality-gap estimate nor a numerical
conjecture is needed.

## 2. Explicit exact dual without a general LP solver

The weak dual is

    y_d >= 0, t_p >= 0
    sum_{d: a in C(d)} y_d - sum_{p|n-a} t_p <= c(a)
    objective sum_d y_d - sum_p t_p.

It is the negative-price specialization of UnifiedOwnerCover.md.
For prefixes, each p is owned at most once. Thus for t_p>=0 its
negative contribution summed over actual selected columns is at
least -t_p, even if the prime has not yet been acquired. Summing the
column inequalities proves the lower bound for every feasible dual.

Here is a constructive exactness proof, independent of strong duality.
Start all y,t at zero. Process a in E in strictly decreasing order.

* If a is selected, put y_a=c(a)+sum_{p|n-a} t_p. No strictly later
  selected demand shares a prime with n-a. This makes column a tight.
* Otherwise y_a=0. Compute its excess e=max(0, current column load
  minus c(a)), counting each later selected demand at most once.
  If e>0, choose a prime q dividing n-a acquired by a selected offset
  strictly earlier than a; such a prime exists by greediness and
  eligibility. Increase t_q by e. This makes column a feasible.

Increasing a penalty can only decrease already processed column loads.
Setting y_a at a selected offset affects only its own or earlier
columns. A later step (smaller index) cannot increase the penalty
of a prime owned by an already processed selected offset, since
penalties are assigned only to strictly earlier owners. Consequently
selected columns remain tight throughout. All nonzero penalties
are on positively acquired primes. Finally

    sum_{d in E} y_d - sum_{p in F} t_p
        = sum_{a in S} c(a),

by the disjoint ownership of the penalized primes. This proves exact
duality with nonpositive signed prices for every n,D,b,c.

This construction uses the greedy owner map to PRODUCE the certificate.
An independent verifier does NOT need that map. Exactness therefore
gives a useful proof certificate and a reduction, not a faster greedy
algorithm or a divergent analytic lower bound.

## 3. Why uniform prefix divergence is impossible

The exact dual also exposes an obstruction to a tempting strategy.
Fix D>=2, take M the product of all primes <=D and choose n>D+1.

* Initial zero included: choose n=0 mod M. Offset 1 is selected,
  and every d=2..D is already blocked by a prime dividing d and n.
  The prefix weight is exactly 1.
* No initial zero: choose n=1 mod M. Offset 1 is selected, offset 2
  is coprime to its translate, and every d=3..D shares a prime
  dividing d-1 with n-1. The prefix weight is exactly 3/2.

Each congruence has arbitrarily large solutions for fixed D. By
section 2 the exact optimal signed dual for these prefixes is equally
bounded. Thus it is impossible to get an unbounded lower certificate
from a fixed cutoff uniformly in n, however sophisticated the dual.
This also yields explicit bounded profinite prefix examples.
It does NOT imply bounded full truncated weight along any sequence;
the unexamined tail may diverge. To get uniform divergence, a
successful certificate must use n-dependent scales and arithmetic
height (or some other constraint absent in fixed-prefix models).
The earlier polylogarithmic height localization is still essential.

## 4. Executed regression

scripts/check_signed_prime_dual.py was executed locally using integer
costs floor(2^40/a), exact integer prices, and an independent verifier.
It checks all n=2..512 and 768,954,1024,2048,4096,8192,16384, in both
initial conventions. Two strategies choose the earliest or latest
earlier blocking owner. The verification checks every eligible
column, nonnegativity and prime eligibility, and the net objective.

    PASS: 1036 inputs; 2072 exact signed certificates; 521132 column checks
    earliest: 45 nonzero penalty cases; max penalty/rounded W=0.021080264040 at (213, False, 1)
    latest: 45 nonzero penalty cases; max penalty/rounded W=0.021080264040 at (213, False, 1)
    PASS: 3074 proper-prefix certificates; 163840 column checks
    n=954 earliest penalties: [(2, 12092330076), (17, 6862517796)]

All certificates attain the exact integer-cost greedy weight, not
necessarily the unrounded real harmonic sum. The written proof works
for real costs. The observed small penalty ratios are finite
diagnostics, not a universal estimate; no scaling law is asserted.

## 5. Next precise analytic task

For an explicit nonnegative demand profile y on n-dependent rough
blocks, derive upper bounds on the total required penalties rather
than relying on the owner-dependent backward construction. In
particular, any explicit choice t>=0 with the dual column inequalities
and sum y - sum t -> infinity uniformly in n would settle pointwise
divergence. The exactness theorem proves there is no intrinsic LP
integrality obstruction, but does not supply such a choice. The
Selberg block capacities and height bounds from PR #10/#11 remain
the tools to estimate the penalty budget without computing S.

The Lean extension owner_cover_signed_dual checks the abstract weak
duality inequality with an exact owner partition (arbitrary signed
prices). The all-input constructive exactness, packing formulation,
prefix obstruction and analytic penalty estimates remain written.
Root 4.36 toolchain, Comparator and registry statements unchanged.
