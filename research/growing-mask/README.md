# Growing-wheel lift obstruction: the upper deep residual alone

## Verdict

A written unconditional analytic result (classical fundamental lemma
and Mertens theorem), a separate Lean-certified finite CRT pair core,
and exact computational controls. Not a pointwise solution or a
bounded subsequence. No estimate from PR95 is needed for the
lower bound on the forced arithmetic residual itself. PR114's
adaptive threshold is used only as a comparison of predicates.
Base f1f50e81bb4cd59aa74103974ea60395b4770859; #95 and #114 read,
as well as the live #119/#120 competing approaches. No transfers
of proof status from those branches. This extends the fixed-modulus
result in FullRoughResidueMeans.md to a growing primorial modulus.

## Spec

Let B_b(n) be the strict positive offset scan: 0<a<n, marks n-a,
pairwise coprime to all earlier selected marks; b=true also requires
coprimality to n. Let P^-(1)=infinity. For both conventions every
a with P^-(n-a)>a is selected (the shared prime would divide a
positive difference <=a). No change of convention or offset cutoff.

Fix real constants
    0 < alpha < gamma < beta < 1,
    0<c1<=c2.
Write X=log N, Q=P(Y)=product of primes <=Y. Allow Y and the
prescribed residue r mod Q to vary arbitrarily with N, subject to
    c1 X <= Y <= c2 X,
    1<=H<=N,   H/Q >= exp(X^beta).
All endpoints are the ACTUAL integers n in (N,N+H] congruent
to r mod Q, uniformly sampled. There are M=H/Q+O(1) of them.
The hypotheses allow Q as large as N exp(-X^beta) for H=N.
They do not include the single exact primorial endpoint n=Q.

Let A=ceil(exp(X^alpha)), B=floor(exp(X^gamma)), and define
    T(n)=sum_{A<=a<=B, P^-(n-a)>a^2} 1/a.
For sufficiently large N these are strict positive offsets with
a^2<n. The test is stronger than ordinary forced roughness.

**Theorem (written).** Uniformly in every admissible Y,r,H,
    E T = (e^(-EulerGamma)/2)(gamma-alpha) log X + o(log X),
    Var(T) = O(X^(gamma-1) log X + o(1)),
where the o(1) in the variance can be bounded by the sieve errors
below. In particular Var(T)=o(1), and for every fixed C,
    Pr(T<=C) = o(1)
uniformly. A quantitative bound for the latter is
O(X^(gamma-1)/log X)+o(1/log^2 X).
Thus the upper deep residual itself diverges in probability within
every such moving CRT class, not merely the full selected weight.

## 1. Conditional one-point mass

Write V(z)=product_{p<=z}(1-1/p) and
    e_a=1_{gcd(r-a,Q)=1}
where the gcd may be taken with the absolute difference.
The small-prime mask is deterministic; e_a=0 implies the
actual event is empty. For e_a=1, the remaining conditions
for p in (Y,a^2] each exclude one residue class of the integer
parameter k in n=r+Qk, because p is coprime to Q.
The complete-period model has probability
    v_a=e_a V(a^2)/V(Y).
This is an exact CRT formula, not an independence assumption
about the finite interval of lifts.

Use the standard sequence-level fundamental lemma of the
dimension-one or dimension-two beta sieve (for example the
statement used in main's FullVarianceLogShells.md, Li Lemma 4.3).
For squarefree d composed of primes >Y, each specified forbidden
residue count on the M consecutive lift indices has error <=1.
The one- or two-offset exclusions therefore have remainder
<=2^omega(d). The dimension-two product condition is uniform:
g(p)<=2/p and p>Y>=3, so comparison with (1-1/p)^2 has bounded
convergent product error by sum 1/p^2 and Mertens.
Take sieve level floor(sqrt M). Since z<=B^2,
    s = log(level)/log z >= c X^(beta-gamma).
The fundamental lemma gives relative error
    rho=O(exp(-c' X^(beta-gamma)))
and bounded sieve weights. The absolute normalized error from
remainders is
    eps=O(M^(-1/2) log M),
using 2^omega(d)<=tau(d) and sum_{d<=D}tau(d)=O(D log D).
All constants uniform in r, H, Y. Hence
    E I_a = v_a(1+O(rho))+O(eps)
for I_a the actual indicator; when e_a=0 both are exactly zero.

## 2. Conditional pair geometry — where the variance improves

For distinct a<b in [A,B] with e_a=e_b=1, the complete-period
joint mass equals v_a v_b times
    C(a,b)=product_{Y<p<=a^2}
      [1-1/(p-1)^2 + p/(p-1)^2 * 1_{p|(b-a)}].
Primes between a^2 and b^2 contribute only the one-point factor,
which cancels in the ratio. If either mask bit vanishes, joint
and product both vanish exactly. The formula is valid with
repeated exclusions, not just independent residues.

Every unmatched prime contributes <=1. A matched prime
contributes p/(p-1)<=1+1/Y. If k such distinct primes divide the
positive gap h=b-a, their product divides h, so
    (Y+1)^k <= h < B,
    k <= log B/log(Y+1).
Consequently
    C(a,b) <= (1+1/Y)^k
             <= exp(log B/(Y log(Y+1))) = 1+O(delta),
    delta = X^(gamma-1)/log X.
This bound is UNIFORM IN THE PAIR, unlike the signed covariance
row on unconditioned offsets. It is the reason a large fixed
wheel is helpful after removing its deterministic eligibility.
The diagonal is excluded: h=0 has no positive-gap height bound.

The same finite-interval sieve as above now gives
    E(I_a I_b) <= (1+O(rho+delta)) v_a v_b+O(eps).
Set mu=sum v_a/a and J=sum_{a=A}^B 1/a=O(log B).
Then the diagonal sum is <=sum_{a>=A}1/a^2=O(1/A).
The off-diagonal sum is <=(1+O(rho+delta))mu^2+O(eps J^2).
Using |E T-mu|<=O(rho mu+eps J), it follows that
    Var(T) <= O(1/A+(rho+delta)mu^2+eps J^2+eps J mu).
All quantities are actual finite-interval moments; a complete
period is only the sieve main term. No assumption of pairwise
independence across offsets.

## 3. Uniform mean for an arbitrary moving mask

It remains to control the deterministic eligible offset weight.
For every t>=A-1, t<=B, the interval 1<=a<=t avoids one residue
per prime <=Y. With level floor(sqrt t) the dimension-one
fundamental lemma has parameter >=c log A/log Y -> infinity;
the normalized absolute error is O(t^-1/2 log t). Since
V(Y)~e^(-EulerGamma)/log Y, this yields
    #{1<=a<=t : e_a=1}=t V(Y)(1+o(1))
uniformly in t,r,Y. No use of equidistribution modulo the
entire Q (which can be much larger than A or B).

By summation by parts against f(t)=1/(t log t), a decreasing
positive weight, the uniform relative count error contributes
o(V(Y))(A f(A)+B f(B)+integral_A^B t |f'(t)|dt).
The latter bracket is O(1+log(log B/log A)); the main term is
    sum_{A<=a<=B} e_a/(a log a)
     = V(Y)[log log B-log log A+o(log X)].
Mertens at a^2, uniformly since a>=A->infinity, now gives
    mu = (e^(-EulerGamma)/2)(gamma-alpha)log X+o(log X).
All integer roundings affect this by o(1). In particular
mu=O(log X), so the pair error term is
delta mu^2=O(X^(gamma-1)log X)=o(1).
All other terms above tend to zero faster than any inverse
power of X. E T=mu+o(1) and Var(T)=o(1).
For fixed C, Chebyshev with E T-C comparable to log X gives
the claimed quantitative exception bound.

## 4. Exact relationship to the residual in PR95/114

For the upper-band application take alpha>2/3. For every endpoint
in this interval, log n=X+O(1).
The PR95 cutoff log L=O(X^(2/3)(log X)^(2/3)) is <log A,
and D=floor(sqrt(n-1))>B. Also floor(log n)*a<a^2.
Thus T(n) is a lower bound on the actual forced upper term
of PR95. The stronger PR114 adaptive cutoff also satisfies
log L0=o(log A), and at a in [A,B], every active W_j obeys
2W_j<=log a. Consequently
    log Phi_n(a) <= c' (log a)^3/(8 (log n)^2 H0)
                 = o(log a)
uniformly, where H0>=1 is the adaptive parameter, not the
interval length H. For large N Phi_n(a)<a. Therefore T(n)
is a lower bound on that stronger upper residual as well.
This comparison uses no unproved upper-fringe estimate.
Since every counted mark is forced, it also lower bounds
the strict actual greedy weight in both conventions.

### Same-endpoint two-band corollary

Take beta>7/8. Apply the same theorem twice to the SAME cohort
of lift indices: (alpha,gamma)=(1/4,1/2) and (3/4,7/8).
For large N the first interval is strictly above Y and below
both PR95's and PR114's lower cutoffs, since those have
log L comparable to X^(2/3) times a polylogarithmic factor
(or larger than a constant times X^(2/3)(log X)^(1/3)).
Its squared-cutoff offsets are forced in both scans. The second
interval lies in the arithmetic upper term by the preceding
comparison. Thus for almost every lift in EVERY such cohort,
simultaneously on that lift,

    lower selected weight >= (e^(-EulerGamma)/8-o(1)) log X,
    upper deep weight >= (e^(-EulerGamma)/16-o(1)) log X,

in the sense that every fixed smaller positive coefficient holds
with probability tending to one. Indeed each T has variance o(1)
and the displayed leading mean coefficient; the probability of
either failing is at most the sum of the two individual failure
probabilities. No independence of the two bands is needed.
For example, demanding half of each displayed coefficient fails
on at most O(X^(-1/8)/log X)+o(1/log^2 X) of lifts, uniformly.
This is not a uniform lower bound at every lift.

**Negative-lane constraint:** prescribing a growing arbitrary
CRT mask and taking typical lifts in the allowed window
cannot construct bounded joint residuals. Every bounded
candidate sequence in these cohorts must use exceptional
lifts of vanishing relative density, or operate outside
the lift-slack condition. Exact primorials themselves, with
only one lift at their own scale, are not covered. No inference
from density to pointwise divergence is allowed.

## 5. Finite Lean and replay

GrowingMask.lean imports the merged core-only Delay and RootFibre
modules for exact primality and distinct-prime product divisibility.
It certifies the fixed mask, residue equality iff gap divisibility,
actual number of allowed local residues, the matched/unmatched
cross-multiplied ratios, full product inequality, positive-gap
height and rank cap. It does not certify the analytic sieve,
Mertens, asymptotics, or variance over growing lift windows.

The Python replay enumerates complete periods of lift indices
for varying masks, verifies one- and two-point CRT masses with
exact Fractions, checks the gap product and bound, finite moment
inequality, strict greedy forcing of squared-cutoff offsets,
and positive, diagonal, omitted-mask and nonindependence controls.
Small numerical cases are not evidence of asymptotic uniformity.

Replay: bash research/growing-mask/check.sh

Residual: exclude the exceptional lifts (including exact primorials
with no lift slack), or construct one unbounded sequence on which
the lower and deep terms are both bounded.
