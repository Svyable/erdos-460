# Uniform rough factor-rank budget

Status: written analytic bound, kernel-certified finite transfer; not a
solution of #460. Stacked on #118, parent 4357a250a44cc62783f996d91fd004e3f6909241.
Lean 4.36.0. Read #119, #120, #108, #114, #115, #96, #105. Their
pointwise gates remain open. No joint owner-capacity estimate proved.

Let Omega count factors with multiplicity, Pminus(1)=infinity, and let
R_<=K(n) be the harmonic weight of rough marks with Omega<=K.

**Written theorem:** for ALL X>=3 and K>=0,
    sum_{2<=n<=X} R_<=K(n) <= C (K+1) X
with an absolute C. Unlike the fixed-K estimate in #118, K may grow.

Proof. For 1/2<=t<1 and 2<=y<=X let g be completely multiplicative,
g(p)=t for primes p>y and zero otherwise. Thus g(1)=1. Unique
factorization gives
    sum_{m<=X} g(m) log m
      = sum_{p^j k<=X, j>=1} g(p)^j g(k) log p.
Each prime of exponent e is counted once for each j<=e. Chebyshev's
prime-power bound psi(U)<<U and g(p)^j<=1 give an upper bound
C0 X sum_{k<=X} g(k)/k. Split m<=sqrt(X) from m>sqrt(X) and use
log m>=log X/2 on the latter. The finite reciprocal sum is at most
the positive Euler product over y<p<=X. Since
log(1-t/p)^(-1)<=t/p+O(1/p^2), Mertens' reciprocal-prime estimate
gives that product <= C1 (log X/log y)^t uniformly. Hence
    sum_{m<=X} g(m)
       <= sqrt(X)+C2 X (log X)^(t-1)/(log y)^t.
Integrate in dy/y from 2 to X, counting only m>1 on the left.
A mark contributes t^Omega(m) log(Pminus(m)/2). Add back log 2 per
mark, and bound the integral using v=log y:
    sum_{2<=m<=X} t^Omega(m) log Pminus(m)
      <= O(X+sqrt(X)log X)
         + C2 X (log X)^(t-1) integral_{log 2}^{log X} v^(-t) dv
      << X/(1-t).
All constants absolute. Take t=1-1/[2(K+1)]. Bernoulli gives
t^r>=1/2 for r<=K. The exact endpoint-to-mark transpose of #118 gives
    sum_{2<=n<=X} R_<=K(n)
      <= H_{X-1}+2 sum_{2<=m<X} t^Omega(m) H_{Pminus(m)-1}.
Since H_{p-1}<=1+log p, the asserted uniform bound follows.
The unit is counted separately; K=0 is allowed. The analytic inputs
and integration are written only. No lower sieve has been proved.

Consequence: combining the bound with the existing proper mean and
rough mean asymptotic in the Li framework, for K(X)=o(log log X),
the mean of proper plus low-rank rough is o(log log X), and
    (1/X) sum_{2<=n<=X} R_>K(X)(n)
       = (exp(-gamma)+o(1)) log log X.
Each such high-rank rough offset satisfies (d+1)^(K+1)<=n-d, by #118.
This localizes the dominant MEAN below X^(1/(K+1)), not the weight
at every endpoint. For fixed K the bounded partial-cost endpoints
have positive lower density by Markov. For growing K the bound on
partial cost grows, and says nothing about an exceptional primorial
sequence. Do not promote a density result to a pointwise result.

## Finite certificate

UniformFactorRank.lean constructs a least-length factorization rank,
proves rank<=m and equivalence with LowRank, and proves the exact
scaled Bernoulli transfer. For a=2K+1, horizon R>=max(K,X), the
discount a^r (a+1)^(R-r) is precisely (a+1)^R t^r after rational
scaling. For r<=K it retains at least half the undiscounted scale.
The exact transpose, least-prime cutoff and unit correction yield
uniform_rank_transfer. A common denominator for reciprocals yields
the written rational application. No analytic input is asserted
as a Lean axiom.

Remaining obligation: uniform divergent lower bound for the growing
rank rough weight or explicit first-hit minorant on ALL endpoints,
or actual bounded-W unbounded sequence. No claim of proximity to a
solution. The log convolution was checked with a finite additive
surrogate but not formalized in Lean. Full Lake build, independent
review and real-limit adapter outstanding. No merge or submission.

Replay: bash research/check-uniform-factor-rank.sh
