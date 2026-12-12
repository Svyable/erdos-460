# FALSIFIER: the near-owner wall survives every complete smooth wheel

No solution of Erdős #460. Anchored convention, strict 0<a<n. Parent actual greedy core research/AcquisitionFixedPoint.lean at f1f50e81bb4cd59aa74103974ea60395b4770859, blob 8f72fe48981c6466fd41659726ad9fea33f56ea1. Builds on the plan of #137 (fixed powers of 6), #129 (shifted wheel) and #135 (far tariff); no proof status transferred.

## Exact claim (written)

For every fixed integer Y>=3, every finite C>=0 and H0, there are a positive cutoff D and an endpoint n=P(Y)^e>H0 with D^3<n, whose prime divisors are exactly the primes <=Y, for which the actual anchored selected prefix weight is <=B(Y)=1+prod_{q<=Y, q prime}(1-1/q)^(-1), but the sum of reciprocal quarter-rough rejected offsets through D having only a near witness at owner 1 exceeds C*B(Y). The targets can be restricted to a>3Y and a>=8. In particular no bound with any finite multiplier depending only on the wheel level can control near-only rejected prefix mass by selected prefix mass, even with Y growing arbitrarily slowly or fast along a constructed sequence of endpoints. This does not bound the full selected sum or refute a height-sensitive estimate.

## Proof

Write W=P(Y), choose D>Y, and e=D!*(D^2+D^3+H0+1), n=W^e. For every prime q<=D: q<=Y implies q|n; q>Y implies q|n-1 by Fermat since q-1 divides D!. Thus all q>Y through D are locked at the actual first positive selected offset 1. For each 1<a<=D the following equivalence holds:
    a selected iff gcd(a,W)=1 and every prime factor of a-1 is <=Y.
Necessity: anchor exclusion, and collision with 1 for any prime q>Y dividing a-1. Sufficiency: a common prime with ANY earlier offset b would divide a-b<=D. If q<=Y it divides a, contradiction; if q>Y it divides a-1, contradiction. This is stronger than the one-way smoothness bound in #137. The Lean core imports the canonical selected predicate and proves the equivalence, using the finite lock assumptions exactly.

For a>1 use 1/a<1/(a-1). The smooth integer reciprocal series equals the finite Euler product, hence the prefix bound B(Y), independent of D and e. In the special Y=3 case the exact selected set after 1 is 1+2^i3^j (i,j>=1), and 1+4^k (k>=1); the sum is <1+1/2+1/3=11/6, improving #137's bound 4. This sharper value uses geometric series on paper.

Choose primes p>2Y in the class -1 mod W and offsets a=1+2p<=D. Then gcd(a,W)=1. For q<=D prime dividing n-a, q<=Y contradicts coprimality; otherwise q|n-1 and thus q|2p, so q=p. Consequently all prime divisors of n-a exceed a/4, and the target is genuinely rejected by selected owner 1. Every earlier common prime must divide a-b<=D, so is p; uniqueness of selected owners gives b=1. Thus every possible witness is the same p at 1. The height H=floor(log2 n)>=e>D² while k=floor(log2 p)<=D; k*a<=D²<H*1. These are **near-only** in the exact tariff of #135. The Lean core certifies unique actual owner/label, quarter roughness and the integer near comparison; the Fermat/exponent and log transport here is written.

Classical divergence of prime reciprocals in any reduced residue class (Dirichlet L-series at s=1, see MIT 18.785 Lecture 18 https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf) gives sum over p=-1 mod W of 1/p infinite. As 1/(1+2p)>=1/(3p), choosing finite D makes the bill exceed C B(Y). All weights are at the same endpoint; no independence or endpoint average is used.

## Exact wall retained

The construction necessarily pays height. Even without the huge factorial exponent, the product of all distinct locked primes Y<q<=D divides n-1. Taking logs gives log(n-1)>=theta(D)-theta(Y). Also theta(Y)<=log n because P(Y)|n. Thus theta(D)<=2 log n. Classical Chebyshev lower bound theta(D)>>D gives D=O(log n) for any complete wheel lock, whereas the reduction #95 has L(n) of stretched-exponential size. The construction can never lock that full lower band. This is a written analytic argument, not kernel-certified. It does not exclude different bounded-subsequence mechanisms. The exact full question remains whether lowerWeight+deepWeight diverges at every same n (conditional on #95 upper error), or an explicit n_j bounds both.

## Verification
Core Lean 4.36.0 from repository toolchain. Exact-head CI compiles the unmodified parent and new module with warnings fatal, audits four declarations, and runs independent gcd vs smooth-model replay in normal and optimized Python. Exponent represented exactly; gcd of translates equals gcd(n-a,a-b) so reducing n modulo the gap is exact. No local Lean claim. No Palomar/upstream/merge.
