# A uniform mean ceiling for every prime-factor layer

**Written theorem, not yet formalized.** Write Ω(m) for the number of prime factors with multiplicity. For every N≥3 and every r≥1, in either convention, the total full greedy reciprocal mass from Ω(n−a)=r, summed over endpoints n≤N, is at most C N with one absolute C, independent of r and N. In fact the proof only uses that the selected translates are pairwise coprime at each endpoint.

Consequently, any collection of K layers, even varying with N, has average mass O(K). At the density-one growth scale log log N, o(log log N) layers account for o(log log N) mass in density. A proof that seeks that growth rate cannot concentrate it in a fixed or slowly growing number of multiplicity layers. This does not give a pointwise lower bound.

## 1. Drop the small owners once, not per layer

For a selected translate m=n−a>1 with least prime p and p²≤a, charge its term to p. The primes charged at one endpoint are distinct by pairwise coprimality. Their combined weight is at most ∑_{j≥2}1/j²≤∑_{j≥2}1/(j(j−1))=1. This bound holds across all layers together.

For remaining terms, reverse the sums over n and m. A fixed m with p²>a gets at most H_(p²−1)≤1+2 log p≪log p. It therefore suffices to bound ∑_{m≤N, Ω(m)=r} log pmin(m) by O(N) uniformly in r.

## 2. A uniform reciprocal estimate from Euler products

Let w(u)=log pmin(u) for u>1, and w(1)=log N. For each j≥0,

    ∑_{u≤N, Ω(u)=j} w(u)/u ≪ log N

with one absolute constant. For j=0 this is exact. For j≥1 integrate the reciprocal sum with pmin(u)≥exp(t) over 0<t≤log N. Drop the product cutoff but retain primes p≤N. For formal variable X, the resulting inner sum is the coefficient of X^j in

    ∏_{exp(t)≤p≤N} (1−X/p)^(-1)
    = exp(X S(t)) · exp(∑_{ℓ≥2} X^ℓ/ℓ · ∑_{exp(t)≤p≤N} p^(-ℓ)),

where S(t) is the sum of 1/p in that prime interval. By Mertens, S(t)≤B+log(log N/t) for an absolute B≥0, including t<log 2 after enlarging B. The second factor is bounded coefficientwise by extending to all primes; its nonnegative coefficients have bounded total sum, because ∑_p∑_{ℓ≥2} p^(-ℓ)/ℓ converges. Each coefficient of the first factor integrates to at most e^B log N: substitute t=(log N)e^(-s) and expand (B+s)^j/j!, then use ∫₀^∞s^i e^(-s) ds=i!. Convolution with the bounded coefficient sum proves the uniform estimate. Repeated primes are retained.

## 3. Peel prime powers, not one largest factor

The range m≤√N contributes at most √N log N ≪ N. Above √N, multiply and divide by log m≥(log N)/2 and expand log m=∑_{p^j | m} log p over j≥1. Write u=m/p^j. Here Ω(u)=r−j and log pmin(m)≤w(u), including u=1. Thus the remaining sum is at most

    (2/log N) ∑_{j=1}^r ∑_{u≤N, Ω(u)=r−j} w(u) · θ((N/u)^(1/j)).

By Chebyshev, θ(x)≪x. For any T≥1, θ(T^(1/j))=0 if T<2^j, and otherwise T^(1/j)≤T·2^(1−j). The reciprocal estimate in §2 bounds the inner sum by O(N log N · 2^(1−j)), even when j or r grows with N. The geometric sum gives O(N), as required.

The usual Mertens sum-of-prime-reciprocals estimate and elementary Chebyshev bound suffice; no short-interval prime theorem or distribution in progressions is used. References: [analytic estimates, Proposition C.3.1](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176), [Chojecki on the rough subseries](https://www.ulam.ai/research/erdos-460-v2.pdf). No priority claim.

## Cross-check

A sieve-based actual descending greedy scan at 2≤n≤3000, in both conventions, returned mean Ω=1,2 masses (1.079440, 0.725294) anchored and (1.079838, 0.791816) unanchored. The maximum observed combined small-owner mass was below 0.097. These checks are illustrative, not proofs of the uniform ceiling.
