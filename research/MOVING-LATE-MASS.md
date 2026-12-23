# A moving-tail obstruction to raw late-rail charging (Erdős #460)

Let S(n) be the positive selected offsets in the anchored greedy construction.
Write F(n) = sum_{a in S(n)} 1/a. A late label at offset a is a prime p>a
dividing n-a. The proposed uniform comparison between the mass of all late
blocked offsets and the mass of selected offsets is false. The obstruction
persists beyond a growing lower cutoff, not merely at a fixed initial prefix.

## Upper invoice: selected mass is uniformly o(log n)

Fix a finite set P of primes and D=product P. At most one selected offset
uses each of these primes. Those offsets cost at most |P|. Charge the first
D offsets to the bounded head. All remaining selected offsets obey the
translated reduced-residue wheel modulo D. In each block [jD,(j+1)D)
there are at most phi(D) possible offsets, each with weight <=1/(jD).
Consequently

    F(n) <= |P| + D + (phi(D)/D) H_n.

By divergence of the prime reciprocal series the product
prod_{p in P}(1-1/p) can be arbitrarily small. This yields, uniformly,
F(n) <= K(epsilon) + epsilon (1+log n).

## Lower invoice: actual rejected odd marks

Set N=16^(2k+3) and n=2m+1 for N<m<=2N. Offset 1 is selected. Thus
every odd offset a=2b+1>1 with a<n is rejected by its shared factor 2
with offset 1. Select b in [2^k,16^k) and primes p in the bands
(16^j,16^(j+1)] for j=k+2,...,2k+1. Then a^2<=N and p^2>2N,
so if p divides m-b it is a late label of the actual rejected offset a.

For fixed b each such p gives at least floor(N/p) integers m in (N,2N]
with p dividing m-b. Distinct primes in the band give disjoint endpoint
sets, since their product exceeds 2N. No distribution theorem in
arithmetic progressions is required. Sum over m first, then b.

The elementary Chebyshev theta bounds imply that for sufficiently large j,
the prime reciprocal mass of (16^j,16^(j+1)] is at least 1/(16(j+1)).
Indeed theta(16x)-theta(x)>=6 log(2) x for large x, and each log(p) is
at most 16x log(16x)/p there. Summing the k bands gives mass >=1/64
for k sufficiently large, whence sum floor(N/p)>=N/128.

The dyadic b-shell [2^j,2^(j+1)) contributes at least 1/4 in weights
1/(2b+1); summing j=k,...,4k-1 contributes at least 3k/4. Averaging,
some actual n has rejected late-label mass at least k/512.

Since n<=4N+1<=2^(8k+15), its total selected mass is at most
K(epsilon)+epsilon(8k+16). Choosing epsilon sufficiently small and k
sufficiently large proves that the ratio of these rejected late marks
to full selected mass is unbounded. The minimum offset exceeds 2^k.

## Exact scope

This rules out a universal comparison of the raw late-labelled rejected
mass by any constant multiple of full (and therefore rough) selected
mass. It does not refute #460(i) or #460(iii), and does not rule out
a selective, ownership-sensitive charge. The obstruction is that a rejected
mark can have a large prime label irrelevant to its actual first blocker.
Any successful charging argument must pay attention to the actual blocking
edge rather than counting every large label attached to that mark.

The theta and harmonic estimates used above are standard results imported
from Mathlib. The application to the actual greedy rail is the proof's
mechanism. No prime-distribution conjecture or density hypothesis is used.
