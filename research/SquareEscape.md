# Different third offsets in the anchored and forced sums

For primes 3 ≤ p < q < p² and every K, there is an n > max(K,pq)
whose rough offsets through pq are exactly 1, p, pq. At that same n
the greedy scan selects an offset in (p,p²]. In fact the greedy bound
holds whenever p is the least prime missing from the anchor and p² < n.

## Why the square works

If there is no intervening selection, try p². It clears the anchor.
Previous positive selections can only be 1 and p since all smaller
primes divide the anchor. The gaps are (p−1)(p+1) and p(p−1).
All prime factors of p−1 and p+1 are below p since p is odd.
They cannot divide a previously selected mark. The extra p cannot
divide n−p either. Thus p² is selected. At n=100 the bound is attained.

## Why roughness behaves differently

Reserve every prime through pq except p and q at the anchor. Prescribe
n ≡ q mod p and n ≡ p² mod q. The core proof constructs the endpoint
using a positive Bézout identity. Any rough offset in (p,pq) can only
factor over p and q, leaving q and p². Each is killed by the other
prime. At pq neither prime can hit and every other prime is reserved.
The cutoff matters. With p=3, q=11 the analogous construction leaves 9 rough.

Choosing q between p²/2 and p² by Bertrand gives a ratio of third
offsets greater than p/2. This last asymptotic observation is written.
The Lean theorem takes the prime pair as input.

## Scope and replay

Run bash research/check_square.sh with the pinned Lean on PATH.
SquareEscape.separation uses the repository's core Acquisition.Greedy
with zero included. CompatibleTriples.same_endpoint is the separate
Mathlib adapter. Neither theorem controls the reciprocal mass after pq.
Both pointwise divergence questions remain open here.
