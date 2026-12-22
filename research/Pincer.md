# Fix the middle first

For every real C and every sufficiently large **prescribed** n, there is a
distance h such that all endpoints

    n − (h+j),  n + (h+j)       for |j| ≤ floor(log₂ n)

have rough weight greater than C from offsets strictly beyond their own
floor(log₈ endpoint). One fixed set of translated marks works throughout
each window. The two sets can differ. The displacement h is at most
3 exp(O_C((log log n)⁴)). See [symmetric_pincer](HeightEndpoint.lean).

## The short proof

Write L = floor(log₂ n). Use two search lengths A,B with L ≤ A,
4A ≤ B and 4B ≤ n.

1. Find t in [n−2B,n−B) with weight > C from offsets > 8A.
2. Reflect t across n, add **2L**, and search from there. Find
   u = 2n−t+2L+j with 0 ≤ j < A and weight > C from offsets > 4L.
3. Set h = u−L−n. The right window is [u−2L,u]. Its exact reflection
   is [t−j−2L,t−j], which fits inside [t−4A,t].

Moving backwards by at most half the reserved cutoff preserves roughness,
increases each reciprocal and leaves the offsets above the logarithmic
cutoff. This proves both windows, including both ends. Dropping the 2L
shift can push the reflected window past t.

## Why these searches fit

The finite sieve in [HeightNearby](HeightNearby.lean) finds a tail above C
after any cutoff D < 2^(k−1) in any interval of length H starting at X ≥ H,
provided H ≥ 2^(6(2^M k)²), k ≥ 2 and M is large enough in terms of C.
This follows by summing the band means before choosing a single endpoint.

Set v = floor(log₂ L), E(x) = 6(2^M(x+6))². Use A = 2^E(v) and
B = 2^E(E(v)). The second search needs k = v+6. The first needs
k = E(v)+6. The estimate E(E(v))+2 ≤ 2^v eventually ensures 4B ≤ n.
The elementary growth check and both placements are in [Pincer](Pincer.lean).

## Remaining pointwise issue

The windows are centered at equal distances from n. Neither reaches n.
A left mark can expire before n, and a right mark can be born after n.
The theorem constrains both sides of every possible low endpoint, including
an exceptional one. It leaves divergence at the midpoint open.
