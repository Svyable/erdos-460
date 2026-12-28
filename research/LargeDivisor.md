# Pointwise elimination of large shared divisors

Fix D and a positive error. There is a positive integer L such that
for every k, at all sufficiently large n, the following marks of
sufficiently large age d=n−m have total reciprocal weight below the error.

* The mark m is positive and d < 2q^D for every prime q dividing m.
* Some divisor p of m satisfies p ≤ d, floor(d/p)=k and p^(2L+1) ≥ n^L.

There is no assumption on the roots. The divisor may be composite.
At k=2 this removes the entire range from n^(L/(2L+1)) upwards.
The exponent L is chosen before k and before the endpoint.

## On and above the square root

Write m=rp and u=r+k=floor(n/p). Put H=floor(log₂ n),
x=floor(log₂ u) and y=H−2x. Since u ≤ p, y is nonnegative.
Also 2^(x+y) < 2p. At a fixed x there are two short intervals.

1. The cofactor r lies in an interval of length 2^(x+1).
2. For fixed r the divisors p lie in an interval of length 2^(y+1).
   Indeed if w is the least divisor in this group then
   up ≤ n < (u+1)w, so u²(p−w) < uw ≤ n.

Both r and p divide m. Because 2^(x+y) < 2p ≤ 2d, the original
power sieve supplies the needed cutoff on each interval. The
translated interval estimate gives at most C·2^x/(x+1) cofactors
and C·2^y/(y+1) divisors per cofactor. A pair determines m uniquely.

Multiplying by 1/d gives a band cost at most 2C²/((x+1)(y+1)).
The identity

    (H+3)/((x+1)(y+1)) = 1/(x+1) + 2/(y+1)

and injectivity of x ↦ H−2x on these bands finish the sum.
This part is uniform even if k varies with n.

## Below the square root

For p² < n ≤ p^(2+1/L), sort instead by z=floor(log₂ d).
The inequalities give 2z ≤ H+2k and HL ≤ (z+1)(2L+1).
For sufficiently large ages the number of occupied bands times L
is at most one plus the smallest z. Sieving m in each band then costs
at most C/L in total. The lower cutoff on age depends on k.

## Return to the original packets

The LocalLink bit bound implies 2(n−t) ≤ p, so t=m+kp really gives
floor(d/p)=k. Discarding the large-divisor range with error η/2
therefore preserves at least η/2 of the mass. The prefix can be
increased first, since a persistent family exists beyond every prefix.
The converse forgets the new restriction.

The equivalence persists_iff_below still allows arbitrarily sparse
endpoints. For k=2 the case D=1 is impossible since 2p ≤ d < 2p.
For D ≥ 2 the sub-square-root range remains open. Neither this result
nor the endpoint density theorem settles pointwise divergence.
