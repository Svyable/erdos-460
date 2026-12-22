# The exact cost of blocked offsets

[GapMass.lean](GapMass.lean) uses the rough set and both conventions in
[ProblemSpec.lean](../ProblemSpec.lean). It gives a reduction, leaving a
uniform estimate open.

Fix an endpoint n. For each translate m between 1 and n−1 write t = n−m.
A nonrough translate has a least prime factor p ≤ t. Send it to the gap
g = t−p. Then p divides n−g and the original translate is n−g−p.
So the reciprocal charge is exactly 1/(g+p). This also includes gap zero.

## How to avoid repeated charges

In a row g, try each prime divisor p of n−g with p < n−g. Put m = n−g−p.

1. Keep only m = p or p² ≤ m.
2. Reject p if a smaller prime q divides m and q²p ≤ m.

These tests select exactly the least prime factor. Indeed if p is too large
in the second case, write m = pk with k ≥ p. A smaller prime divisor of m
divides k, so k is composite. Its least prime divisor q is smaller than p and
has q² ≤ k. Thus the second test catches p, and q³ < m. The boundary
q²p = m matters at m = 45, p = 5. The square test matters at m = 15, p = 5.

The cube-root cutoff concerns only the extra tests once p is given.
The argument still requires enumerating prime divisors of n−g.

## The remaining estimate

Let L(n) be the sum of all charges and S(n) the same sum keeping only
p² ≤ m. The proved identity is

    forcedWeight(n) + L(n) = H(n−1),     S(n) ≤ L(n) ≤ S(n) + 2.

In a row the omitted case forces n−g = 2p. There is at most one such p
and its charge is at most 2/n. In S(n) one only needs p(p+1) ≤ n−g.
For either initial-zero convention the exact remaining problem is to prove
that H(n−1) − S(n) eventually exceeds every fixed real constant.
No independence assumption or average over n is used.

Run `python3 research/check_gap_mass.py` to compare with a direct sieve,
including the equality boundary and empty endpoints. The test uses common
integer denominators for all reciprocals.

## Forced floor (Dec 22)

The top translate `n-1` is always rough (offset 1), so forced weight
is at least 1 for `n ≥ 2`, sharp at `n = 2`. For odd `n ≥ 3` the next
translate `n-2` is odd, hence rough at offset 2, raising the floor to
`3/2`, sharp at `n = 3`. Even endpoints get no offset-2 term (parity),
but for even `n ≥ 4` with `3 ∤ n`, `n-3` is odd, not divisible by 3, and
rough at offset 3, giving `4/3`, sharp at `n = 4`. Roughness is strict
(`minFac > offset`): at `n = 6` the forced weight is `6/5 < 4/3`, so no
unified `4/3` floor. Equivalently `loss n + 1 ≤ H(n-1)`.
Floor only; part (iii)
(divergence) remains open.
