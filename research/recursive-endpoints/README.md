# Recursive coverage and uncovered endpoints for Erdős #460(iii)

Target: `Erdos460.ProblemSpec.RoughDiverges true`. For every real threshold,
every sufficiently large endpoint must have rough reciprocal mass above it.

The checker interface is purely logical. `Certificate.sound` lifts a
tree whose leaves have **proved** local coverage, and `four_slices` bisects
both halves. Every interval is half-open and the seam belongs to the right
child. `gap_split` transports a concrete uncovered endpoint in the other
direction. These declarations do not prove that any arithmetic leaf exists.

## Exact obstruction to the short-shift leaf rule

Suppose each allowed centre is a multiple of one of the retained moduli.
Every retained modulus divides a common period B and is at least D. After
each multiple b of B, no allowed centre lies strictly between b and b + D.
With shift budget H on either side, the open gap becomes
`b + H < n < b + D - H`. If `D >= 2*H + 2`, there are arbitrarily late
endpoints missed by **both** directions (Lean: `arbitrarily_late_gap`).

For the near-primorial probe in #295, fix a set of s distinct primes at most y.
Take B to be their product. A centre missing at most k of those primes is
divisible by the product of the retained primes, by pairwise coprimality.
Each such product divides B and is at least B/y^k (when k <= s and y >= 2).
Thus a shift budget with B/y^k >= 2H+2 cannot cover all endpoints at that
fixed cutoff. This specialization is written mathematics; Lean checks the
general retained-moduli obstruction. It does not exclude changing scales
with n, a different class of centres, or large rough mass in these gaps.

Next mathematical gate: obtain an independent rough-mass leaf rule for
the endpoints missed by near-primorial transport, or exhibit genuinely
bounded rough mass along a subsequence. Another split cannot pay this debt.

## Replay

Use Lean 4.36.0. Run `bash check.sh` in this directory. It checks all nine
named declarations, replays the generated object, and requires the bad
seam mutation (dropping the seam from both children) to fail.
