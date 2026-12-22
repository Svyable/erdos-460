# Paying for every return of a prime at a single endpoint

The original targets are `ProblemSpec.FullDiverges true` and
`ProblemSpec.RoughDiverges true`. Both remain open. We use positive
offsets strictly below n. All comparisons use the same n and the same
original greedy scan. The anchor is included among blockers and has
zero selected weight.

## One charge across the entire scan

Write m = n−b for an earlier mark and k(m) for its number of distinct
prime factors. For a prime q dividing m, every later mark x divisible
by q has x = m−jq with j ≥ 1. Consequently

    sum 1/(n−x) ≤ sum 1/(jq) ≤ H_floor(m/q) / q.

Here the sum can include *all* such x. There is one bill even if the
prime is used in many different windows. For B > 0, call q cheap at m if

    B H_floor(m/q) k(m) (b+1) ≤ q.

Since 2^k(m) ≤ m and H_t ≤ 1+log t for t ≥ 1, this applies, for example,
to every q above B (1+log n) floor(log₂ n) (b+1). The actual test uses
m and q and can be stronger.

[HeightCharge.lean](HeightCharge.lean) proves that for any set M of
earlier marks the total weight of rows having even one cheap collision,
multiplied by B, is at most the sum of 1/(b+1) over M. This works with
overlaps, no coprimality assumption and no averaging over n.

Keep every row whose collisions with earlier members of M are all cheap.

* For M the anchor and selected marks and B=1, the resulting weight F
  satisfies W ≤ F ≤ 1+2W. M stays fixed throughout the test. Recomputing
  greedy after deleting labels could change subsequent owners.
* For M all marks from 1 through n and B=1+H_n, the resulting weight U
  satisfies R ≤ U ≤ R+1, for rough weight R. A failed rough test at x
  supplies the earlier mark x+q ≤ n, even if that mark was never selected.

Thus the two modified divergence questions are each equivalent to their
respective original question. The rough comparison works in both conventions.

## What is left after the six-return estimate

In [SixReturns](SixReturns.md), discard from the distant probes any row
with even one cheap blocker for B=1. Write T* for the remaining mass.
For every C there exist positive a and a threshold N such that for every
n ≥ N the anchored scan has

    W(n) + T*(n, floor(log₂ n)^a) > C.

Every actual blocking prime of a remaining row has both a gap of at
least 14q and q < H_floor(m/q) k(m) (b+1). The first surviving probe is
n=45, p=41. At n=119, p=97, the anchor's prime 7 pays for the row even
though a second blocker also occurs. The independent exact scan also
checks the missing harmonic factor at the single mark m=n=128.
There q=2 alone would overrun the unit budget without that factor.

## The remaining mass can be arbitrarily large in bounded prefixes

[LongReturnTrap](LongReturnTrap.lean) fixes the probes and the cutoff D
before placing the same CRT pattern in every interval (X, X+2·4^D) for
X ≥ D. Reduce the CRT solution modulo the primorial M through D and add
M(floor(X/M)+1). The bound follows from M ≤ 4^D.

[IntervalTrap](IntervalTrap.lean) specializes to 12 prime steps. For
any C and minimum cutoff K there exists D ≥ K such that every such
interval with X ≥ D+D·4^D contains an even endpoint where

* the selected weight on (26,D] is at most 2^26,
* T* exceeds C through D and every larger legal probe cutoff.

Indeed each prime blocker q ≤ D has m/q ≥ 4^D, so even H_floor(m/q)
alone exceeds D. None is cheap. The CRT probes have weight above C+2^26.
Selected probes cost at most 2^26 and the others have no early return.
Taking X=D+D·4^D gives a logarithmic prefix in the actual integer height.
The contribution through 26 is at most H_26.

This rules out a uniform bound on T* or a uniform charge to selected
mass through the trap cutoff. It leaves open the weight **after D**.
An affirmative solution along this route must show how the remaining
rejections force selected mass elsewhere at that same n. A negative
solution still needs simultaneous control through n−1.

## Going past the whole trapped prefix

[HeightTail.lean](HeightTail.lean) discards all probe primes through
floor(log₂ n)^a for **any** fixed positive integer a. Even then, for
every C and all sufficiently large n,

    W(n) + T* restricted to floor(log₂ n)^a < p ≤ n−2 > C.

The proof uses Mertens through n−2. The excluded prefix costs at most
log log(floor(log₂ n)^a) plus a constant. This remains negligible even
after the factor 100 in the six-return inequality. Thus on a bounded
full subsequence, surviving rejections must also build up beyond
every fixed power of the logarithm, at the same endpoints.
