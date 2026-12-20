# Relative saturation is unavoidable in Erdős 460(iii)

In the ordered quotient partition let j = floor(n/d) − u. For each
d from 2 through n, allocate 1/d to j = 1. Subtract the actual
first-slot weight, zero when absent. Call the total remaining budget G.
Let L be the actual paid weight at j ≥ 2 over the same d. Both
quantities use exactly one endpoint n.

The partition gives R(n) = 1 − 1/n + G − L. If n/d rounds down to
2t+1 and 3 divides d, the first cofactor 2t is even. Ordering fails
because 3 > 2. Sum these simultaneous exclusions over d = 3i with
n/(6t+6) < i ≤ n/(6t+3). They cost at least 1/(12(t+1)) whenever
6(2t+1)(2t+2) ≤ n. Different quotient intervals are disjoint.

Consequently 24G ≥ log(n/24) − 2 for n ≥ 24. The repository's
RoughTail460 sieve bound on R above offset 1 gives G−L ≤
1/n + (70/log 2)(1 + log(log n/log 2)). In particular L/G tends
to 1 for every sequence of endpoints tending to infinity.

This rules out a uniform positive fractional separation in this
specific budget. It does not assert that every individual quotient
is saturated. The exact target remains G−L tending to infinity, as
proved in roughDiverges_iff_additive. No result on the sign of the
original conjecture is claimed.
