# Preliminary sieving kills bounded-root LocalLink mass

The theorem preliminary_vanishing quantifies over every fixed root
budget B and exponent denominator D. For every positive ε, uniformly
for all sufficiently large n, the following holds for all positive
binary heights H with n ≤ 2^H.

Take a set U of distinct marks in [1,n) and any root set R of size at
most B. Every nonroot must have a LocalLink to an earlier mark in U or
to the endpoint. Require, for nonroots admitting a direct LocalLink
to R or the endpoint, that every prime q dividing m satisfies
n−m < 2 q^D. Then the total weight of U outside R is less than ε.

For X ≤ n−m < 2X, avoiding all q with q^D ≤ X implies the stated
condition. This includes any fixed positive power sieve by taking D
sufficiently large. No sieve is required on the roots or on later
generations without a direct link. The result applies to the previous
single-root construction and every possible replacement with a bounded
number of roots.

## Two estimates on one parent

Fix t. Assign one prime p to each linked m<t. The labels divide t and
the sum of their binary logarithms rounded down is at most H. Each label
satisfies H ≤ p floor(log₂ p). The translated sieve gives arbitrarily
small density δ in sufficiently long intervals after one fixed cutoff.

* Let a be the smallest label. For fixed large R, labels up to Ra cost
  at most δR in reciprocal mass by applying that sieve to primes in
  [1,Ra]. Larger labels cost at most 1/R in total by the logarithm
  budget and a floor(log₂ a) ≥ H. Thus the prime reciprocal sum is
  uniformly small once the minimum label is sufficiently large.
* At fixed p the quotients m/p are distinct. A doubling block of
  t/p−m/p maps into an ordinary translated interval of the same length.
  Since m passes the sieve, so does m/p. At most a δ fraction survive
  in each sufficiently long block. For quotient range through 2^J the
  charge is at most (Cδ + δ(J+1))/p, where Cδ is fixed before enlarging
  the minimum label. The first estimate handles Cδ. For the other term
  choose the largest actual quotient and apply its LocalLink inequality.

This proves sifted_row. The endpoint and at most B roots each pay an
arbitrarily small amount. All other parents together pay at most half
the nonroot mass by local_row. Absorbing that half proves sifted_forest.
Finally every edge forces H ≤ p floor(log₂ p) ≤ (n−m)², so the moving
preliminary sieve eventually dominates the fixed cutoff.

## Boundary

This rules out persistence from boundedly many roots. It does not give
a uniform estimate with an unbounded number of roots, or force a
divergent supply of surviving marks at every endpoint. RoughDiverges
and FullDiverges remain open.
