# All-factor wheel defect: exact bridge from divisor mixtures to sieve pair factors

Extends merged PR #252, whose exact-head proof CI passed at 07a7156f16954d7ac1e5b5f0822225b1d184717f. This branch initially contains proof candidates, with certification contingent on its own exact-head replay.

For any finite family of nonnegative positive-modulus divisor mixtures, flatten by multiplying coefficients and taking lcms. Write K(d) for the product, M for its exact mean, and D(H)=sum c*(H mod m)/m over flattened terms. For any rational weights, the exact identity is

    sum_{i=0}^{H-1} w_i K(i+1)
    = M sum_{i=0}^{H-1} w_i - w_H D(H)
      - sum_{i=0}^{H-1} (w_i-w_{i+1}) D(i+1).

For finite nonnegative decreasing weights the two defect terms are nonnegative.
The new theorem needs neither coprimality nor probability normalization.

Arithmetic bridge: for q>=2, the one-forbidden-class local joint count is q-1 if q divides d, and q-2 otherwise. Its denominator-cleared pair factor is q times that count. It has divisor terms (1,q(q-2)) and (q,q), with exact mean (q-1)^2. For a list of pairwise coprime periods q, all products of the local factors therefore satisfy the exact weighted identity with mean product (q-1)^2. This is the arithmetic row kernel needed for nested one-forbidden-residue sieves. The actual finite probability/CRT count transport for unequal cutoffs and the greedy same-endpoint argument are still separate.

Repeated 2 falsifier: product diagonal scale 1, two-gap product sum 4. The correction cannot be dropped for overlapping periods. Empty factor list, modulus two, and arbitrary repeated moduli are included where applicable.

Independent exact Fraction checks in this turn: 3500 randomized list/weight-prefix instances including 1785 noncoprime instances, no failures; tests are not a substitute for proof CI. Classical divisibility and Abel identities; no priority claim. MIT license. No claim of the parent #460 conjecture being solved.
