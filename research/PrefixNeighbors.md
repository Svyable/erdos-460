# Removing selected marks with large earlier collision weight

For either convention let A be the selected translates at n. Write
H = sum_{1 ≤ r < n} 1/r. For a selected offset d, assign it the load

    L(d) = sum_{1 ≤ r < d, gcd(n-r,n-d)>1} 1/(r ω(n-r)),

where ω counts distinct prime factors. The sum includes rejected earlier
offsets. Zero is excluded. The denominator never vanishes on a collision.

**Capacity.** For fixed r, choose a shared prime for each incident
selected translate. No two choices coincide by pairwise coprimality.
Thus r contributes at most 1/r in total, and summing gives Σ L(d) ≤ H.
No greedy maximality or averaging over n is used.

**Discard rule.** Remove all d with d L(d) ≥ H. For n ≥ 2 their
reciprocal weight is at most Σ L(d)/H ≤ 1. Smaller endpoints have no
positive offsets. Every retained d is coprime in translated coordinates
to every earlier positive r with r ω(n-r) H ≤ d, since even one such
collision would trigger removal. The rule also detects the combined
effect of many smaller contributions.

**Remaining implication.** Full divergence is equivalent to eventual
divergence of the retained selected weight, separately for each convention.
For the forward direction request C+1 before discarding. For the reverse
direction use inclusion. This leaves the lower bound on the retained weight
open. A rejected offset satisfying the load inequality need not be selected.

The independent script checks both conventions through 256. Dropping ω
breaks capacity already at n=11 for the admissible set {2,3,5,7} of
translates. Its unnormalized load is 709/210 versus H = 7381/2520.
This tests the admissibility lemma, without claiming this set is greedy.
