# What a rejected offset forces

Use the anchored greedy scan in Erdős 460. The translate of offset a is n−a. Write G, P and R for the full, proper and rough sums of 1/a, respectively. A proper offset has a prime factor of its translate at most a. In the following, a subscript (c,B] restricts the sum to c < a ≤ B, with B < n.

Fix c ≥ 1 and let E be the set of primes q ≤ B that do not divide n−c. The identity of each prime in E can depend on n and B.

## Dichotomy

For every c, every integer s ≥ 0 and every real threshold T, there exists L ≥ c such that for every n and B satisfying L ≤ B < n and |E| ≤ s,

* R on (c,B] is at most 2ˢ.
* If c was selected, G on (c,B] is at most 2ˢ.
* If c was rejected, P on (c,B] exceeds T.

The last case proves divergence of both P and G along every sequence of such rejected centres with fixed c and s and with B tending to infinity. The cutoff L is uniform in n and in the positions of the exceptions.

### Why the upper bounds hold

For any a in (c,B], take a prime q dividing a−c. If q divides n−c, it divides n−a too. This would exclude a from the rough sum since q ≤ a. It would also exclude a from the scan when c is selected. Thus all prime factors of the positive gap a−c belong to E. Since 1/a ≤ 1/(a−c), summing over these gaps costs at most

\[
 \prod_{q\in E}\frac{q}{q-1}\le 2^s .
\]

Only a finite upper estimate for the product is used.

### Why rejection forces proper mass

First suppose all exceptions up to the cutoff are at most r. Let m be their product, with m = 1 for the empty set. Only the bounds 1 ≤ m ≤ r! and the exact prime support matter.

For a prime p larger than c+r!+r consider d = c+mp within the cutoff. Then p divides n−d. If the scan rejects d, an earlier selected b shares a prime q between n−b and n−d. The prime q divides d−b, so q ≤ d. It cannot be exceptional since that would put q in m and imply q divides n−c. Thus q divides n−c and hence mp. As q cannot divide m, it equals p.

Either d itself or an earlier selected b therefore has translate divisible by p. Call the selected offset b in either case. As p divides b−c, p > c, and c is rejected, b has the form c+jp with 1 ≤ j ≤ m. This is a proper offset. Different p give different offsets, because p > r! ≥ j. Each has weight at least 1/((c+r!)p). The divergence of prime reciprocals supplies a finite window forcing the required threshold.

Now suppose at most s exceptions lie above r. The preceding proof determines a finite cutoff D for zero exceptions above r. If the interval (r,D] contains no exception, the proof already works. Otherwise at most s−1 exceptions remain above D. Use the induction hypothesis with the new threshold D and take the maximum of the two cutoffs. This makes L independent of the locations of all s exceptions.

## Long consecutive blocks

Take n = M+c with M positive and even and c ≥ 2. The scan rejects c because n−c = M shares the factor 2 with one of n and n−1. Those translates are already selected. The exceptional primes are exactly the primes through B missing from M, independently of c. Taking the maximum of the finite cutoffs over c = 2,…,k+1 gives a common L. For B = L, choose Q = (L+1)! and M = jQ for any integer j ≥ 1. Then there are no exceptions. Hence for every real T and natural k, some Q ≥ 1 satisfies

\[
  \min\bigl(P(jQ+2+i),\ G(jQ+2+i)\bigr)>T
  \qquad(j\ge1,\ 0\le i<k).
\]

This proves that each high set contains arbitrarily long intervals. In particular its upper Banach density is one, by the definition using the supremum over translates. The density consequence is a written observation.

## Why the original questions remain

The large values on consecutive intervals allow gaps between intervals. The modulus Q depends on both k and T. The hypotheses also allow no conclusion on G for a general endpoint with many exceptional primes. Even at the controlled endpoints, the bound on R stops at B. The remaining range B < a < n could carry unbounded rough mass. Thus neither global pointwise limit in (i) or (iii) follows, and neither is disproved.
