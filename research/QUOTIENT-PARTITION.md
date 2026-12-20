# An ordered factor partition for Erdős 460(iii)

Fix n ≥ 1 and write m = n−a for each positive offset a < n.
R(n) denotes ProblemSpec.forcedWeight n, the sum of 1/a over offsets
whose translate m has no prime factor ≤ a. The translate 1 is included.

## One destination per offset

List the prime factors of m in nondecreasing order with repetitions.
Take the longest initial product d ≤ a, allowing the empty product.
Write u = m/d, N = floor(n/d), j = N−u and r = n mod d.

* We have d ≤ a, so j ≥ 1 and a = dj+r.
* Every prime factor of d is at most every prime factor of u.
* Either u = 1 or the next prime factor exceeds floor(a/d) = j.
  Thus u belongs to roughSet N.

Conversely those conditions on d and u force the longest initial product.
The Lean proof strips the smallest prime from a failed translate and
descends to a smaller endpoint. This handles ties between equal primes and
the terminal cofactor 1. In particular, for n = 67 and m = 60 the offset
is 7. The prefix is 2·2 = 4, u = 15, N = 16 and j = 1. The larger divisor
6 cannot be the prefix because its cofactor 10 still has a factor 2.

## Reuse

For fixed d the offsets in its group have total cost at most R(N)/d,
because each u appears once and dj ≤ a. The theorem cover_cap adds this
bound over any finite set of prefix products covering the requested rows.
In the range a < q², where q is the least prime factor of a failed
translate, the product has to be q itself. Thus for any collection of
such offsets and any rough offsets, its mass is bounded by

    R(n) + sum over distinct blocking primes q of R(floor(n/q))/q.

There is no multiplicity factor. This last prime-only formula requires
the square condition. The general partition has no such restriction.

## Uniform rounding

Let H be the harmonic sum of all offsets and set J = 1 + ceil(H).
For d ≥ 2, keep 1/(dj+r) when j < J and charge 1/(dj) otherwise.
Let U be the sum of these charges over all ordered groups with d ≥ 2.
For each rounded term the relative excess is r/(dj) ≤ 1/J. Since all
groups are disjoint, the absolute error summed over all groups is at
most H/J ≤ 1. Consequently

    H − U ≤ R(n) ≤ H − U + 1.

The Lean theorem roughDiverges_iff_surplus proves equivalence for both
greedy conventions. U uses only rough sets at proper quotient endpoints.
This still requires proving that H − U eventually exceeds every constant
at every endpoint. The separate upper bounds R(N)/d may be too loose
when summed. No independence of the quotient endpoints is available.

Run python3 research/check_quotient_partition.py for exact fraction tests.
