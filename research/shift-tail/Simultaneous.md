# Disjoint rejections after excluding arbitrary offsets

Fix n ≥ 1, Y ≥ 1. Call q a label of a if q is prime, q ≤ a and
q divides n−a. Use strict offsets a < n. Let A be any family in which
every offset has a label and all labels are at least Y. Assign each
a an earlier w(a) sharing a label with a. This includes both questions.

* For (iii), a nonrough offset has a label q. Take w(a) = a−q.
* For (i), for each rejected offset take any genuine earlier selected
  blocker, possibly zero. A common prime divides the gap.

Let F be any set of offsets in [0,n). Put

    W(A) = ∑_{a in A} 1/a
    L = floor(log₂ n) (1 + log n) / Y.

**Finite theorem.** If W(A) > (|F| + 2k)L, there are k offsets in A
with distinct assigned witnesses, pairwise disjoint label sets, and
every label missing from every n−b with b in F. The witnesses and
forbidden set may be chosen after inspecting the whole scan.

For one label q the map a ↦ floor(a/q) is injective on its hits,
since a mod q = n mod q. The quotient is positive, so the sum of
reciprocals is at most H_n/q. Each n−b has at most floor(log₂ n)
distinct prime factors. Thus all hits on F together cost at most
|F|L. Choose a surviving a and add both a and w(a) to F. This
prevents any repeat of its labels or its assigned witness. Iterate.

**Consequence on paper at a single endpoint.** Set
b = floor(sqrt(log₂(n)/24)), Y = 2^b. For each integer j from
6b² through 12b²−1, take offsets in (2^j,2^(j+1)] whose marks
avoid the primes through Y. These bands are disjoint and below or
at sqrt(n). The repository's HeightSieve.lower with progression step
1, start n−2^(j+1) and length 2^j gives at least 2^j V(Y)/2 hits,
where V is the product of 1−1/p through Y. Each band contributes
at least V(Y)/4. By mertensLower_holds the total is at least c b
for an absolute c > 0 and all sufficiently large n.

If the weight in either question is bounded by a fixed C, removing
the rough or selected offsets respectively leaves weight ≥ c b−C.
Take k = floor(Y / b^4) and F = {0,…,k−1}. Then (|F|+2k)L is
bounded independently of n, so the theorem applies for every
sufficiently large such n. The k labels obtained by taking one per
row are distinct and each simultaneously misses n,n−1,…,n−k+1.
In (i) the k distinct selected blockers are also at least k.

This last asymptotic combination is a written deduction. The Lean
file proves the finite estimate, extraction and two witness lemmas.
Counting k witnesses still allows them to be as late as sqrt(n).
The bound k/sqrt(n) tends to zero. No divergent weight follows.
