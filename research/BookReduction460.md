# Erdős 460 in one short window

The full pointwise divergence question remains open. The reduction in
[RoughLongBand.lean](RoughLongBand.lean) applies to either convention.

For any pairwise coprime family A in [1,n), put a = n − m for each m in A.
Write F for the sum of 1/a. Fix 0 < ε ≤ 1. Let G retain exactly the terms with

    a ≤ n^ε   and   a < p² for every prime p dividing m.

Then 0 ≤ F − G ≤ D(ε), uniformly in both n and A (two_cuts).

1. If m > 1 and its least prime p satisfies p² ≤ a, charge 1/a to p.
   No prime pays twice by coprimality. The total is at most
   ∑_{j≥2} 1/j² ≤ ∑_{j≥2} (1/(j−1) − 1/j) = 1. The unit stays in the sieve.
2. Every remaining translate in 2^k ≤ a < 2^(k+1) already avoids primes
   up to 2^(k/2). The interval sieve bounds their count by O(2^k/k) for
   large k. Each shell costs O(1/k). The shells meeting a ≥ n^ε run
   from floor(ε floor(log₂ n)) to floor(log₂ n), so their total cost is
   O(1 + log(1/ε)). The finitely many small shells cost at most one each.

Thus full_iff_window preserves every endpoint and the direction of both
implications. The square-root sieve level in step 2 is exactly what survives
step 1. No estimate for the number of exceptional small primes is needed.

## Remaining theorem

The declaration anchored_book takes ε = 1/2 and includes zero as the anchor. For every real M, prove that G exceeds M
for every sufficiently large n under the greedy rule. Equality at a = √n is retained. Equality at a = p² is charged. The upper estimates
above do not imply this. A fixed prefix cannot suffice because at multiples
of lcm(1,...,L) only offset 1 survives among offsets 1 through L for n > L.
