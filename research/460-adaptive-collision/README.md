# Same-endpoint sieve collision budget

This package is a finite deterministic adapter for the unresolved rough-only part of Erdős 460. It does not prove (i) or (iii).

## Typed spine

Let S be any finite set of offsets with diameter strictly below K². At an adaptive prime stage p≥K let T(p) ⊆ S be arbitrary. P is a finite set of distinct primes, and a collision is a pair a<b with p | b−a. Because distinct primes p,q≥K cannot both divide a positive difference <K², forgetting the prime label is injective over the union of all collision pairs, regardless of how T(p) was chosen. Any nonnegative pair weight can therefore be charged once, including reciprocal products. The discounted collision tariff divides by K.

- AdaptiveCollision.adaptive_pair_budget: cardinality bound.
- AdaptiveCollision.adaptive_weighted_pair_budget: arbitrary nonnegative pair tariff.
- AdaptiveCollision.adaptive_discounted_collision_budget: apply weight 1/p once.

## Exact falsifier

Condition on the n=0 residue modulo 2,3,5. The preliminary survivors in [23,37] are {23,29,31,37}. At p=7 their residues are 2,1,3,2. The uniformly chosen residue removes two marks together with probability 1/7; it removes one mark with probability 2/7, and none with probability 4/7.

The surviving count has mean 24/7 and variance 26/49, strictly larger than the independent-thinning variance 24/49. Its lower probability generating function at z=1/2 is 3/28, strictly above (4/7)^4. Thus **conditional independent lower-tail domination is false** even on a genuine interval. Unconditional CRT marginal/second-moment results are not refuted. The collision budget prices pair repetitions simultaneously, but a deterministic integer-height transfer or genuine same-endpoint lower bound is still missing.

The elementary arithmetic uses the same pair-difference/prime-product idea as the existing WeightedDivisorBudget.lean; the new adapter permits arbitrary adaptive survivor sets rather than requiring a decreasing weight on the full interval. No historical priority claim. A standalone typed check passed on Lean 4.36; exact pinned source CI is the release gate.
