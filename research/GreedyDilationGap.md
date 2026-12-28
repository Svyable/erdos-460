# Selected-pair entropy: sharp pointwise scope boundary

This is a negative transfer test for C. M. Hong's selected-pair entropy charge (Hexagon 2612.08112v1, §3), not a refutation of his theorem. The actual finite greedy carrier is inherited from `Finite.lean`; no alternative greedy model is defined.

Take (n=1+D!t) with (D+1<n). The offsets 1 and 2 are rough; every prime-weighted offset (1+p) for (p≤D) shares (p) with the already chosen offset 1 and is rejected in both conventions. Consequently the squared pointwise difference of pair products (1,2) and (1,1+p) is exactly one. Summing with weight (1/p) gives the prime harmonic sum. Mathlib's existing prime-reciprocal divergence supplies arbitrarily large charges at arbitrarily late actual endpoints, using the same endpoint for both conventions.

This identifies the missing conditional-stationarity and entropy-chain premises sharply. The fixed pair pointwise discrepancy cannot itself have a uniform entropy budget; an application must transport actual selected-pair *laws* and control the endpoint height/localization loss. Nothing here proves a bounded subsequence of the full or rough reciprocal sum, or resolves parts (i) or (iii).

Sources: [Hong](https://hexagonmath.org/2612.08112v1), [our reusable conditional entropy certificate](https://github.com/Svyable/500/pull/624), native mathlib `Nat.Primes.not_summable_one_div`. AI-assisted.
