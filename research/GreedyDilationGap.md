# Selected-pair entropy: sharp pointwise scope boundary

This is a negative transfer test for C. M. Hong's selected-pair entropy charge (Hexagon 2612.08112v1, §3), not a refutation of his theorem. The actual finite greedy carrier is inherited from `Finite.lean`; no alternative greedy model is defined.

Take (n=1+D!t) with (D+1<n). The offsets 1 and 2 are rough; every prime-weighted offset (1+p) for (p≤D) shares (p) with the already chosen offset 1 and is rejected in both conventions. Consequently the squared pointwise difference of pair products (1,2) and (1,1+p) is exactly one. Summing with weight (1/p) gives the prime harmonic sum. Mathlib's existing prime-reciprocal divergence supplies arbitrarily large charges at arbitrarily late actual endpoints, using the same endpoint for both conventions.

This identifies the missing conditional-stationarity and entropy-chain premises sharply. The fixed pair pointwise discrepancy cannot itself have a uniform entropy budget; an application must transport actual selected-pair *laws* and control the endpoint height/localization loss. Nothing here proves a bounded subsequence of the full or rough reciprocal sum, or resolves parts (i) or (iii).

Sources: [Hong](https://hexagonmath.org/2612.08112v1), [our reusable conditional entropy certificate](https://github.com/Svyable/500/pull/624), native mathlib `Nat.Primes.not_summable_one_div`. AI-assisted.

## Linear-height refinement

For `n % 6 = 5`, offset 2 is selected and owns prime 3, so the dilated offset `1+p` is blocked for every prime `p % 3 = 1`, `p > 5`. For `n % 30 = 3`, offset 6 is selected in the unanchored convention by transporting the actual seed at 33; in the anchored convention prime 3 is already reserved by the zero offset. Thus all primes `p % 3 = 2`, `p > 5`, are blocked in both conventions. The two residue classes exhaust primes greater than 5. Choosing the heavier prime harmonic class and the next endpoint in its progression gives arbitrary charge at linear height, with the endpoint at most 30 above a chosen prime cutoff and lower height bound. The unboundedness for the two-class refinement follows on paper by the pigeonhole principle and the native prime harmonic divergence; Lean directly checks the exact finite class tariff. The first factorial-prefix unboundedness theorem is separate. These are pointwise fixed-start products, not Hong's shift-averaged correlation. 8,848 direct actual greedy checks for n≤1000 and prime p≤251 passed.
