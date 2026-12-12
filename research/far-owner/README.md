# Dyadic-height far-owner tariff (research draft)

Parent #122: 5b675c136e17baf956dd2b83e941c60b3bca85b7; parent #111: 4f3bfa490424ed1583428e233284e1d6a54e70de. Definitions are the exact strict offset predicate in HalfRough: 0<a<n, anchor=true for the primorial rejection equivalence. No translation or convention switch.

## Theorem (written, Lean candidate pending kernel)
Let H=floor(log2 n), k(p)=floor(log2 p). A real positive owner b can witness a quarter-rough rejection a=b+2p, p prime dividing n-b. Call a row far when H*b <= k(p)*a. For the finite set of distinct witness primes at b, product p divides n-b. Since 2^k(p)<=p, sum k(p)<=H. Thus
  sum_far_rows 1/a <= sum_far_rows k(p)/(H*b) <= 1/b.
Taking the union of targets only decreases cost (nonnegative weights). Summing over actual selected owners proves far rejection mass <= full selected weight, in either convention when the positive-owner hypothesis is given. Above 3Y in an even anchored endpoint whose prime factors are <=Y, every quarter-rough rejection not covered by a far row has a real selected b with 2b<a and k(p)*a<H*b. No independent subsequence or synthetic owner assignment is used.

## Hypothesis ledger
- Prime, divisibility and strict offset: from OwnerTarget, #122.
- Positive selected owner for the rejection: from primorial_owner_transfer, conditional on even anchor, quarter-rough, a>=8, a<n, all anchor primes <=Y and a>3Y.
- Distinct primes: Finset, essential for the product budget.
- Dyadic price: exact Nat.log, not an asymptotic estimate. No sieve, PNT, or log-limit input.
- Far coverage: explicit hypothesis on each rejected mark. Union bound tolerates overlapping witnesses.
- Remaining near rows and quarter-rough candidate supply: NOT proved. No same-sequence lower+deep divergence and no bounded subsequence claimed.
- #95 upper-band estimate remains written, not inherited.

On any sequence with complete selected weight <=C, all far quarter-rough rejection weight is <=C at those very endpoints. In a strict wheel interval, if quarter-rough candidate weight tends to infinity on that same sequence, the remaining near-only rejection weight must tend to infinity (selected candidates and far rejections together cost <=2C). This is a written consequence, not a formalized analytic wrapper. Exact next gate: exclude a divergent near-only quarter-rough load on a bounded-weight sequence (or directly prove a weighted supply of selected candidates). Do not assume candidate supply.

## Independent computation
Python direct gcd scan, normal and -O: 1198 complete prefixes n=2..600, both conventions, 1472 far and 698 near rejections. At n=9699690 (19-primorial), owner 31 blocks 89 via p=29 (near: 4*89 < 23*31) and 149 via p=59 (far: 23*31 <= 5*149). This falsifies the expectation that both reuse rows are far; the localization correctly preserves the near wall. Duplicate-prime product failure and equality/empty/strict-unit controls included. Counts are not asymptotic evidence.

Status: written proof + computational replay; Lean source is a candidate until the exact-head dedicated CI and named standard-axiom audits pass. No local Lean binary, no full build, no priority or submission claim. No merge.
