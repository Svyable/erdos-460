# Exact difference charge for #460

Fix one endpoint n and one positive M. List the offsets in decreasing order.
Write d(a) = gcd(M,n−a), and let J be the lcm of all d(a).
For every offset a form just one number

    c(a) = gcd(d(a), lcm { a−b | b in the list, b < a }).

The empty lcm is 1. Then ∏ d(a) = J ∏ c(a). In particular J divides M.
This replaces the all-pairs product by an equality. At each prime-power
level the first occurrence costs nothing and every subsequent occurrence
costs exactly one copy of the prime. The proof uses divisibility throughout.

For two consecutive bands the combined charge equals the two internal
charges times gcd(J₁,J₂). Iterating uses the running lcm of earlier bands,
so a factor appearing in k bands contributes k−1 cross-band copies.
No separation or distinctness of owners is required. The same owner
can supply unrelated factors, as in the 29 and 59 test.

For an owner b take M = n−b. For a pool of selected translated values
take their product. A chosen witness dividing M and n−a divides d(a).
The witness_budget theorem also works directly with any chosen w(a) dividing both M and n−a, replacing d(a) by w(a) in every charge and giving divisibility instead of equality. The full load counts all such factors, including factors that might be too
large to be actual blockers.

## Reverse test

If n is a positive multiple of every offset under test, adjoining zero
with M = n makes the charge exactly the product of those offsets.
In particular n = (D+1)! saturates the whole prefix 1 through D.
Every a from 2 through D has a prime divisor at most a dividing n−a.
This explains why prefix estimates alone cannot force divergence.
The construction says nothing about a bounded full subsequence.

## Remaining target

ProblemSpec.RoughDiverges true still requires the reciprocal weight of
all rough translates to exceed every constant eventually. One needs
control on the surviving weight outside saturated prefixes. This file
proves a finite arithmetic identity only. No novelty claim.

From this directory with Lean 4.36.0 run
`lean -DwarningAsError=true -o Reuse.olean Reuse.lean` and
`LEAN_PATH=. leanchecker --fresh Reuse`.
