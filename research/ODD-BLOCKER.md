# One offset per odd prime

For every natural endpoint n, use 1 ≤ m < n and a = n − m. The forced
sum counts 1/a exactly when m = 1 or every prime dividing m exceeds a.
The target asks for this sum to exceed every real C at every sufficiently
large n with a valid greedy set. The sum itself is independent of that set.

## The finite identity

Fix 2 ≤ L and U ≤ 3L. Take any set S of such m with a ≤ U and no prime
factor ≤ L. A lost m has least prime p with L < p ≤ a. Both m and p are
odd, so m = p(2k+1). Consequently

    n = 2p(k+1) + (a−p),     0 ≤ a−p < 2p.

Thus a = p + (n mod 2p). In particular p determines m. Conversely,
keep p only when this offset is ≤ U, its translate belongs to S, and the
least factor of that translate is p. Then it witnesses a loss. This proves
a bijection, including ties at a = p. The terminal m = 1 never loses.

In Erdos460.OddBlocker.balance the exact loss is the sum of 1/a over
these primes. Dropping the translate and least-factor tests yields lower.
The resulting bound only uses the fixed-cutoff mass and residues of n.

For example n = 30, L = 3, U = 9 gives p = 5 and a = 5, hence m = 25.
Prime 7 also gives a = 9, but its translate 21 fails the cutoff.
Counting both primes gives a valid upper bound on loss with slack 1/9.

## What remains

Erdos460.OddBlocker.aggregate adds lower bounds for disjoint candidate
sets at one n. Erdos460.OddBlocker.divergence requires these differences
to exceed any prescribed C eventually, uniformly in n. The proof supplies
no such estimate. A concrete route is to use the disjoint bands
L < a ≤ 3L with L = 2·3^i and retain only positive differences. Proving
unbounded growth of their sum at every sufficiently large endpoint would
suffice. Failure for those bands would leave the original question open.

Replay with `lake build ProblemSpec` followed by
`lake env lean -DwarningAsError=true OddBlocker.lean`.

## Exact residue counts across all scales

For each L = 2, 4, 8, … up to 2^⌊log₂ n⌋, take the offsets L < a ≤ 2L
with a < n. Strike the class a ≡ n (mod p) for each prime p ≤ L.
For L < p ≤ 2L strike only p + (n mod 2p), if in the band. Count the
remaining offsets as F(n,L). The implementation indexes them by m = n−a.

Why one hit suffices: surviving the first stage makes m odd. If p divides
m and p ≤ a, the odd quotient recovers the unique slot since a < 3p.
Conversely the slot has the same residue as n modulo p and is at least p.
Taking a set image removes duplicate hits. At n = 42 and L = 4 the first
stage leaves offsets 5 and 7. Both primes 5 and 7 hit 7, so F(42,4) = 1.

Write D(n) = ∑ F(n,L)/L. The disjoint bands cover every eligible offset
above 2, including the terminal m = 1 whenever n−1 > 2. Hence

    D(n)/2 ≤ forcedWeight(n) ≤ D(n) + 2.

Erdos460.ResidueBands.divergence_iff gives the exact remaining question:
for every real C does some N ensure D(n) > C for every n ≥ N?
It applies to both greedy conventions. It leaves that arithmetic question open.

Replay with `lake build OddBlocker` then
`lake env lean -DwarningAsError=true ResidueBands.lean`.
The independent finite comparison is `python3 research/check_residue_bands.py`.

## Squeezing the second stage by sieving the cofactor

For L ≥ 2 let C count candidates in (L,2L] after removing prime divisors
through L. For primes L < p ≤ 2L require floor(n/p) ≥ 2 and p + n%p ≤ 2L.
Count such primes in B(z) if q = floor(n/p) − 1 has no prime divisor ≤ z(p).

For every lost candidate m the least prime p satisfies p ≤ n−m < 2p.
Dividing n = m + (n−m) by p therefore gives m = p q. Conversely the
test through p−1 makes p the least prime of p q, so it recovers exactly
one lost candidate. Equality of factors is allowed. Thus the loss count is

    B(2L) ≤ B(p−1) = C − F(n,L) ≤ B(L).

The two outside tests have fixed cutoffs across the band. In the upper
loss count distinct primes may still hit the same translate. In the lower
loss count a cofactor with a second prime in the band is rejected.

Let E(z) sum max(C − B(z), 0)/L over the same dyadic bands as D.
The theorem CofactorSieve.uniform gives E(L)/2 ≤ forcedWeight ≤ E(2L)+2.
A uniform divergence proof for E(L) would suffice. The squeeze alone
does not establish that estimate or bounded total error.

Replay with `lake build ResidueBands` and
`lake env lean -DwarningAsError=true CofactorSieve.lean`.
