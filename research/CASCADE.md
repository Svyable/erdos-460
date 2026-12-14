# Erdős 460 · How much of each shifted scan matters?

[Lean source](Cascade.lean) · namespace `Erdos460.Packed.Cascade`

All statements concern the strict anchored scan. Write W(n) for the full
reciprocal sum and P(m,r) for the contribution at offsets 1 through r−1
of the actual scan at m. The anchor costs zero.

## A common prefix test for a block of shifts

Choose integers n,h,K ≥ 1 and z ≥ 0 with n < (z+1)^(K+1). Put
k = floor(log₂ z) and R = 2^k k(k+1). For every r ≥ max(h+1,R),
`prefix_test` gives

    P(n+h,r) ≤ W(n+h) ≤ P(n+h,r) + K (1/h + W(n)) + 1.

The lower bound follows by inclusion. For b ≥ 1 and b ≤ h < b+H,
take r = max(b+H,R). By `prefix_counts`, the number of children with
full cost ≤ u is at most the number with prefix cost ≤ u. That prefix
count is in turn at most the number with full cost ≤ u + K(1/b + W(n)) + 1.

Thus for W(n) ≤ D and fixed K the additive loss is uniform. Taking
z = floor(n^(1/(K+1))) makes R at most z log₂(z) (1+log₂(z)).
One can choose any fixed positive exponent for the inherited cutoff
by choosing K large enough. The additive constant grows with K.
Shifts at least R only require testing offsets through h.

## What remains inside the prefix

A child offset d > h has the same mark as parent offset d−h.
A short offset satisfies d < scale(floor(log₂ p)) for every prime p
dividing the mark, where scale(k) = 2^k k(k+1). The earlier packing
theorem pays at most one unit for all nonshort selections together.

For every selected parent offset b, including zero, collect all short
selected child offsets d > h+b sharing a prime with n−b. Their total
reciprocal weight is the load at b. A nonempty collection means the
child lost the mark n−b. An earlier child selection took a prime of
that mark which none of the collected selections can use (`incoming`).
Two different collected selections cannot use the same prime either.

If the load exceeds K/(h+b), pay only the selections sharing some
prime greater than z with n−b. There are at most K such primes by
the product bound. Otherwise pay the entire collection. A retained
mark consumes at most the same budget and has no outgoing edges.
Summing over b costs at most K(1/h + W(n)). Multiple payments for
one child only increase this upper bound.

The residual E consists of short selected child offsets d > h whose
parent offset was rejected and for which **every** parent blocker
exceeds its budget and shares only primes ≤ z with the child mark.
There is at least one blocker, so d < R. With E measured in reciprocal
weight, `sandwich` proves

    P(n+h,h+1) + E ≤ W(n+h) ≤ P(n+h,h+1) + E + K(1/h + W(n)) + 1.

## Why silence in the parent prefix is insufficient

For fixed K ≥ 1 and any H,A,C, `obstruction` produces Y ≥ A and
parents n > Y occurring with bounded gaps sufficiently far out.
They select nothing at offsets 3 through Y and P(n,Y+1) ≤ 2.
For every shift 1 through H and every admissible z, the residual
alone contributes at least C in [H+A+1,Y]. The proof applies
`local_bound` to the same wheel family as `Amplify.nearby`.
Y and the gap bound can depend on all four parameters.

This leaves the decisive question open. Does a bound on **all** of
W(n), including the tail beyond Y, force enough children to pass the
common prefix test to contradict the exceptional-set bound? The wheel
construction gives no uniform upper bound on that tail. Neither a
bounded subsequence nor unconditional divergence follows here.

Run `DEEP_REPLAY=1 bash research/check-amplification.sh` with the pinned
Lean distribution for kernel checks, axiom audits and independent replay.
