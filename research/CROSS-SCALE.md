# How far can prime blockers persist at one endpoint?

The clean assumption in ReflectedBand.lean is local. If the first band
contains a prime, a later disjoint band cannot be clean at the same n.
In the sequel there is one cutoff D, never a new wheel at each scale.

## Construction

Fix D. Assign residue zero at primes q ≤ D, and the next prime after q
modulo q at every other prime. Restrictions of this single assignment
agree on overlaps. For every H and K, the Chinese remainder theorem
gives an endpoint at least K, strictly above H and below
K+H+1+primorial(H). All later prime offsets through H are blocked by
their predecessors, except possibly the last offset n−1 where the
translated integer is 1. The exact statement requires a+1 < n.

Write p for the first prime above D. A composite below p² has a prime
factor below p, which also divides n. Thus for H=p² the only positive
rough offsets below H are 1 and p. This proves the chain construction
discussed in PR #303, with a compatible horizon extension, explicit
height control and an empty run of k consecutive dyadic shells
(p,2p], …, (2^(k−1)p,2^k p] whenever 2^k < D. The prefix contributes
exactly 1+1/p. The result does not specify the rest of the sum.

## Obstruction

If q → p is an increasing prime edge then q divides n−(p−q).
For every gap 2j ≤ 2b all sources therefore divide n−2j.
Distinct prime sources across all scales can be pooled into one product.

Suppose V is any finite set of primes in [Q,H] with 2 < Q and H ≤ n.
Let T be a subset of targets with distinct assigned sources f(p) in V,
f(p) < p and f(p) dividing n−p. Write r=|V|−|T| and k=|T|.
For every nonnegative b with 2b < n, forest_height gives

    Q ^ max(0, k − floor(r(H−Q)/(2b+2))) ≤ n ^ b.

Indeed the sum of all edge lengths is at most r(H−Q). Cancel common
vertices in the sums of targets and sources. Hence there are at most
floor(r(H−Q)/(2b+2)) long edges. Apply the product bound to the others.
The one-path version uses the actual span instead of r(H−Q).

## Boundary of the conclusion

A source can hit several targets in different bands. The distinct-source
hypothesis cannot be silently carried across bands. A target without
an internal edge can have an external blocker, or divide the endpoint.
The construction proves arbitrarily long finite failures of local
lower bounds. The obstruction restricts their cost. Neither supplies a
uniform bound on the entire forced weight along an unbounded sequence,
or a pointwise lower bound tending to infinity. Erdős 460(iii) remains
unresolved by this argument.

The exact tests in check_cross_scale.py are independent finite controls.
