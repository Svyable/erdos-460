# A common set across a punctured greedy window

Target: Erdos460.ProblemSpec.FullDiverges true. This result covers a family
of inputs and leaves the universal quantifier open.

Fix a radius s, a real threshold C and E ≥ 0. For every sufficiently large
D and every Q > D with

    H_D sum_{prime q ≤ D, q does not divide Q} 1/q ≤ E,

there is one finite set B of translates with the following properties.
For every natural n with |n−Q| ≤ s other than Q and Q+1, every anchored
greedy scan contains B and its weight exceeds C even on B alone.
Every member of B is rough for n < Q and proper for n > Q+1.
Both intervening scans omit B entirely. Their total weights are undetermined.

## Proof

Take m = Q−p for primes s < p ≤ D−s. Any rejecting earlier translate b
(including the anchor) has a shared prime q ≤ b−m ≤ s+p. If q divides Q,
then q divides p and equals p. The only possible such earlier translate is
Q. At the noncentral endpoints Q is absent, since either Q ≥ n or a prime
factor of n−Q already divides Q. The error hypothesis forces all primes
up to s to divide Q for D large enough.

Otherwise q is an exceptional prime. Charge p to (q, floor((s+p)/q)).
The quotient is positive and (s+p) mod q equals (s+Q) mod q, so the pair
recovers p. Each charge costs at most the reciprocal of the product.
Summing gives the displayed error bound. Removing exceptional p themselves
costs at most E more in prime harmonic mass. The unbounded prime sum from
Oscillation.lean supplies the common set. For p dividing Q the prime p
crosses the roughness cutoff exactly at Q.

This extends the fixed shift in Oscillation.lean and the exact-wheel
membership analysis of research/shift-tail/ShiftTail.lean. The finite
error bound is independent of the qualitative window conclusion.
A fixed error cap forces divisibility through every fixed cutoff eventually,
so it does not cover arbitrary centers.

Replay with `lake build ProblemSpec Oscillation` followed by
`lake env lean -DwarningAsError=true ShiftDefect.lean`.
