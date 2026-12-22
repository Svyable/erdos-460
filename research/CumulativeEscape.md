# A cumulative escape at a rejected offset

Let the anchored greedy scan reject a positive offset s. Write E(D)
for the primes at most D that do not divide n−s.

**Uniform statement.** For every fixed s>0, integer B≥0 and real C,
there is a cutoff D such that at every n>D with s rejected and
|E(D)|≤B, the selected **proper** offsets in (s,D] alone have reciprocal
weight greater than C. At the same n the rough weight in (s,D] is at most
2^B. Both estimates use the actual offset as denominator. The exceptional
primes need not be fixed in advance.

## A prime gets a distinct payment

Suppose no new exception occurs between L and D. Set k equal to the
product of E(L). For a prime p larger than s,L,k with s+kp≤D, test
the offset s+kp. A prime q≤D dividing its mark cannot be exceptional,
since exceptions divide k and do not divide n−s. Thus q divides kp
but does not divide k, forcing q=p. The anchor cannot own p since
0<s<p and p divides n−s. If the test fails, an earlier selection
already owns p. The first possible offset s is rejected, so the owner
is at s+jp with 1≤j≤k. It is proper. Two distinct source primes
p,p′ cannot have the same owner since pp′>kp.

Consequently the sum of 1/p over any such prime family is at most
(k+1) times the proper weight in (s,D]. The multiplier is bounded by
the product of the integers from 2 through L, independent of n. Prime
reciprocal divergence therefore gives D>L such that a cheap scan must
have an exception in (L,D]. Iterating B+1 times proves the claim.

## The CRT converse for the same prefix

If s<a≤D is rough, every prime dividing a−s lies in E(D). The reciprocal
sum of positive integers supported on B primes is at most 2^B. The
finite proof separates multiples of q and divides them by q, costing
at most half the original sum.

Start with any endpoint N and a rejected s≤Z<N. Keep every residue
through Z and impose n≡s at all remaining primes through D. CRT gives
arbitrarily late n. All original greedy decisions through Z survive.
The rough estimate is uniform in the requested proper gain, with
B=|E(Z)| evaluated at N. One may start with the square-escape example
N=100, Z=9, s=2.

## Unresolved implication

The result does not bound the rough sum beyond D or imply unrestricted
divergence. An endpoint sequence with bounded full weight has to keep
introducing exceptions at every fixed rejected centre. The proof gives
no cumulative lower bound when every tested interval has an exception.

The written argument in [affine-defect](affine-defect/README.md) treats
a stronger analytic hypothesis on the reciprocal sum of exceptions.
The proof here uses cardinality and elementary prime reciprocal divergence,
with no progression estimate or unproved supply assumption.
