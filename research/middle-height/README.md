# Height-only transfer is insufficient (abstract ledger countermodel)

Parent 46145dfccadd3119a311d0a4ff4019eab82ce9b0.
PR43 read-only pin 72e67ff67ed28a400afadac8103fb898c4b7a89d.

## Written theorem

Let n=P(Y), D=floor(sqrt(n-1)). For sufficiently large Y there
is an abstract assignment of every prime Y<p<=D to distinct
owner groups with distinct integer offsets Y<a<=D such that:

* each prime has exactly one owner;
* each owner offset is prime, hence anchor-eligible;
* a<=p<2a for every assigned prime;
* the product of the distinct assigned primes at each owner is <=n-a;
* the total owner reciprocal weight is O(1), uniformly in Y;
* the total assigned reciprocal-prime mass is log Y-O(log log Y).

This is NOT a greedy counterexample: product <=n-a is not product
dividing n-a. It kills a transfer based only on height, uniqueness,
anchor eligibility and bounded offset ratio.

Proof: partition primes into dyadic bins [X,2X), X=2^j, intersected
with (Y,D]. In each bin group consecutive primes into groups of size
m=max(1,floor(log(n/2)/log(2X))), except possibly the final group.
Use the least prime of each group as its owner offset. For large n,
2X<=2D<n/2, so m>=1 and each product <=n/2<=n-a.
Each owner is distinct and a<=p<2a. The number of groups in a bin
is at most pi(2X)/m+1. Since m>=log(n/2)/(2 log(2X)),
Chebyshev gives total owner weight per bin O(1/log n)+1/X.
There are O(log n) bins, and the geometric error sums to O(1/Y).
Mertens gives total prime mass log log D-log log Y+O(1)
=log Y-log log Y+O(1), using log n comparable to Y.
This proves the claim. Even the standard per-shell upper bound
on owner counts holds, since owners are primes.

## Exact missing arithmetic

The abstract model has no delay at all and still carries the entire
reciprocal-prime mass at bounded owner cost. Thus height alone cannot
eliminate multiplicity. To distinguish real owners from this ledger
one must exploit simultaneous divisibility by n-a, or greedy
acquisition constraints, not merely the size of its factor product.

For real owners, a useful precise target is: for some K(Y)->infinity
with K(Y)^2=o(log Y), show that the sum of 1/p over qualifying primes
with a<=Kp whose owner has more than K such primes is o(log Y).
Together with the delayed-prime estimate this would close the
primorial lane conditional on PR43's written sieve theorem.
The countermodel shows why a height-only proof of this target fails.

Lean count_height certifies the elementary product/height step only;
the asymptotic countermodel is written, using Chebyshev and Mertens.
No claim of novelty or actual bounded greedy sequence.
