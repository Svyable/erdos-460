# Many cheap owners with arbitrarily heavy rejections

Fix a cutoff K, prescribe arbitrary residues of n at primes through K,
and choose integers j and r ≥ 1 and a real C. There is one n with
these residues and j distinct selected offsets b > K of combined
weight at most j/(K+1). For each such b, at that same n, there is
a set of rejected a with

* b < a, a² < n, and total reciprocal weight greater than C,
* a unique prime p ≤ a dividing n−a, with a^r < p^(r+1) and p > b,
* b as the unique earlier selected blocker.

Each p misses n−c for **every** 0 ≤ c ≤ K. Indeed p divides n−b
and 0 < b−c < p. The proof uses distinct p within each batch.
Different owners cannot share a prime by greedy coprimality.
The parameter r lets the exponent r/(r+1) approach one.

## How the construction preserves the previous batches

Start with any lift m > K+1 of the given residues. To insert one more
owner take b = m−1, the old unit offset. For every prime through b
preserve m modulo that prime. Hence n−b is 1 modulo these primes, so
b must be selected. Old offsets and labels through the previous cutoff
are unchanged. Set n equal to b modulo every prime in (b,D], choosing
the new CRT lift above D² and m.

Use a = b + b! p for primes p > b+(b+b!)^r. Then a ≤ p(b+b!), so
a^r < p^(r+1). No prime through b divides n−a. A prime between b
and a ≤ D divides n−a exactly if it divides b! p, forcing it to be p.
Since b is selected, p rejects a and no other selected offset can
own p. Divergence of the prime reciprocal series gives a finite batch
above C before we choose D. Repeat at the new unit offset.

This extends the one-owner construction in
[UnboundedCompatibleLoss.lean](../UnboundedCompatibleLoss.lean).
Choosing j first and then K arbitrarily large makes the combined
owner cost arbitrarily small. Even deleting j−1 selected blockers
leaves a whole heavy batch. There is no bound here on the cost of
all other selected offsets. CRT can make the endpoint much larger
than the last batch. This defeats a direct transfer from large rejected
weight with fresh labels to large owner weight, without resolving
pointwise divergence in (i) or (iii).
