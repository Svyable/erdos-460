# The next-wheel-hole tariff (Erdős 460(ii))

**Written + exact finite check; Lean local adapter in CI, limiting numerical
replacement not yet certified.** This is an upper bound on the actual
proper-only mean, not its computed value and not (i)/(iii).

For endpoint n, convention b, retain the actual greedy prefix through D=18.
For each p in {2,3,5,7,11,13,17}, call a proper offset owned by p if
p=minFac(n-a) <= a. Pairwise coprimality ensures at most one such offset
for each p.

* If p already occurs in a selected translate in the prefix, a future
  occurrence is impossible. Its entire owner charge is the exact prefix
  contribution (zero if the prefix owner was not proper or had another
  least factor).
* Otherwise, let L be the smallest a>D with a congruent to n mod p,
  avoiding every residue n mod q for q in the seven-prime wheel that
  has already been spent in the prefix, or satisfies q<p.
  Every future proper p-owned offset satisfies these constraints, so its
  value is at most 1/L. Existence of L follows by CRT for a prime not
  spent in the prefix. The finite search stops within one full wheel.

The prefix decisions are determined by the residue of n mod M=510510
for n>D: any common prime between candidate translates divides the
difference of their offsets, which is at most 18 for this prefix.
The seven-prime wheel also determines every small prime spent in the
prefix and the next feasible hole L. Thus this tariff is a genuine
periodic upper bound for the actual p-owned charge, not a probability
model. Its limit is exactly the average over M residues.

Replace each of these seven original fixed-cutoff head rows in the
379/200 limiting mixed-ledger cap (#347) by this improved tariff. The
old row is 1/L_old + delta_p*sum_{p<=d<L_old} 1/d, where
delta_p = (1/p)*prod_{q<p}(1-1/q) and L_old=floor(1/delta_p).
Keep all other head rows and the original tail; choose the original
band cutoff beyond 17 with arbitrarily small tail. Because the head
cutoff is fixed, original row averages and wheel-hole averages
converge separately, so subtracting the old finite seven-row charge
and adding the improved one is legitimate. No interchange of an
unbounded sum of optimizers is needed.

Exact rational arithmetic gives upper bounds:
- anchored 0.8769564124643088... < 22/25;
- unanchored 1.1937233921456751... < 6/5.

The checker enumerates all M residues and reconstructs the greedy
prefix using the prime masks; independently verifies a direct gcd
scan at fixed controls. The local Lean lemmas target the exact
coprimality prerequisite, least-owner exclusion, one-owner cardinality,
wheel-hole tariff, and zero future charge for a spent prime. The
remaining certification task is periodic finite evaluation and
replacement in the limiting mixed ledger. Strict tariff improvement
does not establish the true mean. The registered proof is untouched.
