# Uniform large values for the anchored Erdős 460 sums

This is a partial result for (i) and (iii). For either question the requested limit requires a lower bound at **every** sufficiently large endpoint. The theorems below permit isolated exceptions arbitrarily far out.

## Statements

Use the anchored scan with zero present, keep positive offsets strictly below the endpoint, and give offset a weight 1/a. Let R be the rough sum and S the full sum. Rough means that no prime at most a divides n−a. Both functions are the ones from FC460Reference.lean.

For each threshold T and natural numbers k≥1 and r, there is L such that the following holds. Pick any start a≥0 and any step q>0 with at most r distinct prime factors. Among the first N≥L endpoints a+qj, at most N/k have R≤T or S≤T. The same L works simultaneously for all such starts and steps. This is `Progression460.uniform_progressions`.

There is a stronger obstruction. Given any d and any positive integer s, there are U and L such that if more than N/k positions are low in a progression of length N≥L, then q has at least s different prime factors in (d,U]. This is `Progression460.lowEither_forces_prime_factors`. It places no prior restriction on the step except positivity.

For any fixed t progressions with the same bound r on their numbers of prime factors, there is one common index j, bounded only in terms of T,r,t, where all 2t sums exceed T. In particular, starting from **any** a one finds t consecutive high endpoints within a bounded distance. See `simultaneous_high` and `high_run` in the same source file.

## Proof

1. Let P be the product of primes through D. For n>D the rough sum through offset D is a periodic lower bound for both sums. A common factor with an earlier translate would have a prime divisor at most the difference of the two offsets. Thus every rough offset must be selected.
2. The repository's period variance is at most 2. Its period mean is a sum of Euler products divided by their respective offsets. A finite elementary estimate below makes this mean tend to infinity. By the finite Chebyshev inequality, one can make the fraction of low residues less than any prescribed positive constant, for arbitrarily large D.
3. Put g=gcd(P,q). In a block of length P/g each residue visited by the progression occurs just once. The map sending a position to its block number and residue is injective, including in a partial last block. Thus a low residue set B covers at most u+(⌊N/(P/g)⌋+1)|B| positions if the cover starts at endpoint u. This is the finite inequality in `block_bound`.
4. Given d, choose D≥d so that 4 k P(d) |B|≤P(D), where P(d) denotes the product of primes through d. For N≥max(2ku,P(D)), excess frequency implies g>P(d). As P(D) is squarefree, some prime in (d,D] divides q. Repeat with lower cutoff D. The prime intervals are disjoint and every choice of interval precedes the choice of a,q,N.
5. To synchronize t progressions, apply the uniform result with k=t+1. Their bad positions together occupy less than the entire index set.

## Elementary input

Write Z for the product of 1+1/p over primes through x. Expand Z over squarefree divisors b of the primorial, with weight 1/b. For each m≤x, sum log p over its distinct prime divisors. This costs at most log m. Counting multiples and using ⌊x/p⌋≥x/(2p) gives Σ(log p)/p ≤ 2 log x. Consequently the logarithmic moment of the divisor sum is at most 2Z log x. Divisors above x⁴ contribute at most Z/2. The rest contribute at most 1+4 log x by the harmonic estimate, so Z≤12 log x for x≥2. Multiplying by the complementary product of 1−1/p gives a product of 1−1/p², at least 1/2 by telescoping over all integers from 2 through x. This yields the lower bound 1/(24 log x).

## Limit of the argument

Even a single low term in each of infinitely many widely separated blocks can satisfy the progression bounds. The theorem gives a bounded shift to a high endpoint, with a bound depending on the desired height. Removing that shift would require controlling the mass of offsets that appear or expire when the endpoint changes. No such bound sufficient for the original limit is proved here.

The proof also includes a separate logical check, `cover_limitation`. For each i take the first i positive multiples of the primorial P(i), and take the union of those sets. Every sufficiently late element is divisible by P(D) for each fixed D. Therefore the union has arbitrarily sparse periodic covers but contains arbitrarily long progressions. This example concerns the method alone. It supplies no low endpoint of Erdős 460.

## Reproduction

Use Lean 4.36.0 and mathlib at tag v4.36.0. From this directory run `bash verify.sh`. An initial Mathlib cache download requires network access. The script compiles Uniform460.lean with warnings treated as errors, checks the named axiom reports, runs Lean's declaration checker against the imported environment, and executes a finite test.

Uniform460.lean contains the whole development. Read the sections ProgressionCover, ProgressionTower, Uniform460 and Simultaneous for the main argument. The dependencies include a local elementary proof of the Euler estimate and the repository's period calculation. No knowledge of the status of an upstream conjecture is an input.

## Provenance

Adapted from [Svyable/erdos-460 at 62c0edc](https://github.com/Svyable/erdos-460/tree/62c0edca5bcef09456d441293ca37e829d07bea8). The repository credits Eric Li for the almost-all result on paper. The uniform progression argument here makes no priority claim.

All Lean sections are collected into a single file to use a small explicit Mathlib import list.

* FC460Reference retains the seven definition bodies from FC460Reference.lean. The Formal Conjectures Authors retain the Apache 2.0 copyright.
* Finite contains the opening of Finite.lean through the proof of rough_forced. DensityOne and PeriodVariance contain the original period calculations, adapted with local lemmas on division of finite sums and coprime products and current conditional rewrite names.
* GreedyMembership uses the membership proofs from tail/RoughLevBridge.lean. RoughMinorant uses two comparison lemmas from roughdensity/RoughDensityOne.lean. Unused estimates on larger offsets are omitted.
* PrimesLog, Harmonic and ElementaryV give the elementary Euler estimate used in this build. The original repository obtains its estimate through Tau Ceti.

The included proof follows the repository's MIT license except for the Apache-licensed specification. See LICENSE and LICENSE-Apache-2.0.
