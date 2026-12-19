# Varying-cutoff coverage obstruction

**Lean theorem.** For a finite list of pairs (d,H) with 2H ≤ d, the number of distinct endpoints at most N that lie within H of a positive multiple of a corresponding positive d is at most the sum of floor(2N/d)(2H+1). The theorem is `Erdos460.CoverCounting.covered_count`.

**Written consequence, not yet in Lean.** Let p_i be the i-th prime. At stage j, require the centre to be divisible by at least r_j ≥ δj of the first j primes, with a fixed δ>0. The maximum distance allowed is H_j ≤ exp(B j^α), with fixed B and 0<α<1. Here is a uniform bound, even if j is chosen separately for every endpoint:

1. A qualifying centre is a positive multiple of some product d of r_j distinct primes from the first j. Each d is at least (r_j+1)!, since p_i≥i+1. For large j this also gives 2H_j≤d.
2. Applying the finite counting bound up to N, then dividing by N, gives an upper bound 2(2H_j+1)·2^j/(r_j+1)! on the fraction covered for stage j. There are at most 2^j candidate products. The bound is independent of N.
3. Sum over j≥J. For each N, only finitely many stages can hit, since (r_j+1)!−H_j tends to infinity. The numerical series is summable by the factorial growth, so its tail tends to zero. For any scale selection j(n)→∞, only finitely many endpoints use stages below J; thus its covered set has density zero.

This rules out a particular short-shift covering strategy, even with adaptive cutoffs and partial prime retention. It does not show bounded rough mass on any subsequence and does not resolve #460(iii).

Replay from this directory with the repository’s Lean 4.36.0: `lean -DwarningAsError=true -o CoverCounting.olean CoverCounting.lean && LEAN_PATH=. leanchecker CoverCounting`. Both commands exited 0; all six printed declarations use standard axioms only. This is a standalone check, not a full repository run.
