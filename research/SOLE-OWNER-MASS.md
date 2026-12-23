# Sole-owner harmonic capacity fails

For any prescribed owner offset b >= 2, any real mass target C, and any lower cutoffs T and H, there is an actual anchored greedy endpoint n > H with a finite packet of distinct primes q > b such that a = b + 2q > T, a² <= n, a is rejected, and b is its only earlier selected blocker. In addition, every prime divisor p of n-a satisfies p² > a, and the sum of 1/a exceeds C. The owner b itself is selected.

## Book argument

1. Let W be the product of primes at most b. Divergence of prime reciprocal mass and finite weighted pigeonhole give a finite packet of primes q > max(b,T), all in one residue class c modulo W, with reciprocal sum greater than 3C. No prescribed-class theorem for primes is needed.
2. Take X greater than every b+2q. For each prime p <= b, prescribe n-b modulo p to be 2 if 2c = 1 modulo p, and 1 otherwise. These residues are nonzero and unequal to 2c. For b < p <= X prescribe n = b modulo p. CRT allows n arbitrarily large, in particular greater than (X+1)² and H.
3. No prime <= b divides n-b, so b is selected. For a=b+2q, no prime <= a other than q divides n-a. Also q²>a (q>b>=2 and q is prime). A shared prime with any earlier translated number divides the offset difference, hence can only be q. The two possible earlier offsets are b and b+q. The latter is rejected by parity, through the anchor or selected offset 1. Thus b is the unique earlier selected blocker and a is self-rough in the square-cutoff sense.
4. Since q>b, 1/(b+2q) >= 1/(3q). Summing proves the claim.

The endpoint is `Erdos460.SoleOwnerMass.sole_owner_mass_unbounded`. The integer height is not bounded in terms of the packet size; this is not a counterexample to Erdős #460(i) or (iii), nor to a charge that uses other selected offsets or the height of n. It rules out a uniform per-owner harmonic capacity depending only on that owner's offset, even for actual sole blockers and within the square-root prefix. Earlier fixed-prefix and late-label obstructions in this PR are distinct.

Local verification: Lean 4.36 warning-fatal build, independent leanchecker replay, three named standard-axiom audits; direct CRT and gcd greedy controls over nine prescribed owners (normal and optimized Python). AI-assisted; no historical priority claim.
