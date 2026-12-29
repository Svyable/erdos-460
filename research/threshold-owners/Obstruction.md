# When every bounded wheel loses the same prefix

This concerns the six-slot diagnostic of [the original experiment](https://github.com/Svyable/lightcone/blob/a5693f7269281b959b3feda0f0cd20fb1cdf1315/docs/scouts/gln/same-endpoint.md). It is a counterexample to a proposed proof method for #460. The full and rough divergence questions remain open.

## Statement

Write R(n,x) for the sum of 1/d over 1 ≤ d ≤ x satisfying the native Forced predicate. A clear offset has no prime ≤ z dividing n−d. Live offsets are clear and also exclude every prime with 7p ≤ d dividing n−d. A slot is a clear offset with at least one prime divisor p of n−d in the range p ≤ d < 7p. Define S_z(n,x) as the live reciprocal sum minus the slot reciprocal sum. Slots are charged once per offset. This gives the proposed estimate the benefit of deduplication. All weights are exact rational numbers.

[Blind.lean](Blind.lean), Erdos460.WheelTest.blind, proves

$$
\forall Z,B,N\in\mathbb N\;\exists n\ge N\;\exists x<n:\quad
R(n,x)>B\quad\text{and}\quad\forall z\le Z,\quad S_z(n,x)<-B.
$$

The same n and x serve every wheel through Z. The original sum over prime labels can only cost more at exact reciprocal weights. No statement about a fixed precision rounding rule is used.

## Proof

1. Choose a prime q>Z. By [prime_tail](PrimeTail.lean) and a finite pigeonhole argument, some residue t modulo q contains primes 7q<p≤D with reciprocal sum greater than 2B+4. The argument needs no theorem about distribution in a prescribed progression.
2. Choose M divisible by every prime through D except q with M+t divisible by q. This M is positive because the chosen class contains primes greater than q. Take Y so large that primes M+D+N<p≤Y have reciprocal sum at least B+3. Set n=(Y+M+N+D+1)Y!−M.
3. Through D, the only possible forced offsets are powers of q, including 1. Their mass is at most 2. For each chosen prime p at d=p, the prime p divides n−p. The offset passes every wheel through Z since every prime ≤Z divides n and none divides p. Yet q divides n−p and 7q<p. Thus the slot is already dead before the charge. These distinct false charges have total weight greater than 2B+4.
4. For primes M<p≤Y, the offsets d=p−M are forced. A prime ≤d dividing n−d would divide both n+M and n−d, hence p, impossible. Each contributes at least 1/p. The mass therefore crosses B+2. At its first crossing x>D the mass is at most B+3. Subtracting the dead slots proves the strict negative bound. The charging inequality also accounts for all live nonrough offsets.

The elementary rational prime-tail proof bounds the reciprocal weight of integers with all factors ≤ k by 2^k. Increasing k introduces a scaled copy costing at most half the new sum. If a long prime tail cost at most 1/2, covering nonsmooth integers by multiples would bound the harmonic sum by twice that smooth bound. Dyadic blocks contradict this. For the classical real-series statement see Michael Stoll's Mathlib.NumberTheory.SumPrimeReciprocals. The finite proof here supplies explicit rational blocks without analysis imports.

## GLₙ scale check

[Ceiling.lean](Ceiling.lean) checks the loss in a direct application of [constantterm/gln's additive large sieve](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/RankTwo/Automorphic/FourthMoment/LargeSieve/BesselAdditiveLargeSieve.lean) at the safe separation scale H². Each modulus p has p−1 nonzero coefficients of magnitude 1/p. For any two moduli 2≤p,q≤H, taking just their energies already gives

$$
\left(\sum_{i<H}w_i\right)^2\le
 H^2\left(\frac{p-1}{p^2}+\frac{q-1}{q^2}\right)\sum_{i<H}w_i^2.
$$

This is an independent rational calculation of the size of the upper bound, with no import of the donor. It measures no actual cancellation. It rules out extracting a saving from that blanket bound alone. A tighter frequency selection or a phase-sensitive estimate is still possible.

A fixed wheel can be repaired by dropping charges on all dead offsets, but exact survivor testing already requires the missing arithmetic information. The next test should condition on the actual cofactor, keep the common endpoint phases, and outperform the displayed scale. Neither a bound adaptive in n nor a lower bound on a different prefix is ruled out.
