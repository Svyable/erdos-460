# Simultaneous sole-owner mass: the finite-prefix obstruction

**Verdict: theorem; a route falsifier, not a solution of Erdős #460.**

Fix any actual anchored greedy prefix through (D<n_0), any finite set
(B) of its selected offsets, a requested reciprocal mass (C), a minimum
offset (T), and a minimum endpoint (H). There is one actual endpoint
(n>H) and cutoff (X ≥ D), with (X^2<n), such that:

* every prime residue through (D) and the complete actual greedy prefix
  through (D) are preserved;
* for **each** (b ∈ B), there is a finite set of rejected offsets
  (T < a ≤ X), of total reciprocal mass (>C);
* each such offset has no dividing prime (p) of (n-a) with (p² ≤ a),
  and its only earlier selected blocker is (b).

The sets for distinct owners cannot intersect.

## Book argument: absorb the old primes, allocate the new ones

1. **Replay.** Common primes of (n-a,n-c), for (c < a ≤ D), divide
   (a-c) and hence are at most (D). Agreement of prime residues through
   (D) preserves each coprimality test, and induction preserves the greedy
   decisions. The same observation preserves all earlier sole-owner marks.

2. **Absorb.** For one prescribed actual selected owner (b), set
   M equal to the product of primes p ≤ D not dividing n₀−b.
mid n_0-b}p).
   Pick a finite packet of primes (q>max(D,T,M+b)) whose reciprocal
   sum exceeds ((M+1)C), using divergence of the prime reciprocals.
   Put (a=b+Mq). Extend the residue prescription: keep the old residues
   through (D), and set (n ≡ b mod p) at every fresh prime through
   the largest new mark (or any larger finite cutoff (X)).
   Choose the CRT endpoint above both (H) and (X^2).

3. **Unique owner.** An old prime dividing (n_0-b) cannot divide (Mq);
   an old prime not dividing (n_0-b) divides (M), so cannot divide
   (n-a). A fresh prime dividing (n-a) must divide (Mq), hence is
   exactly (q). Thus (q) is the only prime at most (a) dividing
   (n-a). Since (q^2>a), the mark is self-rough. Since (q divides n−b),
   it is rejected. Pairwise coprimality of selected translates and the
   common-prime-difference observation identify (b) as its unique
   earlier selected blocker. Finally (a ≤ (M+1)q), so the packet pays
   more than (C).

4. **Iterate at the same eventual endpoint.** Add owners one at a time,
   treating the entire current finite cutoff as the next preserved prefix.
   Replay protects every old packet, even if the offsets grow rapidly.
   The final CRT endpoint therefore realizes all packets simultaneously.

The phase multiplier is the key: no primes-in-progressions estimate
is needed, no assumption that the residue assignment is an abstract
rather than actual greedy prefix, and no separate endpoint for each owner.

## Consequence and boundary

Neither individual nor joint **uniform** rejected-mass upper bounds based
solely on the data of an arbitrary fixed actual finite selected prefix
can work, even for self-rough marks with unique owners below the square
root of the same endpoint. This does not bound the selected mass on the
uncontrolled interval beyond the prefix, and it does not contradict the
pointwise divergence conjecture. A successful payment argument must use
the growing later structure (or a different invariant).

Lean: `research/SimultaneousOwnerMass.lean`, in particular
`selected_replay`, `extended_unique_prime`, `extend_owner_mass`,
`simultaneous_owner_mass`. The independent Python controls exercise
two distinct actual selected owners at one endpoint and replay when
the second packet is added. Prime reciprocal divergence, CRT, and
the prior acquisition interface are explicit dependencies.
