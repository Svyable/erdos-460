# Simultaneous saturation at one endpoint

For a finite set of primes p ≥ 5, the offsets p and 3p can both have
least divisor p in their translates at a common n **if and only if**
all the primes agree modulo three. These are precisely the first two
optimal slots in the bound of [Harmonic.lean](Harmonic.lean) with L=p.

**Necessity.** Neither n−p nor n−3p can be divisible by 3. This excludes
p and 0 modulo 3, leaving −p for n. Every prime imposes the same test.

**Sufficiency.** Choose a cutoff D above the desired offsets. Make n
divisible by every d ≤ D that is not a multiple of 3. Give n the
remaining residue modulo 3. Such endpoints exist arbitrarily late.
For every a ≤ D and every d ≤ D coprime to 3, d divides n−a exactly
when d divides a. The exceptional factor 3 is handled by the chosen
residue. Two consequences hold at that very same n.

* For every prime in the prescribed class, every offset 3^j p ≤ D
  has least divisor p in its translate, including j=0.
* The offsets 1 ≤ a ≤ D without a nontrivial divisor of n−a at most a
  are exactly 1, 3, 9, 27, … through D. Their reciprocal sum is below
  3/2 by the geometric series.

The final theorem allows arbitrarily many distinct primes above any
bound, any finite depth and any lower bound on both D and n. To obtain
fresh primes, take a prime factor congruent to 2 modulo 3 of 3m−1
with m divisible by all small integers coprime to 3.

## Scope and replay

The file imports the actual Hit predicate. Prime is expressed by minimal
nontrivial divisor and Clear by exclusion of all nontrivial divisors
through the offset. The latter is the elementary version of the rough
predicate. The geometric sum is a written consequence of the Lean prefix
classification. There is no control of the tail after D, no specified
relation between D and n beyond D < n, and no claim of a solution to
Erdős 460 or of priority. The chains after 3p are not claimed to saturate
later slots.

The pinned workflow compiles both Lean modules, checks the named axioms
and runs a fresh kernel replay. The independent oracle uses LCM endpoints
instead of the square product in the proof and checks by trial division.
