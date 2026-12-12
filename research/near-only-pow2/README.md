# Near-only tariff obstruction at pure powers of two

**FALSIFIER of a height-insensitive finite transfer, not of Erdős #460.**
This strengthens the actual odd-wheel obstruction in #129 by removing
arbitrary CRT anchor factors and putting every displayed row on the
near side of the binary-height tariff of #135.

## Source and exact claim

Parent #129: c557678ff7bf3d78bea07777534cbdf198300747 (branch based on main
f1f50e81bb4cd59aa74103974ea60395b4770859).
AcquisitionFixedPoint.lean blob 8f72fe48981c6466fd41659726ad9fea33f56ea1;
QuarterWeightWall.lean blob b9fe6a2a6b5fe52832a7c06574b19fcf90b20a93.
Read-only comparison: #135 head 17502f547e0bb3b589c1ad1c2ad8d61151b27d24,
whose tariff uses H=floor(log2 n), k(p)=floor(log2 p).
No proof status is inherited from #135.

Use the exact merged Acquisition.Greedy predicate, anchor 0, charged
offsets strictly 0<d<n. For a positive selected owner b and prime p
dividing n-b with d=b+2p, the row is near if k(p)d < H b.
NearOnly requires d>=8, actual anchor eligibility and quarter roughness
(d<4q for every prime q dividing n-d), actual rejection, at least one
such row with 2b<d, and every positive-owner tariff row at d near.
The reciprocal mass of this set through D is nearOnlyWeight.

**Theorem (kernel checked):** for every C in R and N in N there
exist E,D with n=2^E>=N, D²<E and D²<n, every prime factor of n
equal to 2, and for every actual anchored greedy S,

    prefixWeight S D <= 2
    C < nearOnlyWeight n D S.

In particular this falsifies every fixed absolute multiplier (even
with a fixed additive constant) bounding near-only rejection mass
by selected prefix mass under merely the anchor-cap condition of
#135 (Y=2, all displayed rows d>3Y), strict quarter roughness,
and D²<n. It does not falsify a bound restricted to exact growing
primorials or to cutoffs coupled more strongly to n.

## Proof

Choose K so the reciprocal sum of primes 5<=p<=K exceeds 3C,
using Mathlib's certified divergence of prime reciprocals.
Set D=1+2K, E=D!*(D²+N+D+1), n=2^E.
For each odd prime p<=D, p-1 divides D!, so Fermat/Euler gives
2^E=1 mod p. The anchor is even, and its only prime divisor is 2.
Thus OddWheel(n,D) holds. Replaying the pinned #129 theorem gives
precisely selected positive offsets 1 and 1+2^k (k>=1) through D;
their reciprocal mass is at most 2.

For each prime p in the chosen tail, a=1+2p is anchor-eligible
and quarter-rough: among primes through D only p divides n-a,
because every odd prime through D sees n-a congruent to 1-a=-2p
and the mark is odd. All larger prime factors exceed a. The
actual selected owner 1 shares p, rejecting a. This gives a legal
positive row with 2*1<a. Since E>D², every tariff row in the entire
prefix is near: p<=a<=D and log2(p)<=p imply k(p)*a<=D²<E<=E*b
for every positive owner b. The near-only mass therefore dominates
the sum of 1/(1+2p), which is at least one third of the chosen
reciprocal prime tail. All these implications, including the
reciprocal prime tail, are checked in Lean via the pinned parent.

## What remains

The construction has D²<log2 n, so it controls only a tiny prefix.
It says nothing about the selected mass between D and the actual
lower/deep split L(n), or the forced deep-rough mass at the same n.
A height-coupled uniform estimate or a direct lower bound for the
actual same-endpoint lower-plus-deep sum is still required; no
bounded full subsequence, pointwise divergence, or primorial-only
falsifier is obtained. Do not revive a uniform local near charge
without a genuine endpoint-height restriction. No novelty claim,
Palomar submission, upstream modification or merge.

## Verification and reproduction

Local clean isolated directory: compiled both pinned parent modules
from their exact fetched source; Lean 4.35.0-rc2 with Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55.
New module warning-as-error exit 0, seven named transitive-axiom
audits, only propext, Classical.choice, Quot.sound. No admissions
or custom axioms. No separate unformalized analytic step in this
falsifier: prime reciprocal divergence is imported as a theorem.
Pinned repository Mathlib 4.36.0 CI remains a distinct gate.

Independent exact modular gcd replay, python3 and python3 -O:
52 pure-power endpoints, 3460 strict bits, 408 unique near-only
rows and 39 direct integer cross-checks. A real far row at n=16,
a=11, owner 1, p=5 checks that dropping the height hypothesis
cannot justify the general near claim. Unique blocker in the
finite replay is an extra computational check, not an extra
universal Lean claim. No enormous integer 2^E is materialized:
gcd(2^E-a,2^E-b)=gcd((2^E-a) mod (a-b),a-b).

    bash research/near-only-pow2/check.sh

This builds only the isolated audited chain in the repository's
Mathlib environment, not the whole repository.
