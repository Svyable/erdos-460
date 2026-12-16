# Tau Ceti analytic bridge for Erdős 460

Isolated Lake experiment; the root Lean 4.36 verified solution and its
independent kernel evidence are unchanged.

Release: https://github.com/TauCetiProject/TauCeti/releases/tag/v4.37.0-rc1
Annotated tag 6cee017be0cacf94fde6addcbf5fb8c7aba79105, dated
2026-11-20 14:18:48 UTC. Target commit e0e414ce57522ba17560057ad0d7f2edab91bf0c.
Lean leanprover/lean4:v4.37.0-rc1.
Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.
Upstream security-audit reference in annotated tag:
8794ab329bb60340fa690a2902cf995f0571721b.

The manifest is seeded from that exact upstream release's manifest, with
TauCeti added as the direct dependency and its dependencies marked
inherited. CI must validate Lake compatibility and pins; do not claim the
new package is verified until its actual build and axiom audit pass.

Follow https://taucetiproject.org/#use-it-from-lean for cache setup.
No separate Mathlib dependency is declared. Use exact imports rather
than the intentionally empty root TauCeti.lean.

## What the release actually contains

- NumberTheory/Mertens.lean: uniform reciprocal prime-band estimate,
  two-sided product bounds, exact asymptotic Mertens product.
- NumberTheory/Chebyshev/Mertens.lean: elementary explicit log(p)/p sums.
- NumberTheory/Chebyshev/PrimeTail.lean: explicit prime-square tails.
- NumberTheory/PrimeCounting/Asymptotics.lean: PNT fixed-scale intervals,
  for the stronger proper pointwise lower bound.
- NumberTheory/SelbergSieve{,/Bounds,/LambdaSquared}.lean: normalized
  Selberg UPPER-bound sieve weights, normalizer and coefficient bounds.
- Data/Int/ChineseRemainder.lean: arbitrary two-modulus CRT.
- NumberTheory/SmoothNumbers.lean: factorization of S-factored integers.

The pinned release's file inventory has no identified lower-bound
linear sieve module. Selberg's upper bound cannot substitute for the
lower-bound sieve. No claim that a lower sieve is absent from every
declaration, or that Tau Ceti resolves the open mathematical gap.

## New bridge targets

1. Conditional survival V(x)/V(y) bounded above and below by constant
   multiples of log(y)/log(x), uniformly for 2<=y<=x. This replaces
   the conditional prime-level tail estimates in the zero-liminf proof.
2. Uniform upper reciprocal mass of a prime band, for localization of
   blocking primes.
3. Finite logarithmic prime-square tail, for two-prime collisions.

The audit also checks eight selected upstream declarations for transitive
standard axioms. These are small, statement-explicit adapters, not a
new solution to full pointwise divergence.

Next: instantiate BoundingSieve for translated interval residues and
for quotient progressions, derive uniform upper counts and error bounds,
then use those to limit shared blocker incidences. The lower-bound
linear sieve and global arithmetic-height/causal-cover estimate remain
separate obligations. The experimental package deliberately does not
depend on the root PNT+ version or change its toolchain.
