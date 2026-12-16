# Lean 4.37 / Tau Ceti sieve pilot

This is a compatibility experiment, not a new solution or registry candidate. The
root Lean 4.36.0 project and existing Comparator profiles remain unchanged.

## Immutable inputs

- Lean: `v4.37.0-rc1`
- [Tau Ceti release commit](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c)
- [Mathlib commit](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8)
- [Release lock](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/lake-manifest.json)
- Current analytic dependency: [PNT+ on Lean 4.36.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/b47896b36cc6e36559189281330930ecf25fae7a/lean-toolchain).
  The upstream main branch also uses 4.36.0; the matching 4.37.0-rc1 tag was not found.

Run `bash scripts/tauceti-sieve-pilot.sh` with elan installed. It creates a fresh
temporary Lake project, copies the current Mathlib-only sources, uses the release's
exact transitive lock, builds the existing finite, oscillation and sieve-counting
modules and a direct Selberg interface, and checks the named axiom outputs. It
does not build the imported analytic Solution, run Comparator or claim compatibility
until the job passes. This isolates the risk of the older PNT+ import graph.

## Research change: reusable upper sieve, not a new lower sieve

The main open pointwise question is to show divergence of the full truncated greedy
sum in both conventions (or find a counterexample). Keep the proper-only theorem
and density-one statements distinct. See [PR 10](https://github.com/Svyable/erdos-460/pull/10)
for the residual delayed/comparable-scale causal cover and [PR 9](https://github.com/Svyable/erdos-460/pull/9)
for weighted moments.

The release contains these actual declarations:

| Declaration | Application | Missing bridge |
| --- | --- | --- |
| `BoundingSieve.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum` | Upper count for a finite family of rough candidate offsets or blockers | Construct a bounding sieve with the actual offset weights; estimate its divisor remainders |
| `BoundingSieve.log_le_sum_selbergTerms` | Logarithmic lower bound on the normalizer, using reciprocal prime density | Verify support includes all primes through the cutoff and density hypotheses |
| `BoundingSieve.sum_inv_le_sum_selbergTerms` | Harmonic normalizer comparison | Same density and prime support checks |
| `BoundingSieve.mainSum_lambdaSquared_selbergWeights` | Avoid reproving the optimized quadratic weight identity | Translate our finite counting expressions |

Source: [SelbergSieve.lean](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve.lean)
and [Bounds.lean](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve/Bounds.lean).
These are attributed developments adapted from PNT+. Later main-branch modules
Legendre, UpperBound, UnitWeight, FiniteFamily and Parity were not present at the
release tag; do not silently import them or claim released lower-sieve coverage.

### Concrete next proof obligations

1. For a fixed input n and dyadic offset interval I, use the finite labels n-d
   (d in I, d<n), a squarefree product of primes up to y, and unit weights.
   A forbidden prime residue is d = n mod p. The divisor counts reduce to a
   single congruence class modulo q, whose count differs from |I|/q by at most
   one for each positive q. Establish this with exact finite arithmetic before
   invoking the upper sieve. On an interval of width comparable to its left
   endpoint, transfer the count bound to harmonic weights by bounding 1/d.
2. For a specified blocker prime p, restrict the offset interval to d = n mod p.
   If p is one of the sieving primes the rough count is zero. Otherwise use CRT
   for simultaneous congruences and retain the divisor remainder. This gives a
   way to bound each prime's candidate coverage; it is not enough to bound the
   union over all delayed blockers without a global capacity estimate.
3. Preserve the lower-sieve candidate supply from PR 10 independently. A Selberg
   upper bound cannot establish it. Try to show the weighted mass lost to delayed
   blockers is smaller than the available candidate mass, using the existing
   disjoint prime reservation and height budgets. If the resulting constants or
   scale sums fail, report the exact inequality that fails rather than changing
   the statement or asserting divergence.
4. Only after the pilot succeeds, port the analytic PNT+ graph or replace it
   with a separately verified dependency-free proper-only proof. Rebuild the
   full Solution, existing exact Challenge/Comparator and independent kernels,
   and record exact revision evidence before changing the production pin.

No change to existing statements, no new priority claim, no Palomar submission.

## Integrated research direction

The current common proof obligation is [UnifiedOwnerCover.md](UnifiedOwnerCover.md), which combines the Selberg capacities, delayed-prime windows, and generalized arithmetic deadlines using one finite dual budget per possible owner. The exact finite regression checks independently constructed arithmetic deadlines and a one-pass forced-owner conflict filter; it is not an asymptotic proof. Earlier notes are inputs to that unified certificate, not additive lower bounds on the same greedy weight.

The next signed-price extension is [ExactSignedPrimeDual.md](ExactSignedPrimeDual.md): finite prefix packing/cover LP exactness with a constructive backward dual, independently verified integer certificates, and a CRT obstruction to uniform fixed-prefix divergence. The constructive and asymptotic portions are written, not Lean-certified.

## Factor-localized frontier

[OwnerFactorLocalization.md](OwnerFactorLocalization.md) derives a uniform admissible dyadic upper bound, summable small-factor weight, and a new factor-ratio exclusion on the relaxed-rough collision graph. This limits the remaining witnesses to positive selected sources rough at a weaker exponent, after discarding the initial and high-ratio witnesses. It also explains why the raw distinct-large-prime semiprime certificate is bounded. Analytic results remain written; the finite injection and signed dual are audited in the isolated pilot.
