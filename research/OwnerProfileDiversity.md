# Exact capacities of actually occupied owner profiles

## Status and boundary

This is an additional finite proof module on PR #184, based on
`7aece55ce81302f044cae08cb3040dede9a97a19`. Its dependency closure consists only of
AcquisitionFixedPoint, SeedRetirement, OwnerProfile and ShiftedOwnerProfile.

The original 15-declaration proof at `90310ba5` has successful dedicated CI.
The new five-module source closure has also passed local Lean 4.36.0 with
warnings fatal, all 25+18+15 exact named audits restricted to the standard axioms,
a separate leanchecker process, and all three replay scripts in normal and
optimized Python. The exact committed-head receipt and remote CI status are
recorded in PR #184; a certificate is never transferred from a different head.
The independent JavaScript implementation also matches the new replay counts.

The result bounds distinct labels in a common owner bundle at the same endpoint.
It does not bound the aggregate weighted owner excess on bounded-full-cost
endpoints, or the repeated use of one label across many targets.

## Actual objects

Fix one endpoint n and its actual acquisition ledger tau. Let b be a selected
owner, and p<r distinct target primes. Each q in the duplicate-free list Q is a
prime with tau(q)=b and divides both positive cofactors

    floor(n/p)-i(q),  floor(n/r)-j(q).

The public ActualSharedRow wrapper additionally records both strict chronological
inequalities

    b < hit(n,p,i(q)) < tau(p),
    b < hit(n,r,j(q)) < tau(r).

Thus the owner and both rows come from the same actual process, and positive
cofactors cannot be replaced by truncated zeroes. No arbitrary incidence graph,
supplied displacement partition, or alternate endpoint is used.

The occupied displacement list is computed by deduplicating the actual image

    D = eraseDups [ i(q)-j(q) : q in Q ].

The arithmetic determinant inherited from ShiftedOwnerProfile is

    Delta(delta) =
      pr (floor(n/p)-floor(n/r)-delta) - (r-p)(n-b).

Define its owner-restricted factor

    G(delta) = gcd(n-b, abs(Delta(delta))).

## Unconditional computed capacity

For every a>=1 such that each q>=2^a, the new actual-row theorem proves

    |Q| <= sum_{delta in D} floor(log2(G(delta))/a).

Both the displacement support and the capacities are computed from the actual
family. In particular no small-support or capacity estimate is assumed. The
empty family gives 0<=0.

The proof has three substantive steps.

1. Each label in the delta fibre divides both n-b and Delta(delta), hence G(delta).
   Distinct primality combines these incidences into divisibility of the full
   fibre product by G(delta).
2. The fibre product is at least (2^a)^k. Taking the exact integer binary logarithm
   gives k <= floor(log2(G(delta))/a).
3. A finite fibre cover inequality sums these capacities over the actual occupied
   support. The generated support contains every label's displacement. There is
   no charge for any unoccupied displacement.

The product-level refinement is also explicit:

    product(Q) divides product_{delta in D} G(delta).

It is stronger than using the unmodified determinant factors. The latter
occupied-factor idea is already present in #199 and is not claimed as new here.

## Quantized support lower bound

If B>1, every label is at least B, and the envelope for every occupied delta is
at most B^L, then each fibre has at most L-1 labels. Consequently

    |Q| <= (L-1) |D|.

The factor L-1 is paid separately in every class. It is stronger than the
aggregate-product deduction |Q|<L|D|, and handles an empty family without a false
strict inequality. Variable capacities are also summed exactly.

For slots below J, the inherited signed envelope is bounded by

    Jpr+b(r-p).

The new actual_window_capacity adapter therefore requires only this single
window envelope to be at most B^L.

## Chronological sharpening

The actual rows also prove the identity

    Delta(i-j) =
      p (hit(n,r,j)-b) - r (hit(n,p,i)-b).

If both rows are after b and i,j<J, each of the two natural positive terms is
strictly below p(Jr-b). Hence

    abs(Delta(i-j)) < p(Jr-b).

The owner-restricted gcd inherits this strict bound. Combining it with the
previous envelope gives the effective per-class restriction

    G(delta) < min((abs(delta)+1)pr+b(r-p), p(Jr-b)).

This chronological refinement was written in #194. The additional contribution
here is its Lean proof and transport through actual rows into the separately
quantized support bound. It can be stronger for owners close to the relevant
row deadline; no uniform improvement over the entire owner distribution is
inferred.

## Exact controls

The independent checker compares the direct pairwise-gcd greedy scan with the
prime-owner scan for all 499 endpoints n=2,...,500. It checks 90,256 actual
two-target profiles, including 16,052 with multiple labels and 12,627 with
multiple displacements. There are 113,450 dyadic capacity checks and 90,256
quantized-capacity checks. The gcd capacity is strictly smaller than the raw
determinant capacity in 89,844 sampled profiles, and the chronological envelope
improves the signed envelope in 5,386 sampled displacement classes. These counts
are finite regressions, not analytic frequency claims.

At n=43, b=1, p=5, r=11, labels 2 and 3 use slot pairs (2,1) and (2,0). Both
target rows precede their actual acquisition deadlines. The two factors are
G(1)=2 and G(2)=3, so the binary capacity is exactly two. Using raw determinant
factors would give capacity eleven. This is a sharp nonempty computed example.

The n=463 mixed-profile control remains essential: labels 2,3,7,11 have product
462, exceeding the old same-slot envelope225. Their occupied gcd factors have
product1848, which exceeds the owner mark462. Thus these factors are not
pairwise coprime and cannot be silently charged once to the owner. Additional
controls cover deletion of an occupied class, repeated labels, empty support,
the n465 nonzero displacement example, lost target lateness, and endpoint
perturbation. At n85 the chronological envelope lowers288 to275.

## Duplicate, license and remaining gate

Checked against the contemporaneous #184/#194/#197/#199/#203/#204 family.
Signed displacements and occupied determinant products overlap #194/#197/#199;
the gcd-factor ingredient overlaps #203, and #204 adds sparse/punctured profile
covers with a chronological bound. The distinct scope here is the computed sum
of per-occupied-class binary-log capacities, separate integer quantization in
each class, and the sharper owner-dependent p(Jr-b) actual-row transport.
No canonical-placement result is added. This is not a historical priority
clearance. The heavy-label reduction in #201 further isolates repeated labels
across many distinct targets as an outstanding obstruction.

Only the repository's existing actual-ledger files and Lean core are imported.
No external proof text or source is copied into the proof. Repository license
and notice files remain unchanged; no registry or upstream submission is made.

In the #170 notation, X=log n, u=log P, J=(log X)^2, and
q>exp(kappa*u^3/X^2). The old per-displacement threshold has scale X^2/u^2.
The exact gcd may reduce a particular capacity substantially, and chronology
may reduce late-owner capacities, but no uniform sum estimate for these
capacities is proved. Typical target supply can have only order log X rough
slots, below that threshold. One-label repeated reuse and the global weighted
Hall deficit remain open on the same bounded-full-cost endpoint sequence.

Reproduce with:

    bash research/check-owner-profile-diversity.sh

An existing exact compiler can be selected with DIVERSITY_PROFILE_LEAN.

DIVERSITY_PROFILE_EXTRA_PATH may supply a read-only exact-version standard-library
path for a separately installed compiler; freshly compiled local module artifacts
remain first in the import search path.
