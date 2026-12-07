# Erdős 460: proper-only nondivergence

**Lean 4.36 migration candidate, not a registered result.** The analytic input is Eric Li's June 2026 paper, [An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem](https://arxiv.org/abs/2606.17955), and its [MIT-licensed Lean formalization at 2fb556fbe1d9ed4ff30eaf6cf4924d641a63cbc7](https://github.com/ericlisg/erdos1210partial-lean/tree/2fb556fbe1d9ed4ff30eaf6cf4924d641a63cbc7). No analytic priority or source author endorsement is asserted.

## Mathematical statement and proof

Fix n. In translated coordinates m=n-a, the finite greedy set A consists of pairwise coprime elements of [1,n). Scan m from n-1 down to 1, adding each element coprime to the previously selected ones; in the database convention require coprimality with n as well. This is equivalent to scanning offsets upward from 1. The Boolean includeZero selects the convention. The predicate Greedy expresses both acceptance and pairwise admissibility, without involving the irrelevant tail a>=n. A finite scan exists for each n. The new `greedy_exists` proof candidate establishes nonvacuity by finite descending induction, independently of the analytic estimates. Formal uniqueness and direct infinite-sequence-to-finset transport remain separate audit targets.

Let R(n) be all m in [1,n) with no prime divisor <=n-m. Every m in R(n) is forced: if m<b<=n and a prime p divides both m and b, then p divides b-m, so p<=b-m<=n-m, a contradiction. This also handles the optional initial n. The translate 1 is always rough.

Write W(n,A) for the sum of 1/(n-m) over m in A, L(n)=W(n,R(n)), and M(n) for Li's maximum over all pairwise coprime translated sets. If R(n) is contained in A, then the proper-only contribution P(n,A)=W(n,A\R(n)) satisfies
0 <= P(n,A)=W(n,A)-L(n)<=M(n)-L(n).
Li proves both prefix sums of M and L equal exp(-gamma) N log(log N)+O(N). Subtracting shows the proper-only prefix sum is O(N), uniformly over all admissible families containing R(n). Consequently a single constant bounds the proper sum at arbitrarily large n, in both greedy conventions. Indeed a dyadic interval (m,2m] cannot have every P(n)>2C+1 if the prefix bound is C(2m).

This gives a negative answer to the proper-only subsidiary question, not the full truncated divergence question and not pointwise boundedness. The almost-all asymptotic for the full and rough-only sums is not included in this candidate. Prior-art checking for the exact corollary remains incomplete.

## Formal verification and submission gates

- Challenge imports Mathlib only; Solution imports the pinned analytic theorem dependency. Five theorem targets and six definition targets are listed for Comparator. The candidate Lean proof is authored without admissions, but has not yet passed CI.
- This separate branch ports the necessary analytic import graph to Lean/Mathlib 4.36.0 and pins PrimeNumberTheoremAnd to its exact matching release commit. Its candidate proofs, manifest and module visibility still require exact-head CI and independent Comparator replay. The source-version PR remains separate.
- No proof escapes or custom axioms are intended. Challenge's five deliberate statement holes are separate from Solution. Verify the exact transitive axioms rather than relying on the source README's claims.
- Record substantive formalization provenance and authorization accurately. The imported analytic development is Li's; the new bridge and corollary are developed here with AI assistance. If registry policy requires source maintainer approval, obtain it before submitting. No approval has been claimed.
- Submit only a verified public full commit SHA at https://submit.palomar-registry.org/ after these gates; retain the private status URL. Registration follows successful mechanical/editorial review and an explicit registration action.

Sources: [Erdős 460 and its discussion](https://www.erdosproblems.com/forum/thread/460), [Erdős 1210](https://www.erdosproblems.com/1210), [Li's paper](https://arxiv.org/abs/2606.17955), [our earlier #460 working note](https://erdos460paper.lovable.app/), [Palomar instructions](https://palomar-registry.org/how-to-submit).

## Port scope

Copied 35 analytic modules used by the observed source-version build, with public module interfaces. Adapted the finite-product comparison to Mathlib 4.36. Copied one Apache-2.0 upstream module with two elaboration fixes, to avoid rebuilding or modifying the entire external dependency. The source copies and license notices are committed; no generated proof or hidden build-time patch is required. No Lean 4.36 certification is asserted until the CI evidence passes.

## Elementary proper-only oscillation (Mathlib-only)

See [complete written argument and prior art](research/ElementaryProper.md). The Mathlib-only Lean source is a candidate for the limsup direction; the stronger elementary mean argument is not yet formalized. No Palomar registration or novelty claim. The analytic proper-only negative result above is the Lean 4.36 port landed from PR #2; the original Lean 4.32 candidate is retained in PR #1 for provenance.

## Further mathematical result

[Proper-only limiting law](research/ProperLimitingLaw.md): elementary written proof of weak convergence, convergence of means, positive-density high values and an exponential upper tail of the limiting distribution in both greedy conventions. The new uniform asymptotic L1 tail estimate holds even for arbitrary admissible families. This result is not yet formalized or independently reviewed.

## Zero-liminf frontier

[Residue suppression and conditional progression means](research/ZeroLiminf.md): written proof candidate of liminf zero in both conventions, with quantitative bound O((1+log log y)/log y) and positive lower density of arbitrarily small values. Two finite suppression lemmas have Lean candidates; full analytic formalization and independent review pending. No novelty or Palomar registration claimed.

[Elementary zero-liminf proof](research/ElementaryZeroLiminf.md): removes the uniform sieve and Mertens inputs by conditioning the limiting law and using smaller periodic prime products. Written proof only. The finite offset periodicity and high-value arithmetic progression now have Lean candidates; exact-head CI/audit required.

## No atom at zero

[Finite random-sieve second-moment reduction](research/NoAtomAtZero.md): written proof candidate of zero mass at zero and a direct finite-density small-value bound, using only finite CRT, elementary prime products, and a pair-correlation estimate. Deterministic witness and reservation lemmas have Lean candidates; second moment and density formalization remain outstanding. No novelty or registration claim.

## Exact-zero classification

[Deterministic prime-interval reduction](research/ExactZero.md): eventual strict positivity and exact finite zero lists using Nagura's classical interval theorem plus a small reproducible computation; the interval implication and abstract finite second-moment inequality are Mathlib-only Lean candidates. The full classification is not yet formalized.

## Prime reservation and full-sum obstruction

[Exact reservation reduction and local obstruction](research/PrimeReservationAndLocalObstruction.md): proper emptiness iff all primes below n are reserved; sharp minimum finite-prefix weights for the full question in both conventions; algebraic reduction of the second-moment pair count. Lean candidates, not yet exact-head verified.

## Independent sieve-counting library

`SieveCounts.lean` isolates exact one-offset and two-offset product-space cardinalities, the local pair-correlation factors, and a telescoping bound. Separate `Finite sieve count audit` CI checks it independently of the greedy proof. CRT transport, divisor expansion and global density remain unformalized; no verification claim before CI.

## Weighted random-sieve frontier

[Weighted rough-prefix divergence](research/RoughPrefixDivergence.md): written candidate of a shorter density-one divergence proof in both conventions, and almost-sure divergence of the profinite rough prefixes. This is weaker than Li's normal-order theorem for growing integer cutoffs; no novelty or pointwise claim. `SieveMoments.lean` isolates exact finite weighted moments with a separate audit. The analytic Comparator workflow is restored on this branch under `analytic.yml`, independently of the finite CI.

Verified baseline: [4.36 analytic comparator](https://github.com/Svyable/erdos-460/actions/runs/47710883213) (Lean, standard axioms, con-ron and nanoda); [25 finite theorem audit](https://github.com/Svyable/erdos-460/actions/runs/47713330474); [nine sieve count audit](https://github.com/Svyable/erdos-460/actions/runs/47713330516). These are prior exact revisions, not a claim that this new head passes.

## Stronger pointwise proper lower bound

[Large-prime reservation bound](research/ProperPointwiseLower.md): deterministic prime-to-translate injection and boundedly many reserved large primes give the written candidate `liminf (log n) P_b(n) >= log 2` in both conventions, improving the previous `1/(6 log n)` lower bound. Three finite Lean candidates; exact-head verification and PNT corollary formalization remain pending.

## Dense bounded-prefix obstruction

[Every finite congruence cylinder admits a bounded full greedy prefix configuration](research/DenseBoundedPrefixes.md): prescribe the remaining prime residues to be 1, then offset 1 blocks every difference with a large prime factor. The prefix is bounded by a finite Euler product independently of cutoff. Finite Lean candidates plus the weighted decreasing-block/pair-row estimates in `SieveMoments.lean`; no pointwise divergence or counterexample claim.
