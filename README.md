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
