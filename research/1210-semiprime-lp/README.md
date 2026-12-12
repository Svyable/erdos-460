# Erdős #1210 — semiprime LP rounding

2026-12-12. Status: written unconditional proof of a restricted variant; novelty not established; arithmetic Lean candidate unbuilt at initial commit. This is not a solution of #1210 or #460. Existing repository MIT license applies to new original files. No external proof source is copied.

## Exact statement

For n >= 2 let U be any subset of {1,...,n-1} whose members other than 1 are prime powers or products of two distinct primes. I_n is the maximum of sum_{m in A} 1/(n-m) over pairwise coprime subsets A of U. F_n is the fractional relaxation with 0 <= x_m <= 1 and sum_{m:p|m} x_m <= 1 for each prime p. The unit 1, if present, contributes equally to both.

Uniformly in U,
    0 <= F_n - I_n <= pi(sqrt(n))/(4 sqrt(n)) = O(1/log n).

This is an additive, not relative, bound.

## Finite arithmetic lemma

Two distinct translates u,v in [n-D,n) sharing a positive integer factor p have 0 < |u-v| < D, so p < D. If a semiprime m=pq has another translate sharing p and another sharing q in the same window, both p,q <= D-1, so n-D <= pq <= (D-1)^2. Hence n <= D^2-D+1. This contradicts D^2 <= n for D>1. For D<=1 no distinct translates exist. In the graph with semiprimes as edges, every edge of the short window has an endpoint of degree one. Each nontrivial connected component is a star.

## Rounding proof

Compress singleton prime-power supports to their largest reciprocal weight; use a private leaf at the prime to encode each singleton. Semiprimes give unique edges between distinct primes. The packing constraints are precisely the degree constraints of fractional matching. Use the classical half-integrality of extreme points of the degree-constrained fractional matching polytope (integral matching edges and vertex-disjoint half-valued odd cycles). No blossom inequalities are included in F_n.

For each half-valued odd cycle, D is the maximum offset of its edges, all of which are squarefree semiprimes (private leaves cannot lie on a cycle). The arithmetic lemma forces D > sqrt(n). Remove an edge of minimum weight 1/D. The residual even-edge path splits into two alternating matchings; the larger weight is at least half of the residual total. The loss from rounding the cycle is at most 1/(2D) < 1/(2 sqrt(n)).

Every edge has a prime at most sqrt(n), since its product is < n. Every odd cycle thus contains at least two such primes (they cover all edges of a cycle of length at least three). Vertex disjointness gives at most pi(sqrt(n))/2 cycles. Round independently, retain integral edges and singleton units. Summing losses gives the claimed bound. The standard estimate pi(x)=O(x/log x) is only needed for the final asymptotic.

## Exact boundary and negative tests

* n=30, U={6,10,15}: weights 1/24,1/20,1/15. Integral optimum 1/15; fractional optimum 19/240 (half on every edge), gap 1/80. The stronger always-integral claim is false.
* n=16,D=10: 6,10,15 is a triangle, so a width-free star claim is false.
* n=37,D=6: 33,34,36, with 36=2^2*3^2, disprove extending the short-window star property to arbitrary radical-size-two translates. They do not refute an additive rounding bound for that larger class.
* check.py is a finite regression, not a proof of a universal theorem.

## Prior art and wall

Sources: https://www.erdosproblems.com/1210 ; Eric Li, https://arxiv.org/abs/2606.17955 ; existing radical compression https://erdosproblemaday.com/report/1210 ; existing Svyable acquisition deadlines https://github.com/Svyable/erdos-460/commit/1cbd3bcb614bb68dc04a3679491d49aef8913053 . Classical matching polytope half-integrality is a donor, not new. The radical compression and prime-spacing facts overlap known mechanisms; the proposed contribution is the uniform vanishing additive gap, not priority of these ingredients. Targeted search found no exact overlap but registry and literature coverage is incomplete.

The natural extension to arbitrary prime powers of two primes loses the star lemma (explicit witness above); arbitrary support size also loses graph half-integrality. Even a zero gap would not bound F_n by the unrestricted Erdős #1210 target. The next flip is a weighted cover or alternative rounding lemma for the higher-support residual.

## Certification

Lean 4.36.0 and mathlib pinned by parent repository. FiniteCore.lean targets only the arithmetic lemma, not the matching polytope theorem or the asymptotic. Run:
    lake env lean research/1210-semiprime-lp/FiniteCore.lean
    python3 research/1210-semiprime-lp/check.py
Inspect all three #print axioms outputs for only propext, Classical.choice, Quot.sound. No sorry/admit/custom axioms in candidate source. A successful build and exact-head CI still need to be observed, as does the full apex formalization. No Palomar submission or merge without Sven.
