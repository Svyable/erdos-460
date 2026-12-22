# Exact replay cost of a center-two rough trough (Erdős #460)

For integers H≥5 and n>H with every prime p≤H dividing n−2, the rough harmonic prefix through H is exactly 4/3. Define R_H(n) to sum 1/a over 1≤a≤H such that no prime ≤a divides n−a. The new theorem determines precisely which progressions through n can perpetuate this *truncated* trough:

```
(∃ N, ∀ k≥0 with n+Dk≥N, R_H(n+Dk)≤4/3)
    iff primorial(H−2) divides D, for D>0.
```

This is not merely a residue-preservation condition: the forward direction assumes only the eventual harmonic inequality, not that any prime residues or selected offsets are preserved.

## Book proof

If every prime through H−2 divides D, those primes divide n+Dk−2 for every k. Every a∈[4,H] has a prime divisor of a−2, at most H−2, so the translated a is not rough. Offset 2 is not rough either; offsets 1 and 3 are. This proves sufficiency and the exact mass 1+1/3.

Conversely suppose a prime p≤H−2 does not divide D. Multiply D by all positive integers ≤H not divisible by p, obtaining M with p∤M and every other prime q≤H dividing M. Shift upward by any sufficiently large multiple of pM first, retaining the center-two residues. Then shift by M (or by 2M for the p=3 exception). If p>2, p+2 is rough: for q≠p dividing its translate, the unchanged residue 2 implies q divides p, a contradiction. The chosen shift also keeps 3 rough (for p=3 choose the one of M and 2M that avoids residue zero). Thus 1,3,p+2 give mass >4/3 arbitrarily late. If p=2, the shift makes n odd and offset 2 rough; 1 and 2 give mass 3/2. Hence all such primes must divide D. Their product divides D by coprimality.

Concrete control: H=11, n=2312, prefix {1,3}. The minimum replay stride is 210, whereas stride 30 reaches n=2342 with prefix {1,3,9}.

## Lean endpoints

- ErdosGen.Depth460.missing_prime_breaks_trough: explicit arbitrarily late escape with a missing prime.
- ErdosGen.Depth460.primorial_replay_iff and minimum_replay_modulus: exact minimum for the logical witness.
- ErdosGen.Depth460.harmonic_prefix_replay and canonical_replay_iff: actual harmonic threshold, represented with an exact integer common denominator (the product 1⋯H), not a floating-point approximation.
- ErdosGen.Depth460.rough_selected: every rough offset is selected in both greedy conventions, by the sound prior owner certificate. This matches the positive truncated rough definition on the [FC source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/460.lean). No new Mathlib-to-FC import bridge is claimed here.

## Scope and next seam

This rules out cheap replication of a low rough mass through arithmetic progressions. Even prefix mass 4/3 may force a modulus containing *every* prime through H−2, rather than a small set of representative residues. It does not construct a bounded subsequence of the full rough sum, does not show that a low prefix persists beyond H, and settles neither (i) nor (iii). For pointwise divergence the next cut must use actual integer height across multiple scales, not a low-cost CRT replay of an isolated prefix.

Independent checks: 23,138 exact integer/rational controls, including both greedy conventions, each omitted prime at each H through 250, and several arbitrarily late shifts. Normal and -O agree. Lean 4.36 warning-fatal build and independent Trough460 replay, ten named standard-axiom audits; deliberately false concrete equality rejected. No priority claim.
