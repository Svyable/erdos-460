# The contribution of linked marks vanishes

The finite targets are ProblemSpec.RoughDiverges b and
ProblemSpec.FullDiverges b. Neither is proved here. This is a limit theorem
about the forest reduction in IntermediateLoss.lean.

Fix any pairwise coprime root set A in [1,n), any positive K and any
height H with n ≤ 2^H. Let U be any set of distinct marks in [1,n).
Each m in U outside A must have an earlier parent t in U or t=n and a
prime p dividing m and t with

    p ≥ K H(H+1) max(1,n−t).

Then W(U minus A) tends to zero as n grows, uniformly in all these choices.
This applies to the rough set and to both greedy conventions. No depth
bound is needed.

## Proof

Choose L ≥ 2 with 2^L ≤ H. For a parent at offset b > 0 put
D = L + floor(log₂ b). Each label is at least 2^D. Their product divides
the parent, so there are at most H/D distinct labels. Each label costs
at most (H+1)/p over its whole progression by quotient injectivity.
The total charge to this parent is at most 1/(bD). The endpoint costs
at most 1/L by the same argument.

For any admissible root set its total bill tends uniformly to zero.
Indeed take B = 2^u + 4 from the translated interval sieve exponent u.
For offsets in [B^j,B^(j+1)), at most 2^j roots have a prime factor at
most 2^j, by pairwise coprimality. The remaining marks lie in an interval
of length B^(j+1) and pass that sieve. Together there are O(B^j/j)
roots, uniformly in the endpoint for large j. Their bill is at most
C/(j(j+1)). The tail telescopes and the fixed prefix costs O(1/L).

Each nonroot parent pays at most 1/L times its own reciprocal weight.
Hence if E is the nonroot weight and F the root bill,

    E ≤ 1/L + F + E/L.

Absorb the last term and take L large. For every such fixed L,
n ≥ 2^(2^L) forces every permitted H to be at least 2^L.

## Consequence

The original forest criterion remains valid. Adding linked descendants
of admissible roots can improve the available mass by only o(1). A
pointwise proof must force mass on the roots themselves or use a
different class of edges. This gives no bounded subsequence of rough sums.

## Why the larger LocalLink class behaves differently (written)

The conclusion of forest_vanishing would be false with LocalLink
in place of Shared. This comparison uses the standard prime-counting
bounds in Mathlib.NumberTheory.Chebyshev (pi_ge_of_four_le and
eventually_primeCounting_le); the comparison is not Lean-certified here.

Let B be a sufficiently large integer, X = 2^B, and Q the primorial
through 16X. Take n = Q+1, H = 32X+1 and J = floor(B/128).
The elementary primorial bound Q ≤ 4^(16X) ensures n ≤ 2^H.
The prime count in (X,16X] is at least 5X/B eventually. Indeed the
lower bound at 16X is 16X/(B+4), and the upper bound at X is
3X/B eventually, taking ε=log 2 in the latter estimate.

Use the single root Q at offset one. For each of those primes p and
1 ≤ k ≤ 2^J take the child m = Q−kp. All are positive for large B
since Q contains at least three distinct primes exceeding X. They
are distinct since k < X and a different label p' > X cannot divide k.
Their ages d = 1+kp satisfy floor(d/p)=k. The shared prime p obeys

    2 H (J+1) ≤ BX ≤ floor(log₂ p) p.

Thus these are actual LocalLink children. They fail roughness and
are rejected by both scans because Q is forced. Their total mass is
at least (5X/B) J/(34X), using 1+kp ≤ 17Xk and summing the harmonic
series through 2^J in doubling blocks. This exceeds 1/2048 for B ≥ 256
in the stated large-B range.

The surviving constant is compatible with local_forest_bound. It
disproves uniform absolute vanishing for the enlarged edge class.
It supplies neither unbounded root mass nor a counterexample to
the original pointwise conjecture.
