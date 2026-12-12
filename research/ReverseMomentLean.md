# Kernel-checked reverse near-owner moment bridge

Base: 5e49ebc94b1d2090d96abfdc675b9054a62c99c9 (observed main).
This certifies the finite weighted inequality in the written
ReverseMomentBridge.md from branch research/global-cover-obstruction-dec11
(fd66f2b), without importing that branch or claiming its analytic input.

Each row is one positive owner offset a and a list of its distinct
qualifying near witness primes p>0, satisfying a <= K p.
Let W=sum_a 1/a, H=sum_a sum_p 1/p, and J=sum_a sum_{p != q} a/(pq)
(ordered distinct positions; primes counted once in the intended ledger).
The checked theorem near_pair_obligation states that W>0, W<=C,
0<=K, 0<=L<=H<=U imply

    L^2 <= C * (K*U + J).

The proof first checks weighted Cauchy-Schwarz by nonnegativity of
sum_a w_a (W*x_a-H)^2 with w_a=1/a and x_a=a*H_a. It then expands
the second moment into the exact diagonal and ordered off-diagonal
sum; every diagonal term a/p^2 <= K/p. No probabilistic input.
The representation is exact Rat arithmetic. The distinctness and
actual prime ownership of the input lists are external requirements
for applying it to the strict middle problem, not hidden premises
of the inequality itself. The empty near lists can be retained for
all owners, so owner weight need not change when restricting primes.

Next: given PR43's written lower bound H_total >= c log Y and the
prime harmonic upper bound U=O(log Y), choose K=o(log Y). If far
mass is below c log Y/2, take L=c log Y/2 and use the checked
inequality. Along a bounded-W sequence, J must be Omega(log^2 Y).
The missing analytic estimates are far mass o(log Y) and J=o(log^2 Y)
on actual strict primorial residues. Neither is proved. The sieve
input, asymptotic application, and conversion from Finite.Greedy
to the exact list ledger are not certified here. No full divergence
or bounded subsequence claim.

Replay (Lean 4.36.0, core only, no Mathlib build):
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/ReverseMoment.lean
Eight audited declarations, each with only propext, Classical.choice,
Quot.sound. No sorry, native_decide, or custom axiom.

Fresh-copy standalone compile and leanchecker replay both exited 0.
