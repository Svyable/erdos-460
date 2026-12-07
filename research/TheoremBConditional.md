# Theorem B (density-one divergence): conditional Lean skeleton

2026-12-07. Status: **Lean-compiled, conditional.** `DensityOne.lean` builds with Lean v4.36.0 and Mathlib v4.36.0. Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. This is **not** a proof of Theorem B and not a solution of Erdős 460. The density-one statement is already known (Li, arXiv:2606.17955). The written route is in `review/almost-all/ALMOST-ALL.md` on branch `review/lamport-audit-pr3-v2` (PR #7).

## What is proved

`Erdos460.DensityOne.theoremB_of_mean_var`: let `A n` be a greedy set (`Greedy b n (A n)`, either convention). Assume

- `hMean`: the mean of `R_D` over one period `D#` tends to infinity;
- `hVar`: the variances of `R_D` over one period are bounded uniformly in `D`.

Then for every real `T`, `#{n < N : weight n (A n) ≤ T} / N → 0`.

Here `R_D(n) = ∑_{1≤a≤D} 1[no prime p ≤ a divides n − a] / a` (`roughTrunc`). `weight n A` is the truncated #460 sum over the positive offsets `0 < a_i < n` (from `Finite.lean`).

Proved without hypotheses:

- the finite Chebyshev inequality over one period, and counting over complete periods (`lowCount_le_of_periodic`);
- the abstract transfer from periodic minorants to density zero (`density_zero_of_periodic_minorants`, step <1>5 <2>2 and <2>4 of the note);
- `R_D` has period `D#` (`roughTrunc_periodic`);
- `R_D(n) ≤ weight n A` for `n > D`, via forced rough offsets (`roughTrunc_le_weight`, step <1>5 <2>1, using `rough_forced`).

## What is still assumed (gap register)

| ID | Item | Status |
|---|---|---|
| B1 | `hMean`: CRT count `#{r < D# : R-indicator_a(r)=1} = D# · ∏_{p≤a}(1−1/p)`, so mean = `∑_{a≤D} V(a)/a`, plus the Mertens lower bound `V(a) ≫ 1/log a` and the divergence of `∑ 1/(a log a)` | hypothesis; not formalized |
| A1–A4 | `hVar`: Theorem A (two-point CRT law, divisor expansion, Abel bound, assembly) | hypothesis; only the Abel lemma and local identities are compiled (PR #7, `RoughVariance.lean`) |
| B2 | diagonal argument: density-zero low sets for every `T` give a density-one set with `S_b → ∞` | not formalized |
| B3 | rate in `N` | not obtained (see the note) |

No custom axioms, no registry or novelty claim.
