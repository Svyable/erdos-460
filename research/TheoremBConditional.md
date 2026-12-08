# Theorem B (density-one divergence): conditional Lean skeleton

2026-12-07. Status: **Lean-compiled, conditional (Mertens lower bound and Theorem A variance bound assumed).** `DensityOne.lean` builds with Lean v4.36.0 and Mathlib v4.36.0. Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. This is **not** a proof of Theorem B and not a solution of Erdős 460. The density-one statement is already known (Li, arXiv:2606.17955). The written route is in `review/almost-all/ALMOST-ALL.md` on branch `review/lamport-audit-pr3-v2` (PR #7).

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

## Gap B1 reduced to Mertens (2026-12-07)

Proved without hypotheses. `DensityOneMeanAudit.lean` prints axioms for these nine results; locally all are `[propext, Classical.choice, Quot.sound]`. CI builds them (`lake build DensityOne`) but `density-one.yml` still audits only the original nine in `DensityOneAudit.lean`; wiring in the new audit file is a pending workflow change.

- `card_roughOffset`: for `a ≤ D`, `#{r < D# : RoughOffset a r} = (D#/a#) · φ(a#)` (single-residue CRT count: the condition depends only on `r mod a#` and is coprimality of `a#` with a shift of `r − a`);
- `totient_primorial_div`: `φ(a#)/a# = ∏_{p ∣ a#} (1 − 1/p)`, and the prime factors of `a#` are the primes `≤ a`;
- `periodMean_roughTrunc`: `E R_D = ∑_{1≤a≤D} (φ(a#)/a#)/a` over one period `D#`;
- `tendsto_sum_inv_mul_log`: `∑ 1/(a log a)` diverges (Mathlib's Cauchy condensation test);
- `tendsto_periodMean_of_mertens`: `MertensLower → hMean`.

`MertensLower` says: there is `c > 0` with `c / log a ≤ φ(a#)/a#` for every `a ≥ 2`. It follows from Mertens' third theorem (`∏_{p≤x}(1−1/p) ~ e^{−γ}/log x`), which is not formalized here. `theoremB_of_mertens_var` is Theorem B with `hMean` replaced by `MertensLower`; `hVar` is still assumed.

## What is still assumed (gap register)

| ID | Item | Status |
|---|---|---|
| B1 | `hMean`: CRT count, mean formula, Mertens lower bound, divergence of `∑ 1/(a log a)` | **proved**; `MertensLower` is discharged in `DensityOneUnconditional.lean` from Tau Ceti's Mertens bound |
| A1–A4 | `hVar`: Theorem A (two-point CRT law, divisor expansion, Abel bound, assembly) | **proved** in `PeriodVariance.lean` (`periodVar_roughTrunc_le`, bound 2); see `research/PeriodVarianceRowSign.md` |
| B2 | diagonal argument: density-zero low sets for every `T` give a density-one set with `S_b → ∞` | not formalized |
| B3 | rate in `N` | not obtained (see the note) |

No custom axioms, no registry or novelty claim.


**Update (2026-12-07, branch `proof/period-variance-row-sign`).** Both hypotheses are now discharged in Lean: `Erdos460.PeriodVariance.theoremB` states Theorem B with no hypotheses (standard axioms only). Gaps B2 (diagonal argument) and B3 (rate) remain. This is still the known density-one result, not pointwise divergence.
