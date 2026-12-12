# Exact complete-tail L² contraction — Erdős #460

Status: **finite unconditional theorem, Lean source in `PeriodVarianceTail.lean`**.
This is a stacked extension of `proof/period-variance-row-sign` (head `1f95c28`).
It is neither a pointwise proof of the anchored truncated #460 nor an original claim
about asymptotic variance; the existing period-sign theorem is the input.

## Exact statement

Fix `1 ≤ L ≤ D`. Write `D# = ∏_(p ≤ D, prime p) p` and

```
I_a(r) = 1  iff  p ∤ (r-a) for every prime p ≤ a
R_(L,D)(r) = Σ_(L<a≤D) I_a(r)/a.
```

The finite period variance satisfies

```
Var_(r mod D#) R_(L,D)(r)
    ≤ Σ_(L<a≤D) 1/a²
    ≤ 1/L - 1/D
    ≤ 1/L.
```

No limit, sieve asymptotic, independence assumption, arbitrary blocker assignment,
or hypothesis about the greedy history appears in this result. For `D=L`,
the variance and all three bounds are exactly zero.

## Lamport proof and exact Lean hypotheses

1. **Keep complete rows.** For `a ∈ (L,D]`, the later offsets retained
   in the interval `(L,D]` are exactly `a<b≤D`. In particular,
   `PeriodVariance.row_nonpos` from the parent branch applies unchanged.
   Lean: `row_tail_nonpos`.
2. **Expand period variance.** The CRT covariance expansion and symmetry
   (`periodVar_sum_eq`, `sum_sum_symm`, `Cv_symm`) express the variance
   as `Σ_a Cv(a,a) + 2 Σ_a Σ_(b>a) Cv(a,b)`. The complete rows
   have nonpositive total; each diagonal is at most `1/a²`
   (`Cv_diag_le`). Lean: `periodVar_tail_le_diagonal`.
3. **Telescope.** Mathlib's `sum_Ioc_inv_sq_le_sub` gives the sharp
   right-endpoint correction `Σ_(L<a≤D)1/a² ≤ 1/L-1/D` for `L>0`.
   Lean: `periodVar_tail_le_inv`.

The Lean output of `#print axioms` is checked separately against the
standard trio `propext`, `Classical.choice`, `Quot.sound`. Completion
status must be taken from the exact-head compiler/CI output, not assumed
from the presence of these declarations.

## Essential falsifier: a sparse set can have positive covariance

At `D=4` (period `4#=6`), direct exact residue enumeration gives

```
Cv(4,2,4) = +1/48,
Cv(4,2,3) + Cv(4,2,4) ≤ 0.
```

The singleton pair `{2,4}` is not a complete terminal interval.
The earlier negative partner `b=3` is load-bearing, so one cannot
transfer the row sign to an arbitrary sparse owner or blocker inventory.
The exact rational checker tests this positive falsifier in ordinary
and `python -O` modes as well as all `91` pairs `1≤L≤D≤13`.

## Why this does not resolve the main pointwise conjecture

The averaging period `D#` grows exponentially in `D`, so a bound
on the *fraction* of low-rough residues does not exclude a single
exceptional endpoint. In fact, for `r ≡0 mod D#`, every offset
`2≤a≤D` fails the rough condition: a prime divisor of `a`
also divides `r-a`. The short forced sum is then only the always
forced `a=1` term (not included when `L≥1`).
This says nothing about the deep contribution `D<a<n`.
It explicitly prohibits upgrading the L² theorem to pointwise
`S(n)→∞` without an additional same-endpoint argument.

## Highest-leverage next bridge

Use the exact L² tail contraction to understand which residue classes
are exceptional, **then prove a deterministic compensation statement
on their full greedy tails at the same endpoint n**.
That compensation must use arithmetic of actual offsets and
not an independent random residue, a prescribed finite blocker graph,
or a second endpoint. The current theorem alone does not supply it.

Replay:
```bash
python3 scripts/check_period_variance_tail.py
python3 -O scripts/check_period_variance_tail.py
lake build PeriodVariance
lake env lean -DwarningAsError=true PeriodVarianceTail.lean
```
