# Erdős 460 — Svyable mechanism assembly (conditional, not a solution)

**Labels:** PURE Lean finite reduction + CONDITIONAL assembly.
WRITTEN-ONLY analytic input (`UpperDeepError`, PR #95 shape) and two OPEN
flip lemmas (`JointDivergence`, `TruncDivergence`) are named hypotheses in
Lean — not axioms, not proved. **Erdős 460 is not solved here.** No Palomar
submission.

## What is assembled (`research/SvyableMechanism.lean`, self-contained)

Sources merged into one namespace/notation: same-sequence lower+deep
concentration (PR #106), forced `T` + primorial kill / next-prime escape
(PR #101), deep-or-hole tradeoff (PR #107 core), upper deep-rough error
shape (PR #95, hypothesis only).

Main theorem `svyable_mechanism_assembly`: for any greedy family (both
conventions), parameters `F n ≥ 1`,
1. same `n`: `lower + deep ≤ weight` and `T(n) ≤ weight`;
2. `T(n) → ∞` alone ⇒ full divergence;
3. joint lower+deep divergence alone ⇒ full divergence;
4. modulo `UpperDeepError` (vanishing error above lower+deep),
   full divergence ⟺ joint divergence — flip lemma exact;
5. frequently-bounded weight bounds lower, deep, `T` at the *same*
   witnesses (no trade-off, separate sequences do not combine —
   certified counterexample).

Plus: owner injectivity/gap, deep-owner residue form, deep composite
mass empty above `√n/F`, exact primorial kill length, `T ≥ 1/q` escape
floor with `1/q → 0` (floor ≠ divergence).

## Exact remaining gap / flip lemma

Prove, for the PR #95 parameters
`L=ceil(exp(2(log n)^{2/3}(log log n)^{2/3}))`, `F=floor(log n)`,
`D=floor(sqrt(n-1))` (or any parameters with a formalized upper error):
`lowerWeight n (A n) (L n) + deepWeight n (L n) (F n) (D n) → ∞`,
equivalently no same-sequence bounded subsequence; or the stronger
`T(n) → ∞`. And formalize `UpperDeepError` for those parameters
(currently written-only: Suzuki exponential-sum estimate + two upper
sieves). Until both land, this is a conditional reduction only.

## Replay

```
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Nat.Prime.Basic Mathlib.Order.Filter.AtTopBot.Tendsto
lake env lean -DwarningAsError=true research/SvyableMechanism.lean
python3 research/check_svyable_mechanism.py
python3 -O research/check_svyable_mechanism.py
```
34 `#print axioms` rows, all ⊆ {propext, Classical.choice, Quot.sound};
zero sorry / native_decide / custom axioms. Checker: exact Fractions,
64 values of `n` × both conventions, positive/falsifier/boundary controls.
Finite checker data is not asymptotic evidence (scaled split `L≈n^{1/4}`
≠ PR #95 `L` at computable scales).
