# Lean status for this review

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (from the repo's lake-manifest).
New files: `MeanLemmas.lean` (8 lemmas) and `Mean42.lean` (the 42N theorem and its pieces).
Audit file: `Mean42Audit.lean`. `lakefile.toml` gains `lean_lib`s `MeanLemmas` and `Mean42`.

**Status: CI-verified.** The workflow `.github/workflows/mean42.yml` ("Elementary 42N mean bound
audit") runs `lake build MeanLemmas Mean42` and checks all 16 `#print axioms` rows in
`Mean42Audit.lean`. It passed on branch `review/lamport-audit-pr3-v2` in runs 47716277354 (push)
and 47716281572 (pull_request), Dec 6 2026, 17:27 CST. There is no `sorry`, `admit`,
`native_decide` or custom axiom; every audited theorem depends only on
`[propext, Classical.choice, Quot.sound]`. The files were also compiled locally on base 4e482b4
and head 5cdef15.

`RoughVariance.lean` (Abel lemma and local factors for the almost-all note, `review/almost-all/`)
compiles locally. Its audit file is `RoughVarianceAudit.lean` (7 rows, standard axioms). CI for
it uses `.github/workflows/rough-variance.yml` when present; see the PR for its status.

Main statement (fidelity checked against Finite.lean definitions):
```lean
theorem Erdos460.Mean42.proper_mean_le_42 (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) :
    ∑ n ∈ Icc 1 N, properWeight n (A n) ≤ 42 * N
```
Corollaries: `greedy_proper_mean_le_42` (both conventions) and `exists_small_in_window`
(for every m ≥ 1 there is n ∈ (m, 2m] with properWeight ≤ 84).

Pieces: `minFac_injOn`, `dyadic_block_le_one`, `near_range_le`,
`totient_div_mul_harmonic_le_one` (finite Euler product via Mathlib's smooth-number Euler
product), `rough_count_le`, `half_le_harmonic_two_pow`, `primorial_two_pow_le`,
`level_constant_le`, `far_levels`, `far_total`, `far_per_n`, `near_fixed_m`, `tail_count`,
`level_sum_le`.

We also rebuilt the PR #3 head (4e482b4) locally: `lake build Oscillation` succeeds, and all 25
theorems in Audit.lean use only standard axioms. This matches CI run 47710891906.

Reproduce:
```
lake exe cache get && lake build Mean42 && lake env lean Mean42Audit.lean
```
