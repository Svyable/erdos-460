# Proper-only progression theorem: separate Comparator profile

**Status:** Candidate independent replay profile. The original source proof
at [be22d165](https://github.com/Svyable/erdos-460/tree/be22d16538abc5aecb872e307036b93443da3d96)
passed the [Lean finite/oscillation build and axiom audit](https://github.com/Svyable/erdos-460/actions/runs/47722705348).
This profile must pass exact-head Comparator and independent kernels before
claiming its own verification. Not registered with Palomar.

## Mathematical scope

For each convention b and every real C, there is a positive integer M
such that whenever Q is a multiple of M with Q ≥ M, every greedy set at
n = Q + shift(b) has proper reciprocal weight > C. Here shift(false) = 0
and shift(true) = 2. The theorem is uniform in greedy realizations;
greedy_exists proves nonvacuity at each n. The proof chooses factorial
multiples and forces the translates Q-p for odd primes p below a finite
cutoff, then invokes Mathlib's prime reciprocal divergence theorem.
See [ElementaryProper](ElementaryProper.md), section 2.

This is stronger than just arbitrarily large values along a sequence,
but it does not prove the full truncated sum diverges at every input.
The proper mean, limiting distribution, and zero-liminf questions are
outside this Comparator configuration. In particular it does not claim
that the proposed explicit 42N bound has been verified by this profile.

## Provenance and intake

- Statements: ProgressionChallenge.lean, Mathlib-only imports, four theorem
  and seven definition targets; definitions and types copied from pinned
  Finite.lean and Oscillation.lean.
- Proof module: Oscillation, importing Finite and Mathlib's
  SumPrimeReciprocals. No analytic certificate module is imported by these
  proof files; the enclosing Lake project still declares that dependency.
- Prior art: [problem discussion](https://www.erdosproblems.com/forum/thread/460),
  [January 2026 note](https://www.ulam.ai/research/erdos-460-v2.pdf),
  [Li's average-order theorem](https://arxiv.org/abs/2606.17955),
  [Mathlib's prime reciprocal proof](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/SumPrimeReciprocals.lean).
  The rough-component estimates and classical prime divergence are not
  original here; the proper progression construction is a priority-review
  candidate. No exhaustive literature review or author endorsement.
- Use `comparator-progression.json` for replay; the ordinary
  `comparator.json` continues to target the analytically dependent result.
  The toolchain's checkers are registered only in a temporary config.
- Existing root metadata describes another scope and mixed provenance.
  Before submitting this profile, reconcile formalization.yaml with the
  exact four compared declarations, confirm license and submitter
  relationship, and check current registry policy. Do not submit on the
  strength of the old native build alone. Do not alter the open problem
  status in Formal Conjectures. No submission or authorization is implied.
