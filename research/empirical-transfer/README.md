# Rational finite covariance pipeline

This standalone Lean 4.36.0 package uses actual finite rational sums.

- SignedKernelRat.lean proves divisor-prefix cancellation and its finite Abel
  consequence for nonnegative nonincreasing weights.
- EmpiricalMomentTransfer.lean proves the full ordered-square decomposition,
  derives the diagonal budget from symmetric nonpositive tail rows, and
  transfers actual marginal/pair estimates to the empirical centered moment.
- KernelRowTransfer.lean proves the contiguous-tail identities and composes
  both modules in empirical_centered_second_moment_le_of_divisorKernels.

The apex statement retains the actual joint-table factorization, symmetry,
diagonal, normalized positive divisor atoms, monotone row weights, and actual
empirical marginal/pair estimates as explicit hypotheses. It derives the
reference covariance bound; it does not assume the desired MSE conclusion.

For full formulas, falsifiers, provenance and the remaining arithmetic and
analytic obligations, see [the research note](../signed-variance/README.md).
This finite package does not prove a new asymptotic bound or pointwise #460.

## Reproduce the exact source

Use leanprover/lean4:v4.36.0. From this directory, enable pipefail and run:

    LEAN_PATH=. lean -DwarningAsError=true -o SignedKernelRat.olean SignedKernelRat.lean | tee kernel-axioms.log
    python3 audit_core.py SignedKernelRat.lean kernel-axioms.log
    LEAN_PATH=. lean -DwarningAsError=true -o EmpiricalMomentTransfer.olean EmpiricalMomentTransfer.lean | tee transfer-axioms.log
    python3 check.py transfer-axioms.log
    python3 -O check.py transfer-axioms.log
    LEAN_PATH=. lean -DwarningAsError=true KernelRowTransfer.lean | tee adapter-axioms.log
    python3 audit_kernel_rows.py adapter-axioms.log
    python3 -O audit_kernel_rows.py adapter-axioms.log

The exact inventories are 9 kernel, 14 moment/row and 7 adapter exports.
Audits reject proof escapes and allow only propext, Classical.choice and
Quot.sound as transitive axioms. The Python suite checks 792 exact cases
and seven controls in both normal and optimized mode. These finite checks
supplement the kernel proof; they do not replace it.

Verification belongs to the exact source SHA checked by the successful run.
The independent replay checks out this repository at that explicit SHA and
records the compiler and source hashes. Pending or failed runs certify no
new theorem, and earlier successes do not certify later changes.

MIT license, under the repository LICENSE.
