# Finite empirical transfer of signed covariance bounds

This isolated core-only Lean 4.36.0 module proves the finite transfer step in
[FullVarianceLogShells.md](../FullVarianceLogShells.md). Its formulas concern
actual weighted observations over finite lists of samples, with multiplicities.

For nonnegative weights w_i, reference marginals 0 <= q_i <= 1, reference joint
table Q_ij, and M samples, put X(x) = sum_i w_i I_i(x), mu = sum_i w_i q_i,
W = sum_i w_i. Suppose epsilon,r >= 0 and

- sum_ij w_i w_j (Q_ij - q_i q_j) <= D;
- sum_x I_i(x) >= M ((1-epsilon) q_i - r);
- sum_x I_i(x) I_j(x) <= M ((1+epsilon) Q_ij + r), for every pair including i=j.

Then the exported theorem
empirical_centered_second_moment_le_of_signed_reference proves

    sum_x (X(x)-mu)^2 <= M ((1+epsilon)D + 3 epsilon mu^2 + 3 r W^2).

The sharper theorem retains r(W^2+2 mu W), only needs q_i >= 0, and does not
require r >= 0. The result is division-free, so an empty sample list is allowed.
Divide by M when M>0 to obtain the empirical mean-square estimate.
The proof expands first and second moments of the actual sample data and proves
the exact signed-covariance identity; it does not assume the desired MSE bound.

## Scope and exact wall

This is a finite formal bridge. The signed reference budget and finite uniform
marginal/pair error estimates remain explicit hypotheses. Instantiating them
with closed-cutoff CRT probabilities and Li's finite beta-sieve theorem, then
formalizing the shell summation and proper tail, remains work. This module makes
no priority claim and does not resolve the pointwise Erdos #460 conjecture.
The existing written shell argument predates this module.

## Replay

From this directory, with elan installed:

    lean -DwarningAsError=true EmpiricalMomentTransfer.lean | tee axioms.log
    python3 check.py axioms.log
    python3 -O check.py axioms.log

CI pins Lean 4.36.0 and the checkout action. Nine exports receive transitive axiom
checks against propext, Classical.choice, and Quot.sound; proof escapes and
unexpected imports are rejected. The exact rational suite checks 504 finite
sample cases and six controls: independent equality, negative covariance,
positive covariance failure, missing marginal failure, omitted diagonal failure,
and empty lists. Python controls use explicit exceptions and remain active with
optimization enabled; the general theorem is checked by Lean's kernel.
