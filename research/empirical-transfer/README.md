# Finite signed kernels, covariance rows, and empirical transfer

Three flat Lean 4.36.0 modules use the same rational arithmetic and finite
recursive sums:

- SignedKernelRat.lean proves the exact divisor-prefix and finite Abel steps.
- EmpiricalMomentTransfer.lean expands the actual full ordered covariance
  matrix, including its diagonal, and proves the empirical moment transfer.
- KernelRowTransfer.lean identifies contiguous list tails with kernel rows.

For atoms (d,c) with d>0,c>=0 and sum c/d<=1, the prefix and monotone weighted
sums of K(h)-1 are nonpositive. For a symmetric reference table Q with
Q_ii=q_i, the exact square identity is

    covariance = diagonal budget + 2 * weighted upper triangle,
    diagonal budget = sum_i w_i^2 q_i(1-q_i).

Nonpositive complete tail rows and w_i>=0 therefore prove the full reference
budget, rather than assuming it. The adapter supplies these row signs from
the explicit factorization Q(a,a+h)=q_a*q_(a+h)*K_a(h), a normalized positive
divisor expansion, and nonnegative decreasing weights w_(a+h)*q_(a+h).

Given nonnegative w, q in [0,1], epsilon,r>=0, actual samples of length M,
and BOTH marginal lower bounds and pair upper bounds (including diagonals),

    sum_x I_i(x) >= M ((1-epsilon)q_i-r),
    sum_x I_i(x)I_j(x) <= M ((1+epsilon)Q_ij+r),

the final empirical interface proves

    sum_x (X(x)-mu)^2
      <= M ((1+epsilon) diagonalBudget + 3epsilon mu^2 + 3r W^2),

where X(x)=sum w_i I_i(x), mu=sum w_i q_i, W=sum w_i.

The three module proofs must all pass at the exact source commit before this
composition is certified. This checkpoint contains extended proof candidates;
the earlier nine-export transfer source was locally checked, but its status
does not certify the newly added row lemmas or adapter.

## Exact wall

Actual CRT joint-probability factorization is still an explicit input.
The analytic marginal/pair bounds, their uniform cutoffs, shell summation,
proper tail, and exceptional endpoints of pointwise Erdős #460 are not proved
by this finite package. The separate real-valued local-factor constructor in
../signed-kernel has its own pin and audit; no status is transferred between
it and this rational package.

The mathematical ingredients and earlier written shell argument are attributed
in ../signed-variance/README.md. No mathematical novelty or full resolution is
claimed for these finite formalizations.

## Replay

Use the exact pinned lean-toolchain. From this directory, with pipefail enabled:

    LEAN_PATH=. lean -DwarningAsError=true -o SignedKernelRat.olean SignedKernelRat.lean | tee kernel-axioms.log
    python3 audit_core.py SignedKernelRat.lean kernel-axioms.log
    LEAN_PATH=. lean -DwarningAsError=true -o EmpiricalMomentTransfer.olean EmpiricalMomentTransfer.lean | tee transfer-axioms.log
    python3 check.py transfer-axioms.log
    python3 -O check.py transfer-axioms.log
    LEAN_PATH=. lean -DwarningAsError=true KernelRowTransfer.lean | tee adapter-axioms.log
    python3 audit_kernel_rows.py adapter-axioms.log

The audits require the exact export inventories: 9 kernel, 14 transfer/row,
and 6 adapter declarations, with only propext, Classical.choice, and Quot.sound.
The Python suite checks 792 exact cases and seven controls. Its asymmetric
lower-triangle falsifier shows why symmetry is essential to row assembly.
