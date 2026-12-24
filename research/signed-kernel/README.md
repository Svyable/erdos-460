# Signed divisor-kernel cancellation

This isolated finite proof package targets the exact signed cancellation used in the
rough-number covariance argument. It does not prove the full variance conjecture.

For a finite list of positive moduli d and nonnegative real coefficients c, define
K(h)=sum_{d|h} c and rho=sum c/d. If rho<=1, every positive prefix satisfies
sum_{1<=h<=H}(K(h)-1)<=0. Every nonnegative nonincreasing weight preserves this sign.

The source also constructs normalized expansions from local correlation factors
u=1-1/(p-1)^2 and v=p/(p-1)^2. The identification with multiplication by
u+v*1_{p|h} explicitly requires that p be coprime to the existing atom moduli.
A repeated-modulus counterexample checks that this hypothesis is essential.

## Scope

The finite exact count, signed Abel step, normalization constructor, boundary cases
and falsifiers are the proof targets in this package. The full prime-cutoff
product-space covariance identity, empirical interval sieve estimate, logarithmic
block decomposition and asymptotic variance theorem remain separate obligations.
No novelty or full-conjecture claim is made.

## Reproduction

Pinned Lean 4.33.0; mathlib commit db584cd6d46c92f209a44c0f1c829460d327499d.
This standalone pin does not certify the repository's separate Lean 4.36 project.

From this directory:

    lake exe cache get
    lake env lean -DwarningAsError=true SignedKernel.lean | tee axioms.log
    python3 audit.py

Use pipefail when piping Lean output. CI records the exact manifest and dependency
SHA. Verification applies only to the exact head whose logs complete successfully.
