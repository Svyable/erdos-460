# Finite signed covariance and empirical moment transfer

This checkpoint formalizes two finite steps used by the logarithmic-shell
argument already written in [FullVarianceLogShells.md](../FullVarianceLogShells.md).
It makes no new-priority claim for that written argument. The full pointwise
Erdős #460 conjecture remains outside these modules.

## Geometry before terminology

A positive divisor progression visits at most H/d positions in a prefix of
length H. A nonnegative mixture of these progressions, normalized to average
one, therefore cannot create positive prefix excess. Finite summation by
parts preserves that sign under nonnegative decreasing weights. This is the
signed cancellation that would be destroyed by taking absolute covariances.

Separately, the square (X−mu)^2 has both a pair-count term and a first-moment
term. Controlling only the pair term cannot center the observations at mu.

## Exact finite statements

### Signed divisor kernel

[SignedKernel.lean](../signed-kernel/SignedKernel.lean) uses real coefficients.
For a finite list of atoms (d,c) with d>0 and c>=0, put

    K(h) = sum_{d divides h} c,       rho = sum c/d.

If rho<=1, then

    sum_{h=1}^H (K(h)−1) <= 0.

For every nonnegative nonincreasing w on 1,...,H,

    sum_{h=1}^H w(h)(K(h)−1) <= 0.

A constructor supplies normalized expansions for the local correlation
factor u+v 1_{p divides h}, with u=1−1/(p−1)^2 and v=p/(p−1)^2.
The identification with multiplication requires coprimality of p with
the existing atom moduli. This prerequisite is explicit and tested.

### Actual finite-sample moment transfer

[EmpiricalMomentTransfer.lean](../empirical-transfer/EmpiricalMomentTransfer.lean)
uses exact rational data and actual recursive sums. For a finite sample list
Omega of length M, nonnegative weights w_i, and 0<=q_i<=1, define

    mu = sum_i w_i q_i, W = sum_i w_i, X(x) = sum_i w_i I_i(x).

Suppose epsilon,r>=0 and

    sum_ij w_i w_j (Q_ij−q_i q_j) <= D,
    sum_x I_i(x) >= M ((1−epsilon)q_i−r),
    sum_x I_i(x)I_j(x) <= M ((1+epsilon)Q_ij+r),

where the last estimate includes every diagonal pair i=j. Then

    sum_x (X(x)−mu)^2
      <= M ((1+epsilon)D + 3 epsilon mu^2 + 3 r W^2).

The sharper exported theorem retains r(W^2+2 mu W).
The formula is division-free and includes empty samples. For M>0, dividing
by M gives the empirical mean-square estimate. No desired MSE conclusion
is assumed as an input.

## Verification and controls

The two Lean packages have explicit independent pins. The kernel package
uses Lean 4.33.0 and mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
The transfer package uses Lean 4.36.0 with only the core Lean import.
Their build statuses apply only to their own named declarations at the
tested source revision. They are not yet one importable end-to-end theorem.

Three scoped Actions workflows check the kernel module, the transfer module,
and the exact arithmetic controls. The Lean audits reject proof escapes and
check transitive axioms against propext, Classical.choice, and Quot.sound.
Consult the runs attached to the exact commit; a previous green revision
does not certify a new head.

The transfer source at f51214d424df6b307211462c3aa5f45c8127c47c passed a
local warning-as-error compile with nine standard-axiom reports.
The kernel source at 60f0cb976b5fb0ad8bc1e6ade871e414477bf74c awaits its
dedicated CI at the time this integration checkpoint is written.

Run the independent arithmetic replay:

    python3 research/signed-variance/replay.py
    python3 -O research/signed-variance/replay.py

Both modes passed 10,571 exact rational checks locally. These enumerate
actual nested CRT counts, signed prefixes and contiguous weighted blocks
through cutoff 13; they do not prove an unbounded theorem. The incomplete
period sample has exact additive moment error 2/123. The transfer package
also checks 504 exact tables and six named controls.

## Falsifiers

- Nonmonotone arithmetic weights: variance 29/36 exceeds the diagonal
  budget 17/36. Prefix monotonicity cannot be discarded.
- Repeating a modulus breaks the coprime local-factor product identity.
- A reference kernel of excess mean can have positive prefix sum.
- Coincident Bernoulli indicators defeat a diagonal-only covariance budget.
- Pair upper estimates without marginal lower estimates allow an incorrect
  reference centering and a false zero MSE bound.
- Omitting diagonal pairs permits an unsupported zero MSE bound.

## Exact remaining wall

1. Construct the full arithmetic prime-cutoff correlation data and prove
   the complete-period joint formula for the actual roughness indicators.
   The local product constructor supplies an induction step; it does not
   automatically prove this arithmetic identity.
2. Connect the real signed-kernel package and the rational finite-sample
   interface on one common field/toolchain and prove the full weighted
   covariance budget for the desired offset block.
3. Instantiate both empirical estimates from the finite beta-sieve API,
   uniformly including the diagonal. The wrapper requiring beta(N)->0
   cannot be used unchanged for every fixed-exponent shell.
4. Formalize shell summation and the proper-tail estimate for the same
   samples, with the stated quantitative error bounds.
5. Even a completed variance/density-one theorem does not control every
   exceptional endpoint required by the pointwise Erdős #460 statement.

## Provenance

Existing written argument (predates this formal work):
https://github.com/Svyable/erdos-460/blob/845af1dce4134112504e8f0458cb1a33a0131ea5/research/FullVarianceLogShells.md

Primary analytic donor:
https://arxiv.org/abs/2606.17955

Original finite formalizations and replay code in this change are under
the repository license. No analytic donor code is copied into these new
modules. This checkpoint creates no Palomar submission.
