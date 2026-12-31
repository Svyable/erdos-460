# Finite signed covariance: theorem, falsifier, exact wall

This change formalizes finite mechanisms for the logarithmic-shell argument
already written in [FullVarianceLogShells.md](../FullVarianceLogShells.md).
It makes no priority claim for that note, its analytic inputs, or the classical
finite identities. No new asymptotic bound or pointwise Erdős #460 resolution
is asserted.

## Shape first

A progression of positive multiples of d visits exactly floor(H/d) places in
1,...,H. A nonnegative mixture with mean at most one cannot create positive
prefix excess. A nonnegative decreasing weight preserves this sign.

For a symmetric covariance table, the full square is its diagonal plus twice
its upper triangle. Thus a signed bound for every complete tail row supplies
the reference variance budget. Expanding (X−mu)^2 then shows why an empirical
pair upper estimate must be accompanied by a marginal lower estimate.

## Exact rational apex theorem

The three modules in [empirical-transfer](../empirical-transfer) use one field
and one toolchain: rational arithmetic and Lean 4.36.0, with core Lean only.

- SignedKernelRat.lean: exact floor count, signed prefix, weighted finite Abel.
- EmpiricalMomentTransfer.lean: exact full-square decomposition and finite
  sample first, second and centered moments.
- KernelRowTransfer.lean: contiguous-tail adapter and the composed theorem
  empirical_centered_second_moment_le_of_divisorKernels.

For the complete interval of coordinates A+1,...,A+H, assume w_i>=0 and
0<=q_i<=1. Let Q be symmetric with Q_ii=q_i. For every coordinate a, give a
finite nonnegative divisor expansion

    K_a(h)=sum_{d divides h} c_(a,d),   d>0, c_(a,d)>=0,
    sum_d c_(a,d)/d <= 1,

and the exact reference factorization

    Q_(a,a+h)=q_a*q_(a+h)*K_a(h).

The sequence w_(a+h)*q_(a+h) must be nonnegative and nonincreasing over the
complete remaining tail. Sparse deletion does not inherit this condition.

For an actual finite sample list of length M, put

    X(x)=sum_i w_i I_i(x), mu=sum_i w_i q_i, W=sum_i w_i,
    B=sum_i w_i^2 q_i(1-q_i).

If epsilon,r>=0 and the actual data satisfy

    sum_x I_i(x) >= M ((1-epsilon)q_i-r),
    sum_x I_i(x)I_j(x) <= M ((1+epsilon)Q_ij+r),

for every pair INCLUDING i=j, the composed finite theorem gives

    sum_x (X(x)-mu)^2 <= M ((1+epsilon)B + 3epsilon mu^2 + 3r W^2).

The signed covariance budget B is derived by the proof. It is not an assumed
copy of the desired variance conclusion. The sample theorem permits repeated
samples and even an empty list because it is division-free.

## Supporting real local-factor constructor

The isolated [signed-kernel](../signed-kernel) project uses Lean 4.33.0 and
mathlib db584cd6d46c92f209a44c0f1c829460d327499d. It also constructs normalized
positive divisor expansions for

    u+v 1_(p divides h),
    u=1-1/(p-1)^2, v=p/(p-1)^2.

The product identification requires coprimality of p with existing moduli.
This real-valued constructor has its own audit. It is not imported by the
rational apex theorem; transferring its construction to the arithmetic target
requires an explicit compatible construction or cast proof.

## Falsifiers

- Nonmonotone arithmetic weights give variance 29/36 against diagonal 17/36.
- A mean-two constant kernel has positive prefix discrepancy.
- Repeated moduli invalidate the coprime local-factor multiplication rule.
- An asymmetric lower triangle defeats inference from upper rows.
- Pair upper bounds without marginal lower bounds can falsely center data.
- Omitting diagonal pairs permits an unsupported zero MSE bound.
- Coincident indicators defeat a diagonal-only budget without row cancellation.

These are checked where applicable by Lean declarations or by the exact
rational suites, whose scope is recorded separately.

## Verification

The core suite audits 9 kernel, 14 moment/row and 7 adapter exports. The real
suite audits 18 exports. Each audit rejects proof escapes and admits only
propext, Classical.choice and Quot.sound as transitive axioms.
Use the successful replay attached to the exact source SHA; an earlier
success does not certify later source.

The independent verifier in Svyable/formal-conjectures-proofs checks out an
explicit Svyable/erdos-460 commit, verifies its Git identity, and records the
source hashes, Lean versions and Mathlib pin. Its results certify the named
source modules. They are not a global build of this repository.

The deterministic replay in this directory checks 10,571 exact rational
conditions, including complete-period CRT counts through cutoff 13 and a
translated incomplete-period sample whose exact additive error is 2/123.
The empirical suite checks 792 finite tables and 7 named controls.
Both suites run normally and with Python optimization; checks remain active.

    python3 research/signed-variance/replay.py
    python3 -O research/signed-variance/replay.py

For Lean commands, see ../empirical-transfer/README.md and the scoped workflows.

## Exact remaining wall

1. Prove the displayed reference factorization for the actual closed-cutoff
   roughness indicators and construct their normalized rational divisor atoms.
2. Prove the uniform empirical marginal LOWER bounds and pair UPPER bounds
   for the same samples, including diagonal and endpoint cases.
3. Instantiate the finite beta-sieve API on each fixed-exponent shell. The
   asymptotic wrapper requiring beta(N)->0 cannot be applied unchanged to
   every fixed shell.
4. Formalize shell summation and proper-tail bounds with the same endpoints
   and quantitative errors.
5. Even a completed variance/density-one result leaves the weighted owner
   cover obstruction at exceptional bounded-cost endpoints of pointwise #460.

## Provenance and license

Earlier written argument:
https://github.com/Svyable/erdos-460/blob/845af1dce4134112504e8f0458cb1a33a0131ea5/research/FullVarianceLogShells.md

Primary analytic donor:
https://arxiv.org/abs/2606.17955

The new finite formalizations and replay code are original and use this
repository's MIT license. No analytic donor code is copied into these modules.
This work makes no Palomar submission.
