# Finite signed covariance and empirical moment transfer

This directory records formal progress toward the logarithmic-shell variance
argument already written in ../FullVarianceLogShells.md. It does not claim a
new proof of that written argument, a pointwise resolution of Erdős #460, or
priority for the classical sieve inputs.

## Exact finite bridge

For a finite sample Ω, nonnegative weights w_i, reference marginals q_i in
[0,1], define μ=Σ_i w_i q_i, W=Σ_i w_i and X(x)=Σ_i w_i I_i(x).
Suppose reference joint moments Q_ij obey

    Σ_ij w_i w_j Q_ij <= μ² + D.

With ε,r >= 0, require BOTH

    E I_i >= (1-ε) q_i - r,
    E(I_i I_j) <= (1+ε) Q_ij + r    for every i,j, including i=j.

The finite target is

    E (X-μ)² <= (1+ε)D + 3εμ² + r(W²+2μW)
              <= (1+ε)D + 3εμ² + 3rW².

The intended arithmetic reference budget uses a nonnegative divisor
expansion C(h)=Σ_{d|h} c_d with Σ c_d/d=1. Its signed prefix is <=0 by
floor(H/d)<=H/d. Finite summation by parts preserves this sign for
nonnegative nonincreasing row weights.

The genuine prime-product identification, the actual empirical sieve
hypotheses, the shell summation and the pointwise fixed-power tail must each
be established separately. A theorem proving the finite implication does
not discharge these target-side assumptions.

## Current evidence

The first checkpoint contains exact-rational positive, boundary and
falsifier controls in replay.py. Lean declarations and their exact commit
audits will be recorded as they pass verification. No Lean verification is
claimed by this initial checkpoint.

Run:

    python3 research/signed-variance/replay.py
    python3 -O research/signed-variance/replay.py

Checks remain active with Python optimization enabled. They include actual
nested CRT marginal and joint counts, all contiguous harmonic blocks
through offset 13, the nonmonotone counterexample 29/36 > 17/36, repeated
modulus failure, independent/complementary/identical Bernoulli controls,
omitted first-moment failure and a translated incomplete-period sample.

## Provenance and exact wall

Existing written argument:
https://github.com/Svyable/erdos-460/blob/845af1dce4134112504e8f0458cb1a33a0131ea5/research/FullVarianceLogShells.md

Primary analytic donor:
https://arxiv.org/abs/2606.17955

The finite beta-sieve interface should be used at fixed shell exponents;
the asymptotic wrapper requiring β(N)->0 does not apply to every fixed
shell separately. This is an explicit instantiation obligation.

The full Erdős #460 conjecture still requires control at all sufficiently
large inputs. A variance or density-one theorem cannot remove that
exceptional-input obligation.
