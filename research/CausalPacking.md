# Exact causal pair-packing and robust fractional certificates

Base: 1110228 (main at branch creation). This finite module strengthens
the written LP exactness argument in research/ExactSignedPrimeDual.md:
one needs only pairwise conflict inequalities, not prime-clique packing.
It uses core Lean 4.36.0 and exact rational arithmetic.

For each eligible positive offset d<n, let earlier neighbors a<d
satisfy gcd(n-a,n-d)>1. Ineligible offsets have x_d=0. The constraints
are x_d>=0, x_d+sum_{a<d: conflict}x_a>=1 for each eligible d, and
x_a+x_d<=1 for each earlier conflict edge.

The greedy indicator is feasible. Strong induction forces every
rejected coordinate to be zero and every accepted coordinate to be
at least one, even if x is fractional. The greedy indicator is the
coordinatewise minimum feasible solution. Therefore the finite rational
harmonic objective attains its exact minimum there. This is a
specialization to the strict anchored offset rule, not a new analytic
sieve or a proof of divergence. The arithmetic graph is explicitly
defined by Nat.Coprime, and the anchor specialization is proved.

The robust extension allows cover slack u_d and packing slack v_ad.
If a nonnegative causal error envelope e satisfies
  e_d >= u_d + sum_{a<d: conflict}e_a at selected d,
  e_d >= e_a + v_ad for one actual selected blocker a at rejected,
  eligible d,
then every approximate feasible vector satisfies x_d>=1-e_d at
selected d and x_d<=e_d at rejected d. The exact weighted inequality
follows by summation. This is a sufficient error certificate, not a
claim that the envelope is small or that an efficient asymptotic
construction exists.

Next dependency: construct an explicit divergent lower certificate
for the pair-packing LP at n-dependent scales (or prove a bounded
primorial subsequence). Exactness removes any integrality-gap
question but does not give such a family. The robust inequality
does not by itself give a lower bound on the true optimum from an
approximate primal; it controls the approximate primal relative to
the true greedy cost.

Replay:
  lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/CausalPacking.lean

Seven audited theorem declarations; only standard axioms propext,
Classical.choice, Quot.sound. No Mathlib build or external submission.

Fresh-copy standalone compile and leanchecker replay both exited 0.
