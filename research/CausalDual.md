# Exact finite dual certificates for Erdős 460

Parent 04ab4beaab1ca38af9f7a5b06e242f27ff1f0c0b
(the isolated causal pair-packing branch); live main at scan 4678682.
This is a finite reduction, not a solution of full divergence.

CausalDual.lean defines a certificate inductively from the original
nonnegativity, ineligibility, causal-cover and pair-packing inequalities.
The only combination operations are addition and nonnegative rational
scaling. Certificate.sound proves every such derivation is valid on
every feasible vector. In particular, no LP strong-duality principle,
analytic sieve, or probabilistic input is assumed.

For each accepted d, combine its cover inequality with the negative
coordinate inequalities of all earlier conflicting (hence rejected)
offsets. For each rejected eligible d, combine its pair-packing
inequality with the lower inequality for one actual earlier selected
blocker. Ineligible offsets have an atomic upper inequality. This
forward induction proves that the exact coordinate bounds admit
nonnegative-combination certificates. Summing with any nonnegative
costs yields exact_objective_certificate; anchored_exact_dual uses
the reciprocal costs of the actual arithmetic conflict graph.

This certifies existence of a finite conic derivation, not a
materialized coefficient table or an efficient algorithm for finding
it without the greedy selection. It upgrades the previous semantic
optimality theorem and uses pair inequalities rather than the full
prime-clique system of the written signed-prime construction in
research/ExactSignedPrimeDual.md.

Next unavoidable dependency: explicit n-dependent lower certificates
whose right sides tend to infinity, or a bounded subsequence of actual
strict greedy sums. Existence of an exact finite certificate does not
supply a growing lower bound. The primorial middle and all-input
divergence remain open.

Replay from repository root (Lean 4.36.0, no Mathlib build):
    tmp=$(mktemp -d)
    mkdir "$tmp/research"
    cp research/CausalPacking.lean research/CausalDual.lean "$tmp/research/"
    cd "$tmp"
    export LEAN_PATH="$tmp"
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o research/CausalPacking.olean research/CausalPacking.lean
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o research/CausalDual.olean research/CausalDual.lean
    leanchecker +leanprover/lean4:v4.36.0 -v research.CausalDual

Both compiles and fresh-process kernel replay passed. All six printed
axiom audits contain only propext, Classical.choice, Quot.sound.
No admissions, no external submission or merge.
