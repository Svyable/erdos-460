# Pointwise rough divergence: shell-count interface

Use the actual `ProblemSpec.forcedWeight` and `ProblemSpec.RoughDiverges`.
For each endpoint n and shell 2^k ≤ d < 2^(k+1), let C(n,k) be the
number of rough offsets 0 < d < n in that shell. The Lean theorem
`count_sandwich` and regrouping `normalizedCount_eq_sum` give

    R(n) ≤ Σ_k C(n,k)/2^k ≤ 2R(n).

This holds at the same n and for incomplete shells. Consequently the
count criterion is equivalent to pointwise divergence, not just sufficient.
It also works along any subsequence. Both greedy conventions share the
same criterion (`roughDiverges_iff`).

For finite or analytic use, `shell_bracket` encloses C(n,k) between two
conventional fixed-cutoff counts: sift n−d by all primes ≤ 2^(k+1) for
the lower bound and by all primes ≤ 2^k for the upper bound. The final
lemma `roughDiverges_of_fixedShells` accepts any endpoint-dependent
selection of shells and composes a pointwise lower bound with part (iii).

**Remaining obligation.** Show that a growing *sum* of normalized
lower-shell counts is forced at every sufficiently large endpoint. A
testable sufficient estimate is a lower bound c/k on a set of shells
whose reciprocal index sum tends to infinity, uniformly in n. Do not
ask for it on every shell: primorial divisibility eliminates early shells.
An average over endpoints, or the fundamental lemma at a much smaller
sieve cutoff, does not supply this lower bound. The reverse inequality
also allows a bounded shell-count certificate on a genuine subsequence
to refute (iii). This module proves neither analytic assertion.

Replay: `lake build ProblemSpec`, then
`lake env lean -DwarningAsError=true research/RoughDyadicMass.lean`.
