# Real fractional owner accounting

This module supplies a real-valued adapter for the same strict anchored acquisition
ledger used by #170, #184 and #191. It formalizes finite accounting. It does not
prove an asymptotic supply estimate, a small-excess allocation, or divergence.

## Exact scope

The owner inventory is the set of distinct entries of the existing `costSupport`.
At an actual ledger its membership is exactly
`b < n ∧ 0 < b ∧ Fresh n tau b`. The unit mark is included, zero is excluded,
and no owner is duplicated merely because it acquired several prime labels.
`fullCost_eq_greedy` identifies this inventory with the full actual greedy support.

For real row demands w and nonnegative real allocations f(i,b), require each
row's full demand to be conserved over that inventory. Load is the sum of
allocations arriving at an owner. For every row set T whose entire legal owner
neighborhood lies in U, prove

    max(0, demand(T) - capacity(U)) <= total positive owner excess.

The actual legal relation includes a prime q owned at b, dividing n-d, with
0 < b < d. Seed-free delayed occurrences have such a legal owner by the
existing chronological predecessor theorem. Completeness concerns all legal
owners of a row; choosing only a convenient blocker does not establish it.

For capacities K/b, their sum is exactly K times the full cost W(n), hence

    total demand <= K W(n) + total positive excess,
    W(n) >= (D-E)/K       when K>0, demand>=D and excess<=E.

All variables here are real. In particular the theorem can accept the logarithmic
weights and capacities from #170 directly. No common integer denominator and no
integral assignment or rounding premise is required. The direct real cost is
proved equal to the cast of the existing Rat-valued `ledgerCost`; the filtered
range is duplicate-free. The original rational bounded-subsequence witness
therefore gives `fullCost n tau < C` at exactly the same n and tau.

The same-endpoint obstruction retains n and tau unchanged in every hypothesis.
With K=X/sqrt(log X), D>=cX, E=o(X) it would give
W(n)>=(c-o(1))*sqrt(log X). This asymptotic substitution is a written consequence.
Constructing the small-excess actual allocation remains the substantive open
arithmetic task. The universal accounting does not make that hypothesis true.

## Verification and provenance

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the unchanged `research/AcquisitionFixedPoint.lean` and then
`research/real-owner-flow/RealOwnerFlow.lean`. The dedicated workflow checks
the exact branch head, warnings as errors, two fresh proof processes, all twelve
named transitive axiom reports, and only propext/Classical.choice/Quot.sound.
Local verification passed on the exact source blob recorded in `VERIFICATION.md`:
two fresh Lean runs, all twelve named reports standard-only, and normal/optimized
Python controls. The separate hosted exact-head workflow is still required;
a local source receipt is not a green remote CI claim.

Independent exact-rational controls use direct gcd greedy histories, conserved
fractional allocations, complete cuts, full costs, an empty boundary, and the
actual n=397 omitted-owner falsifier. They validate definitions and signs, not
the analytic hypotheses. Both normal and optimized Python are required.

This is a formalization of elementary finite fractional accounting, not a
novel max-flow theorem or a claim that #460 has been solved. The max-flow/min-cut
existence direction is not asserted. No outside proof code was copied.

An independent exact-rational JavaScript replay passed 149 complete endpoints,
4,226 rows, 1,336 genuinely split rows and 5,510 complete cuts. At n=397 the
row d=12 has actual owners 1 and 2; discarding owner 2 can falsely create a
half-unit deficit while true total excess is zero. This checks the need for
the complete-neighborhood hypothesis, not the logarithmic supply/excess input.
