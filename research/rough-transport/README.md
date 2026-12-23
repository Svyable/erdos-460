# Same-endpoint rough-tail transport

This is an unconditional finite estimate, not a proof of 460(iii).
`roughTail_le_log_budget` charges each lost offset to a distinct
pair (shift, prime divisor of the shifted endpoint). The reciprocal
change for surviving offsets telescopes. `forcedWeight_bounded_backward`
states the result for the repository's own `ProblemSpec.forcedWeight`:
if the full rough sum is capped, the same cap plus the explicit toll
bounds all preceding tails in a window, simultaneously.

At cutoff ceil((log n)^3) the toll tends to zero for windows of length
floor((log n)^2). Thus a pointwise cap would imply clusters of low
tails, not just single low endpoints. A uniform exclusion of those
clusters, or a different route to divergence, is still missing.

For a local check, run `lake build ProblemSpec`, then
`lake env lean -DwarningAsError=true research/rough-transport/RoughTransport.lean`.
