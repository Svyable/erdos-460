# Actual-owner Hall adapter — candidate status

**Status: committed source candidate, not a certified Lean result.** This branch is not counted with the checked label-concentration theorem in [PR201](https://github.com/Svyable/erdos-460/pull/201), commit 482690990d2ded5c8585ca4cd6f2e5ea7704cdf7.

## Exact intended finite statements

For a finite row-to-owner relation E, nonnegative integer row masses w and owner capacities c, let F(U) be the mass of every row whose entire legal neighborhood lies inside U. WeightedHall.lean states and supplies candidate proof terms for:

- a split allocation exists exactly when F(U) <= sum(c,U) for every U;
- a separate overflow sink of capacity e is sufficient exactly when F(U) <= sum(c,U)+e for every U;
- the least such e is max_U (F(U)-sum(c,U)), with natural subtraction.

Each row is cloned into individual mass units. This does not assign whole rows indivisibly. The separate sink accounts for unallocated units; converting that to complete-owner positive-part excess is not exported here.

ActualOwnerFlow.lean instantiates the relation with the original Legal n Z R tau row q, owner tau(q), and the full owner universe Fin n. Its complete-neighborhood lemma quantifies over ALL legal prime labels. The bound hit<n is explicit. A Ledger hypothesis certifies that each retained edge reaches a positive actual selected offset. No new residue representatives, deleted legal owners, asymptotic supply, or small-deficit bound are introduced.

## Build boundary

The intended pin remains Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The local 4.36 cache preparation did not complete. A separate isolated fallback using cached Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1 timed out after 120 seconds (exit 124) with no diagnostics or output olean. That attempt is NOT a source error diagnosis, a successful build, or a reason to change this branch's pin.

Fifteen named axiom audits are requested by check.sh, but no completed receipt is claimed. Remote exact-head Actions runs were queued at the last check. Do not label these candidate declarations certified before a successful run.

## Concurrent work and novelty

During the run, an independent concurrent branch, research/460-exact-weighted-hall-20261212 at 180992ae5839c86a9ff2069297abbdedafdec4a1, was found to cover the same classical cloning argument and a stronger complete-allocation dual. No novelty is claimed for weighted Hall, max-flow/min-cut, or the generic candidate here. The present adapter specifically preserves the actual same-endpoint Legal relation.

The checked new arithmetic progress from this round is LabelMultiplicity.lean on PR201. The remaining #460 implication is a pointwise bound on heavy repeated-label mass on the SAME endpoints with bounded full anchored reciprocal cost. Neither divergence nor a bounded full-cost subsequence has been established.
