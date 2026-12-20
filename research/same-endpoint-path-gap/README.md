# A common dividend budget for blocker paths

`Erdos460.PathGapBudget.same_endpoint_bound` is a standalone arithmetic lemma, not a proof of Erdős #460. Increasing paths inside disjoint bands force a controlled count of short edges by telescoping. If the short edges across all bands have distinct prime owners and the actual translated divisibilities at the same endpoint, their owner product divides the single product of even translates of that endpoint. The hypotheses explicitly retain distinct ownership across bands. The remaining work is constructing the requisite paths and controlling external roots for the greedy process.

Pinned local check: Lean 4.36.0, warnings fatal, six declarations audited with only `propext` and `Quot.sound`, plus independent kernel replay.
