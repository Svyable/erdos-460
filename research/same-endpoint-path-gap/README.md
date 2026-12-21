# A common dividend budget for blocker paths

`Erdos460.PathGapBudget.same_endpoint_bound` is a standalone arithmetic lemma, not a proof of Erdős #460. Increasing paths inside disjoint bands force a controlled count of short edges by telescoping. If the short edges across all bands have distinct prime owners and the actual translated divisibilities at the same endpoint, their owner product divides the single product of even translates of that endpoint. The hypotheses explicitly retain distinct ownership across bands. The remaining work is constructing the requisite paths and controlling external roots for the greedy process.

Pinned local check: Lean 4.36.0, warnings fatal, six declarations audited with only `propext` and `Quot.sound`, plus independent kernel replay.

## Repeated owners across bands

`GapReuse.lean` extends the single-gap lemma of #307. Fix n and a list of
edges (p,t) with p < t ≤ n and p dividing n − t. Require distinct targets
and pairwise coprimality for **unequal** owner values. A list G covers the
gaps if every t − p occurs in G. Put

    C = ∏ (n − g) over g in G,    P = ∏ p over all edges.

1. `reuse_cover_dvd` proves P divides C, counting p with multiplicity.
   No parity, minimum owner size, or limit on repetitions is needed.
   One copy of each occupied gap suffices.
2. `reuse_wheel_dvd` proves P gcd(W,C) divides C whenever W is coprime
   to each owner. A power of two works for odd owners.
3. `same_endpoint_reuse` applies this to all positive even gaps through 2H
   at once. With 2H < n the forest lower bound times gcd(W,C) is at most C.
   Taking W = 1 removes the wheel condition in substance.

For the proof, fix one gap g. Equal owners in this bucket force equal
targets, so all owners in the bucket are pairwise coprime. Each divides
n − g = p + (n − t), hence their product divides n − g. Multiply the
bucket divisibilities. No coprimality between bucket products is needed.
Finally the factor gcd(W,C) is coprime to the entire owner product.

At n = 14 the edges (3,5) and (3,11) give gaps 2 and 8. With just those
gaps C = 12 × 6 = 72. Taking W = 8 gives P gcd(W,C) = 9 × 8 = 72.
This is a sharp arithmetic example. It makes no claim about greedy selection.

Run `python3 check_reuse.py` in this directory for an independent exhaustive
check up to n = 18, including empty assignments, owner 2, and targets equal
to n. Each target may be absent or assigned one eligible prime owner.
The check covers 144,966 assignments, including 140,910 with repeated owners.

The remaining obstacle for #460 is to extract enough distinct targets and
short edges from the actual greedy process at the same endpoint and relate
their charge to reciprocal mass. These lemmas alone give no divergence result.
