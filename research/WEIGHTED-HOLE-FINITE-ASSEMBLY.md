# Weighted-hole escape: finite assembly

**Candidate Lean reduction; no closure of Erdős #460(i) or (iii).** The
written weighted-hole theorem and analytic proof are in draft #339. This
independent branch uses the already merged CumulativeEscape module and
formalizes the exact pointwise finite assembly, without importing #339.

Fix a positive rejected offset s in the anchored greedy sequence. Write
E(n,s,D) for the primes q ≤ D not dividing n−s, and H(n,s,D) for their
reciprocal sum. The target weighted-hole escape theorem says:

> Given s > 0 and B,C ≥ 0, there is D such that if n > D, s is rejected,
> and H(n,s,D) ≤ B, then selected proper reciprocal mass on (s,D] is > C.

The exact remaining Lean input is `BandSupply s B C ε`, where ε > 0.
This is a named proposition, not an axiom. The existing result
`CumulativeEscape.cumulative` uses a cardinality budget, not the weaker
reciprocal budget. This module certifies how to use a uniform per-hole
tariff to move from cardinality to reciprocal weight, provided the
analytic supply is proved. No analytic premise is suppressed in the
last declaration.

## Finite mechanism

For each fixed lower cutoff L, use the existing multiplier theorem to
select k equal to the product of small holes through L, with k ≤ K =
∏_{2≤r≤L} r. Choose a source prime p dividing n−s, with p > max(s,k),
and whose probe a = s+kp is within the cutoff D.

* If every prime divisor of n−a through a is p, the actual greedy rule
  forces a selected p-owner b ∈ (s,a]. The offset is proper. Different
  good sources have different owners, since a shared owner would force
  pq | b−s ≤ kp, contrary to q > k. The reciprocal tariff is
  Σ_good 1/p ≤ (k+1) gain.
* Any unwanted prime q ≤ a dividing n−a is a late hole: q does not
  divide k, since then q divides n−s, contrary to its multiplier mask;
  if q divided n−s, it would divide kp and hence equal p. It follows
  that q > L and q ∈ E(n,s,D).
* A weighted union bound charges all bad probes to these late-hole
  fibers. If each fiber has reciprocal mass ≤ W/q, its total bad
  mass is bounded by W(H(n,s,D)−H(n,s,L)).
* For a prime window (T,X], discarding nonpresent sources spends at
  most B if H(n,s,D) ≤ B. The resulting one-band theorem is exact:
  any prime window mass exceeding (K+1)C+B+Wε forces gain > C
  when the late-hole mass is ≤ ε and the tariff conditions hold.
* A bounded gain therefore forces a hole-mass increase > ε in each
  supplied successive band. Iterating finitely many times contradicts
  the global cap B.

## Written analytic supply (not Lean-certified here)

For fixed L, K, T, take X = floor(D/(K+1)) and T ≥ max(s,K,L).
For each bad hole q, the forbidden residue of p is nonzero mod q, and
a ≤ (K+1)p implies p ≥ q/(K+1). The contribution with p < 2q is
≤ 3(K+1)/q. On [2^j q,2^(j+1)q), j ≥ 1, classical
Brun--Titchmarsh bounds the reciprocal contribution by
8/(q(j+1)log 2). Thus take

    W = 3(K+1) + (8/log 2)(1 + log(log_2 D+1)).

The elementary lower bound Σ_{p≤X}1/p ≥ log log(X+1)−1 follows
from Euler's finite product and the harmonic lower bound. With ε=1/100
and fixed L,K,T, the available prime-window mass minus Wε tends to
infinity. Choose D(L) large enough to meet BandSupply; the finite
iteration then proves weighted-hole escape. Source: Montgomery and
Vaughan, "The large sieve," Mathematika 20 (1973), DOI
10.1112/S0025579300004708. An alternative elementary Selberg
upper-sieve argument is possible; neither analytic proof is formalized
by this branch.

## Exact status

- Scope: anchored convention, bounded gain on the **same** endpoint,
  same rejected centre, same cutoff. No conclusion from a fixed prefix
  or independently moving endpoints.
- The final result is conditional on the explicit analytic input
  BandSupply. It is not a proof of the unconditional weighted-hole
  theorem unless that input is supplied in Lean.
- The proof candidate is not locally compiled; the dedicated exact-head
  CI is the arbiter. It is to run a warning-fatal build, independent
  leanchecker, and ten named standard-axiom audits.
- Even the unconditional weighted-hole theorem would not close (i)/(iii):
  bounded selected mass could still coexist with divergent reciprocal
  mass of holes at every fixed rejected centre. The remaining target is
  the same-endpoint full/rough divergence, not merely growing holes.
- AI-assisted. No priority claim; no registry or upstream action.
