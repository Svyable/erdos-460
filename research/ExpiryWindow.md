# Moving rough marks to the same endpoint

Let 1 ≤ H ≤ n ≤ 2^H. Choose **any** set of distinct positive marks m.
For each m separately choose a time t in [n−H,n] with t−m ≥ H
and every prime factor of m greater than t−m. The unit qualifies.
Write R(n) for the rough sum at n.

The theorem `adaptive` gives

    ∑ 1/(t(m)−m) ≤ R(n) + 4.

The same upper bound holds with R(n) replaced by the weight surviving
the earlier-collision filter in either greedy convention (`rough_kept`).
This compares original weights at different times with one final endpoint.

## Proof

* Aging costs at most one in total. Put i = n−m−H and f(i) = 1/(H+i).
  The original weight is at most f(max(0,i−H)). Subtract f(i) and
  sum over all indices. The shift leaves at most H copies of 1/H.
* An expired mark has a prime p dividing m with H < p ≤ n−m < p+H.
  Thus p divides m+p in (n−H,n]. Two marks cannot use the same p,
  because this interval contains at most one multiple of p. The final
  weight lost is at most 1/p per such prime.
* For H < p ≤ H², the sets of positive multiples up to H² are disjoint.
  Each has size at least H²/(2p), so these primes cost at most two.
* All larger labels together divide the product of the last H endpoints,
  at most n^H ≤ 2^(H²). Thus there are at most H² of them, costing at most one.

Consequently, adding every eligible old mark to the current rough set,
with final denominators, costs at most three (`pool_le`). The resulting
sum diverges pointwise for optimally chosen windows if and only if the
rough sum does (`rough_iff`).

## Why height matters

Fix any H ≥ 1. Take n a sufficiently large factorial. Every prime p > H
through the factorial parameter gives a mark n−p rough at time n−1,
since any smaller prime divisor would divide p. Each expires at n.
Their final weights sum to an arbitrarily large amount by divergence
of the prime reciprocal series (`unbounded_loss`). This does not assert
that the numerical cutoff 2^H is optimal.

## Remaining question

One needs unbounded weight from distinct marks at every large n.
Pooling gives no credit for repeated visits. In fact, for d=n−m ≥ H,
the earliest eligible time is max(n−H,m+H), so the entire eligibility
test reduces to having no prime factor at most max(d−H,H).
This is still a lower-bound problem. Neither (iii) nor (i) is settled here.
