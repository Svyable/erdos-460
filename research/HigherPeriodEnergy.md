# Higher separated moments and complete prime/block packing — Erdős #460

## Scope and provenance

Pinned parent: #223 at 35b651c58708613c26a1b1f8d2ab0e22da10aa77.
The strict anchored acquisition ledger, Legal relation, owner divisor
tariff, and exact far-period arithmetic are imported. No proof status is
transferred from the separately written #170 analytic supply. This is
finite progress, not a proof of GreedyDivergence or a bounded-full-cost
subsequence. No literature-wide priority claim.

Compare #206/#209 (bounded degree per prime and target bucket), #210
(two-target codegree), #215 (primitive slopes), #224 (binomial fibre
compression), #217 (mixed prime/owner pruning) and #223 (quadratic
far-period energy). The new mechanism is arbitrary-order mutually
separated weighted tuples, a global split-resource Holder bridge and
complete iterative *packing* pruning within target blocks. Unlike
a degree condition, the packing condition forces distinct acquisition
periods, not just different targets or many incidences.

## 1. Exact finite statements (LEAN)

For a finite list F of rows, with nonnegative scaled integer weights w
and period k(r), let L=sum_F w. For integer T>=1 let M be any uniform
upper bound for the mass of {s in F: |k(s)-k(r)|<T} for each r in F.
Define F_h as the sum of products of the row weights over all ordered
h-tuples with pairwise period separation at least T. The Lean recursive
definition tupleEnergy first selects a row and recursively filters the
entire current candidate list by its far neighborhood. Thus every
subsequent row must satisfy all earlier constraints. F_0=1, F_1=L,
and F_2 is exactly #223's farEnergy.

Theorem tupleEnergy_power, for every natural h:

    (L-(h-1) M)_+^h <= F_h.                                  (1)

At h=0 both sides are 1 by the natural power convention. For h>=1 the
proof is induction. After choosing a row, at most M mass has been
discarded. The near cap on a sublist can only decrease. If
l+(h-1)M<=L, every first choice leaves at least l+(h-2)M, so the
inductive lower bound is l^(h-1) and the full sum is >= L*l^(h-1)>=l^h.
This is a finite deterministic inequality, not an independence model.

Theorems tupleEnergy_pos_pack and pack_of_excess extract an actual
list of h mutually far, positive-weight rows whenever F_h>0 or
L>(h-1)M. For one actual Legal prime label q, if j<J<q, the theorem
legal_pack_distinct_targets certifies that the primary primes of the
pack are distinct. The actual_pack_span theorem also gives, for all
rows in the pack having hit <=H<n and b=tau(q)<=H,

    b + (h-1) T q <= H.                                      (2)

It follows from injectivity of the period bins floor(k(r)/T) and the
actual progression. Distinctness is not inferred from a count of
overlapping owner columns. The bound (2) is intentionally a safe
one-period-weaker bound than the sharp sorted positive-period version.

## 2. Global exact Holder with split resources (LEAN)

The module proves discrete weighted Jensen for every integer h>=1 from
the elementary comonotone cross-product inequality. Clearing a common
positive denominator internally yields exact weighted_holder:

    x_i^h <= c_i^(h-1) e_i,   c_i>0
    => (sum_i x_i)^h <= (sum_i c_i)^(h-1) sum_i e_i.          (3)

This is proved directly in Nat (no rounding, real analytic import,
or postulated Holder lemma). For arbitrary complete graph keys i,
choose any legal assignment internally. Its mass sums exactly to D;
each assigned sub-fibre's near mass and tuple moment are bounded by
the corresponding FULL fibre's. By (1), (3),

    (D-(h-1) sum_i M_i)_+^h <= (sum_i c_i)^(h-1) sum_i e_i,  (4)

where F_h(i)<=c_i^(h-1)e_i. This is complete_tuple_moment.
For the actual prime/block graph, a key i=(q,B) has an edge exactly
when its q is Legal and the row belongs to its block B. Every original
legal edge must have a key in the inventory. Theorem
actual_bucket_tuple_bridge implements (4), with split_key_tariff
enforcing all of

    sum_{i: label i=q} c_i <= cap(q),
    tau(q) cap(q) <= A0 floor(log2 q),
    A0 <= b cost(b).

The actual owner list is duplicate-free and is the exact image of
the prime inventory. By the distinct-prime divisor bound at each
actual owner b,

    sum_i c_i <= floor(log2 n) sum_b cost(b).

Every b is proved positive and Fresh. Thus the global resource counts
each actual owner once, no matter how many labels or blocks it serves.
There is no assumption of an injective blocker or owner assignment.
The formal statement uses arbitrary finite natural keys; in the
application a unique key is used for every incident pair (q,B).

For real weights one may clear finite rational denominators and pass
to the limit (or use the displayed written real Holder proof). The
rational/real adapter is WRITTEN. Use full W=sum selected positive 1/b,
u_q=floor(log2 q)/tau(q), and split positive capacities
c_{q,B} with sum_B c_{q,B}<=u_q. Then

    (D-(h-1) M_bucket)_+^h
       <= (floor(log2 n) W)^(h-1) E_h^bucket,                (5)
    E_h^bucket = sum_{q,B} F_h(q,B)/c_{q,B}^(h-1).

One explicit split: B=log2 P for the dyadic target block (P,2P],
d=B-floor(log2 q)>=0 for legal separated labels and odd target p.
Take c_{q,B}=u_q/((d+1)(d+2)). The telescoping series over all d>=0
has sum 1, so every finite subinventory fits the original resource.
The h=2 result is a within-block weighted energy rather than #223's
cross-block energy. The extra reciprocal split factor is necessary;
this is a different sufficient analytic target, not a claimed smaller
numerical energy or a proved upper bound.

## 3. Uniform translated windows even WITHIN each dyadic block (WRITTEN)

Use the exact inventory and normalization of #170/#223:
X=log n, R=floor(X^(1/4)), J=floor((log X)^2), Z=X^A, A>=1 fixed,
duplicate-free rows p in (P,2P] with j<J, valid strict hits,
Z-rough n-a and Rq<p for every legal edge. The primary p is prime,
and the cofactor is positive. For each block take

    w_r = log P * log Z/(J p).

At a fixed q and period k, every row has the SAME actual hit a.
Within a block the distinct p divide n-a, so

    sum_{rows in (q,B,k)} w_r <= X log Z/(J P).

This is the per-block form of the parent divisor budget. In an
arbitrary interval of 2T-1 periods, the positive quotients
(n-a)/q=(n-tau(q))/q-k are Z-rough. For any squarefree wheel M with
all prime factors <=Z, at most (2T-1)phi(M)/M+M periods can occur,
independently of the center, including centers chosen after seeing
the full history. Therefore for each q

    sum_B max_center mass(q,B,center,T)
      <= X log Z/J * [(2T-1)phi(M)/M+M] * sum_{P>Rq/2} 1/P
      <= 4 X log Z/(J R q) * [(2T-1)phi(M)/M+M].

The last inequality is the geometric sum over dyadic P (first P
strictly greater than Rq/2). This is the new step: no multiplication
by the number of blocks, even with independent maximum windows
in every prime/block fibre.

Using the elementary bound sum_{q prime<=n} 1/q<=e log(1+X)
from #207, and summing the preceding inequality,

    M_bucket(T)/X
      <= 4e * log Z log(1+X)/J *
              [(2T-1)/R * phi(M)/M + M/R].                 (6)

For sufficiently large R choose y=floor(log R/(4 log log R)),
M=product of primes <=y; then M<=y^y<=R^(1/4), y<=Z and
phi(M)/M<=1/H_floor(y)=O(1/log log R).
Take T=floor(R sqrt(log log R)). The prefactor tends to 4e A.
Equation (6) yields

    M_bucket(T) = O_A(X/sqrt(log log R)) = o(X).             (7)

This holds at EVERY endpoint and for every permitted inventory.
No congruence on n is imposed; M counts residues in intervals.
The geometric summation, real logs, and limit remain WRITTEN.

## 4. Packed-core theorem (finite Lean, written asymptotic application)

Theorem maximal_budget_core: given complete finite keys and original
window caps, repeatedly remove the ENTIRE current fibre of any key
whose nonempty mass is at most K*M_i. Every key is charged at most
once, and the process terminates by finite induction on the remaining
key list. Total removed weight is <=K sum_i M_i. Cascades are allowed;
there is no one-pass assumption. The actual_packed_core theorem
preserves every original Legal edge on retained rows and ensures that
every surviving nonempty prime/block fibre contains K+1 separated
positive-weight rows with distinct primary primes (under J<q).

Choose K=floor((log log R)^(1/4)). This tends to infinity, while

    K M_bucket(T) = O_A(X/(log log R)^(1/4)) = o(X).

Thus after removing o(X) mass, EVERY nonempty retained prime/block
fibre contains K+1 actual distinct targets, with all pairwise
acquisition-period differences at least T. Their hit gaps are at
least T*q, and for a block hit envelope H=2JP, (2) forces
b+K*T*q<=H. In particular labels acquiring too close to the end
of their block cannot survive there.

This is not just a high count of incidences or cross-scale reuse.
The entire complete graph is preserved on retained rows. It can
be applied after #207's short-period pruning; that property survives
deletion. The older minimum degree >R is not automatically preserved
by a subsequent peel. No simultaneous extra degree guarantee is
claimed. Under the separate written #170 supply, the retained demand
is still Omega(X). The growing-K and analytic limit are written;
the uniform finite theorem is Lean.

## 5. Falsifiers and positive controls

- n106, rows (13,1),(11,2), q=7, periods 2 and 4. Pair energy is 2
  at unit weights and T=2, but triple energy is zero. The actual
  history and complete Legal labels are certified in the parent.
  Pair reuse cannot be substituted for higher separated reuse.
- n126, complete actual greedy history is certified. q=5 acquired
  at offset 1; targets 17,19,23 acquire at offsets 109,107,103.
  Rows (17,2),(19,1),(23,0) hit 41,31,11; cofactor 5 on all three,
  sole Legal label 5, target log2 bucket 4. Periods 8,6,2.
  At T=2 the ordered triple energy at unit weights is exactly 6;
  at T=3 it is zero. These are Lean theorems actual126_triple_legal
  and actual126_triple_energy. The exact replay supplies the full
  rough seed-free inventory check; the Lean fixture explicitly
  proves the listed legal rows, chronology and block membership.
- n25, computational actual q2 owner1, legal rows (7,1) and (11,0)
  in different target blocks. Giving each block all of u_2 would
  violate the one-label capacity. The split is not optional.
- Empty fibers, arbitrary key cascades, equality in integer cubic
  Holder, and multiple labels at one owner are checked.
  The new exact Python test uses an independent increasing-period
  DP times factorial, and explicit small tuple sums.

## 6. Exact remaining implication

For each fixed h>=2, on the SAME hypothetical unbounded endpoints
with W<=C, (5), (7), and the separate written #170 supply imply

    E_h^bucket(T) >>_{A,C,h} X.

A sufficient next result is E_h^bucket(T)=o_C(X) for ONE fixed h>=2
with the explicit split capacities above, on those same endpoints.
Every tuple in the moment is inside one dyadic target block; all
its targets are distinct (when J<q), and every shared q divides all
the row cofactors and all pairwise actual hit gaps. The inner common
label divisor is bounded by the minimum positive gap divided by T.
This gives a higher-order common-divisor estimate as a precise
analytic target. The weighted, chronological upper bound remains
OPEN. Neither the original weighted Hall deficit nor the new energy
upper bound follows from mere packing existence.

This finite work uses no assumed resolution of other branches. The
proof does not establish that any of the high-order upper bounds
holds, and supplies no full #460 resolution.

## 7. Reproduce

    bash research/check-higher-period-energy.sh

The script compiles the exact standalone dependency closure on pinned
Lean 4.36.0 with warnings fatal, audits every new public theorem and
all printed imported axioms, runs leanchecker when available and both
Python modes. No full Mathlib Lake build, external submission, registry
action, or merge.
