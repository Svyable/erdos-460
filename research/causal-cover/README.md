# Causal prime-cover rigidity

**Existing written theorem moved into Lean; local strict replay passed.**
Exact-head CI remains a separate gate.
This formalizes the finite prefix-packing argument in
[ExactSignedPrimeDual.md, section 1](../ExactSignedPrimeDual.md), dated
2026-12-07. It is not a new mathematical mechanism, a proof of pointwise
divergence, or an estimate for the remaining #170 owner excess.

Base: #170 at deb2c3e28072df1039362bb48830a32bca002c7f.
Actual model: the unchanged AcquisitionFixedPoint.Greedy, anchored at zero,
strict offsets a<n. Module is core-only Lean 4.36.0. No Mathlib or analytic
hypothesis is imported. Parent source blob:
8f72fe48981c6466fd41659726ad9fea33f56ea1.

## Exact theorem

Fix a prefix 0<=a<D<=n, a nonnegative integer scale k, and integer weights
x_a>=0. For each row a require

    k <= x_a + sum_{b<a, gcd(n-a,n-b)>1} x_b.

For each prime p require

    sum_{a<D, p divides n-a} x_a <= k.

There is no coordinate cap. The formal theorem feasible_iff_unit_slack
classifies every feasible vector:

* If n-a>1, x_a=k exactly when a is selected by the actual greedy scan,
  and x_a=0 otherwise.
* At the unit n-a=1, only x_a>=k is required.
* No restriction is imposed outside the prefix.

The canonical scaled greedy indicator is feasible. Thus every
nonnegative integer cost vector has minimum exactly its cost on the
greedy indicator, including zero costs. Adding x_a<=k makes the vector
unique on the whole prefix. Without that cap it is already unique when
D<n, since the unit is then outside the prefix. Scale zero and empty
prefixes are included; the denominator interpretation requires k>0.

The Lean statements are over Nat. For rational nonnegative vectors and
rational costs, choosing positive common denominators gives the usual
fractional-LP exactness as an immediate written consequence. No Real or
Rat LP adapter is claimed to be formalized here.

## Proof mechanism and scope

Induct over the actual earlier rows. For a rejected row a, an earlier
selected b shares a prime. Its weight is already at least k, and the
prime packing inequality forces x_a=0. For a selected row, every
earlier conflicting column has consequently vanished; chronological
coverage forces x_a>=k. Any prime of its mark supplies the reverse
inequality. The unit has no such prime and is deliberately left as slack.

This certifies why the whole causal cover cannot gain by fractional
weights. It does not certify the restricted high-band demand relation
in #170: dropping any missing chronological row is a genuine relaxation.
It also does not provide a uniform analytic dual or make the cost grow.

## Falsifiers and controls

The kernel control packing_falsifier uses n=4 and x=(1,1,1,1):
coverage holds but prime 2 has mass 2, exceeding scale 1.
The kernel control zero_scale_unit_slack allows mass 7 on the unit
when k=0, so a silent unit cap would change the theorem.

The independent checker exhaustively enumerates small scaled vectors,
including half weights, uncapped unit mass, zero scale and empty prefixes.
It separately checks lower-selected / raise-rejected perturbation pairs.

At n=14, the unordered alternative {0,1,3,9,11,13} retains the anchor
and first positive selection, packs every prime and covers every row
if future owners are allowed. It misses the chronological demand at 5.
The actual scan is {0,1,3,5,9,13}; the cheaper relaxation saves 6/55.
This is a counterexample to discarding chronology, not to #460.

## Same-endpoint analytic wall

#170's normalized demand is written Omega(log n) at each endpoint.
To contradict a bounded full strict selected sum, its remaining actual
positive-owner incidence excess must be o(log n), or one must produce
an equally strong legal fractional allocation and prove its bound.
Nothing in this file proves that estimate, the written sieve inputs,
a density-to-pointwise transfer, or boundedness of any full tail.

The signed dual already supplies a written exact finite certificate;
this module certifies the primal rigidity underlying it. The backwards
dual construction, infinite asymptotics, and full conjecture remain
separate obligations. Existing #155/#171 quadratic reuse results are
not duplicated or treated as analytic certification.

## Reproduction and certification

    bash research/causal-cover/check.sh

The workflow checks the actual head SHA, compiles the unchanged parent
and this module with warnings fatal, requires exactly 14 named transitive
axiom reports (standard axioms only, with the zero-axiom form accepted),
rejects four malformed/unsafe audit controls, and runs the independent
checker normally and with python -O. Remote CI success is a separate
observed fact, not implied by committing the workflow.

Local replay resumed after workspace recovery. A fresh detached checkout of committed head
aab9430a099dea5e53c44bdf99126388b9294a8f compiled the unchanged parent
and all new declarations
with Lean 4.36.0, warnings fatal, exit 0. The complete replay script passed:
14 named standard-axiom reports, four negative audit controls, and Python
normal/-O checks of 49,142 finite vectors (255 feasible), 36 excess-unit
vectors and 12,595 perturbations. The checked Lean blob is
6cfa71e150c6612304502a8c02681c83619a8ea7; parent blob remains
8f72fe48981c6466fd41659726ad9fea33f56ea1. These are local exact-source
results, not an assertion of remote CI success or a full Lake build.

## Written refinement: fractional #170 allocation and weighted cuts

This subsection concerns different variables from the Lean primal
rigidity theorem. It is a classical finite flow reduction applied to
#170's actual legal relation; no asymptotic bound is supplied or certified.

At one fixed endpoint n set X=log n, and retain exactly #170's parameters,
blocks and good rows G(n,P). A row r=(P,p,j) keeps its identity even if
another row has the same integer offset d=n mod p+jp. Its weight is

    w_r = (u log Z/J)/p,  u=log P.

Let O be the actual positive selected owners at this SAME n. The edge
r~b exists only if b<d and some legal prime q of that row satisfies
tau(q)=b, q divides floor(n/p)-j and Z<q<p/R. It is the positive,
chronologically earlier, legal cofactor blocker relation of #170.
A row has at least one edge only after that premise has been established;
no arbitrary arithmetic owner or later blocker is substituted.

A legal fractional allocation consists of nonnegative real x_{r,b},
zero off these edges, satisfying sum_b x_{r,b}=w_r for EVERY row.
Put L_b=sum_r x_{r,b}, lambda=X/sqrt(log X) (X>1), and c_b=lambda/b.
Then exact finite conservation gives

    D(n) = sum_r w_r = sum_b L_b
         <= lambda*S_anch(n) + sum_b (L_b-c_b)_+.

Consequently, on every unbounded sequence with the FULL strict
S_anch(n)<=C, fractional excess o(X) is sufficient to contradict the
written #170 demand D(n)>>X. Integral one-blocker choices are unnecessary.
All lower/deep/fringe obligations and every analytic input of #170 remain
unchanged. This is a refinement of the sufficient missing implication,
not its proof and not a transfer from density-one endpoints.

There is an exact finite cut formulation. For A a subset of the rows,
let N(A) be its actual legal owner neighborhood and define

    delta = max_{A subset rows} [sum_{r in A} w_r - sum_{b in N(A)} c_b].

The empty set makes delta>=0. Classical max-flow/min-cut gives

    min_{legal fractional allocations} sum_b (L_b-c_b)_+ = delta.  (*)

For completeness, the lower bound is direct: all mass from A reaches
N(A), and total overload on N(A) is at least its incoming mass minus its
capacity. For the upper bound, use source-to-row capacities w_r,
row-to-legal-owner arcs of capacity D(n), and owner-to-sink capacities c_b.
Cuts give maximum throughput D(n)-delta. Allocate the residual row mass
to any legal owner; this adds at most delta total overload. Together with
the lower bound, equality follows. Finite real capacities are sufficient;
no rational rounding or single-owner assignment is needed.

This invokes the classical finite theorem of
[Ford and Fulkerson, Maximal Flow Through a Network (1956)](https://doi.org/10.4153/CJM-1956-045-5).
The reduction above and (*) are WRITTEN, not Lean-certified by this module.
The open arithmetic obligation is delta=o(X) on the same hypothesized
bounded-cost sequence. No all-subset estimate is proved here.

An abstract indivisibility control shows why retaining fractional
allocations matters: one row of weight 1 with two legal owners, each of
capacity 1/2, has delta=0. Splitting it equally has no excess, while every
single-owner allocation has excess 1/2. This is a two-edge finite network,
not a claimed realization at an Erdos endpoint.

Finally, primal rigidity above constrains a weight per OFFSET using ALL
chronological demand rows and prime packing. Here x_{r,b} is flow on a
RESTRICTED high-band row-owner relation, with owner tariff capacities.
The two formulations must not be identified and their certification
must not be transferred.
