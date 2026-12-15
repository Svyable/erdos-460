# Same-endpoint weighted reuse: retire far labels, expose forced cuts

Status: WRITTEN mathematical reduction, candidate finite Lean declarations (new
source not compiled yet). Parent #170 at deb2c3e28072df1039362bb48830a32bca002c7f.
No #460 resolution, no novelty/registry claim. Analytic supply from parent §5
is still written and not inherited as a Lean theorem.

## A. Exact global far-label retirement

Keep exactly the parent §6 rows G(n,P), weights
w(p,j)=(u log Z/J)/p, X=log n, u=log P, H=2JP,
Z=X^A. All rows and owners are from the SAME strict anchored endpoint n.
No average over endpoints. Write b=tau(q)>0 for a legal label q of row
(p,j) and d=n mod p+jp. Then q divides d-b, so at most floor((H-b)/q)
distinct offsets in the block can use this label, with no +1 at b.
At a fixed offset d, the distinct target primes p in (P,2P] divide n-d,
and their product is ≤n. There are at most X/u such primes; j is unique
given (p,d). Consequently the total normalized incidence weight of q in
this block (whether or not chosen by an assignment) is bounded by

    (u log Z/J) * floor((H-b)/q) * (X/u)/P
      ≤ 2 X log Z / q.

This also follows using ceiling X/u, with a constant factor. There
are O(X) eligible dyadic blocks, hence the global incidence of any
actual positive blocker label q is O(X² log Z/q). No prime distribution
input is needed for this upper bound.

For any fixed b>0 the distinct legal labels owned at b divide n-b.
Since q>Z, there are at most X/log Z of them. For F>0, let the far
incidences be those with q≥F*b (label, not least prime). Then

    far-incidence mass at b ≤ O(X³/(F*b)),
    total far-incidence mass ≤ O(X³/F) W(n).

Thus on every bounded-W sequence, F=X² log X retires O_C(X/log X)=o(X)
of normalized demand, **globally across all blocks and all labels**,
even if a row has many legal labels or labels share an owner.
Discard any row having a far incidence: the mass of the union is at
most the incidence mass. Retained rows still have their actual legal
earlier blockers, all with q<F*b. This step does not replace actual
row edges with a relaxed allocation.

Sharper small-modulus lane, explicitly conditional on the parent's
written bound (1): summing its J slots and multiplying by u log Z/J
gives O(1/q) per block when q≤B(P). Summing across O(X) blocks gives
O(X/q) for this portion of q's incidence. With
F_small=X/sqrt(log X), the same product argument gives

    total small-modulus far mass
      ≤ O(X²/(F_small log Z)) W(n)
      = O_C(X/sqrt(log X)) = o(X).

Retire that union too. The residual support must therefore be charged
to actual owners with q < F_small b in the small-modulus portion, and
q < F b in the remaining portion. The large bound is elementary; the
small bound is conditional on §2 of #170. Neither proves the residual
weighted cover or rules out any bounded subsequence by itself.
The thresholds are sufficient, not claimed sharp.

## B. Exact weighted Hall obstruction (fractional relaxation)

At a fixed endpoint, aggregate legal labels by owner b, retaining all
owner choices N(r) of every row r. Let a_b=X/(sqrt(log X)*b). For
B a set of actual owners define F(B)=sum of weights of rows whose
entire legal owner neighborhood N(r) is contained in B, and
A(B)=sum of a_b for b in B. For every integral legal assignment, the
positive excess E is at least max_B [F(B)-A(B)]_+ because those rows
cannot leave B. No claim that the integral optimum equals that maximum.

For fractional assignment the equality does hold (ordinary capacitated
max-flow/min-cut): source->row cap w_r; row->legal owner cap larger than
total demand; owner->sink cap a_b. Maximum in-capacity flow leaves
unserved mass max_B [F(B)-A(B)]_+; remaining row fractions can be assigned
legally and counted as excess. Any fractional assignment with o(X)
excess is already enough to contradict D≫X on a bounded-cost sequence.
Integral rounding is not needed to establish divergence.

Caution: the all-owner cut is automatically violating under the
hypothetical bounded-cost sequence and the supply lower bound. Reporting
that cut is tautological, not a proof. Seek arithmetic constraints on an
inclusion-minimal violating cut B. Every b in B has marginal
F(B)-F(B minus {b}) ≥ a_b + F(B)-A(B) > a_b: removing b makes
the defect nonpositive. This marginal is mass of rows contained
in B and incident to b; overlapping marginals must not be counted as
independent rows. The finite Lean marginal_cut declaration proves the
scaled arithmetic. Full max-flow equality is written only.

## C. Remaining flip / falsifiers

New target after retirement: on the SAME endpoint, show that an
inclusion-minimal positive-defect owner cut in the residual graph is
impossible (or bound its aggregate defect by o(X)). Any proof using
small-modulus estimates must verify the parent written estimates;
the medium range B(P)<q<p/R still only has progression capacity.
A falsifier is a cut certificate with actual endpoint, exact legal
owner lists, rational row weights (or rigorously enclosing analytic
weights), and a defect exceeding the proposed cap. A finite cut is a
counterexample to a universal finite inequality, not to divergence.
Controls: equality of progression count at b+q,...,b+kq; no offset b;
two targets at one offset; two legal labels at one owner; strict anchor
zero excluded; perturb a shared owner into two independent owners.

## D. Certification

WeightedOwnerReuse.lean: actual_owner_gap, actual_owner_hit_card,
actual_owner_weighted_capacity, far_label_budget, aggregate_budget,
cut_load_budget, cut_obstruction, marginal_cut, shared_owner_control.
Core only; no asserted new axiom or unbounded theorem. New exact-head CI
required. Repro: bash research/check-weighted-owner-reuse.sh.
