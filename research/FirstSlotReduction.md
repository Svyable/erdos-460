# First-slot weighted owner graph at the same endpoint

**Status: WRITTEN conditional reduction.** The analytic inputs below are
the written, not Lean-certified, claims of PR170. This note does not
certify them, prove the weighted cover estimate, or transfer proof status
from a density theorem. The finite ledger, cofactor and owner identities
remain those of the strict anchored scan, with full positive-offset cost.

Pinned comparisons:

- PR170, AllEndpointSeedRetirement.md at
  d327350599674839c2bc544013d803aba396c6e7:
  https://github.com/Svyable/erdos-460/blob/d327350599674839c2bc544013d803aba396c6e7/research/AllEndpointSeedRetirement.md
- PR97, candidate-transition/README.md at
  5cdca730e9f1d04104b040d8ccf2a0539d477636:
  https://github.com/Svyable/erdos-460/blob/5cdca730e9f1d04104b040d8ccf2a0539d477636/research/candidate-transition/README.md
- PR108, PowerDelay.md at ddf3e297704b641e64fc9b1d5ebd403a0ceec072:
  https://github.com/Svyable/erdos-460/blob/ddf3e297704b641e64fc9b1d5ebd403a0ceec072/research/PowerDelay.md

PR97 explicitly treats 1<=J<=log^2 Y, and Section2b gives the
single-slot fraction uniformly in i,j,J. PR170 Section5 extends the
quotient discrepancy and individual-slot asymptotic to arbitrary n and
Z=X^A. Thus the first-slot input is not inferred from an average over j.
PR108 already uses a one-slot upper sieve at exact primorial endpoints;
the one-slot idea itself has no new-priority claim here.

## 1. Keep the original horizon and change only the demand graph

Let X=log n, A>=1 fixed, Z=X^A, J0=floor((log X)^2),
R=floor(X^(1/4)), F=ceil(X^5). Use the same complete dyadic prime blocks
(P,2P] with u=log P>=4X^(7/8), 2P<=n^(1/3), and retain
the ORIGINAL deadline H0=2J0P. Set

    d0(p)=n mod p,  c0(p)=floor(n/p).

Take only the j=0 rows from the original good-row conditions:
p does not divide n; tau(p)>H0; c0(p) is Z-rough and coprime to n;
there is no positive earlier blocker q>=p/R for this row. We may discard
the larger parent bad-prime set, which excludes a comparable blocker at
ANY of the original J0 slots. This only makes the proof more restrictive.

Every remaining row has a positive actual earlier owner b, with

    0 < b < d0(p) < p,   Z < q < p/R,   tau(q)=b.

The new normalized weight is

    w0(p) = u log Z / p.

This is J0 times the parent's weight on this particular row.
The first-slot graph is a subgraph of the parent's good-row graph,
but the weights are rescaled. Consequently a small-excess allocation for
the original graph does not automatically give a small-excess allocation
for this graph. The reduction is an alternative sufficient arithmetic
gate on the SAME endpoints and the SAME full cost.

## 2. Exact analytical inputs used

The following are sufficient; all constants and all little-o terms are
uniform over the stated complete blocks, at each fixed endpoint n.

(R0) For some c0>0 and all sufficiently large n,

    sum_{P<p<=2P, Pminus(floor(n/p))>Z} 1/p
        >= c0/(u log Z).

PR170's individual-slot asymptotic implies R0: the count is
(1+o(1)) N(P) V(Z), N(P)~P/u, V(Z)~exp(-gamma)/log Z,
and each reciprocal weight is at least1/(2P). No second moment,
concentration, or assertion that most primes have a good first slot is
required.

(I0) For each prime q, with B(P)=exp(kappa u^3/X^2), PR170 equation(1) at j=0 says

    sum_{P<p<=2P, q|c0(p), Pminus(c0(p))>Z} 1/p
        <= C_I/(q u log Z)       (Z<q<=B(P)).

(L0) Keep the parent's localized selected-weight bound and its resulting
bad-prime estimate at the ORIGINAL horizon H0:

    S_loc <= C_S X^2(log X)^2/u^4,

    B_bad <= (1+2J0K) 2J0 R K (1/F+S_loc),
    K=ceil(X/log(P/R)).

Equivalently, exactly as calculated in PR170,

    u B_bad << X^(17/4)(log X)^6/u^5
                   + X^(-11/4)(log X)^4/u.

No assertion here changes the allowed horizon in L0.

## 3. First-slot seed removal has no J0 loss

First remove p|n. Their reciprocal mass is at most X/(P u), so,
after multiplication by u log Z, this costs X log Z/P=o(1).

A remaining contaminated first slot has a prime q>Z dividing both c0(p)
and n. For Z<q<=B(P), I0 and the elementary divisor-product budget give

    seed_small <= C_I/(u log Z) * X/(Z log Z).

For q>B(P), use the actual first-slot height d0(p)<2P, even though
the late-target deadline is still H0. Such q divides d0(p). There are
at most floor(2P/q) positive candidate offsets, each with at most
K0=ceil(X/u) distinct target-prime labels, and each target has reciprocal
weight at most1/P. Thus each q costs at most2K0/q. Summing over q|n gives

    seed_large <= 2K0 X/(B(P) log B(P)).

Therefore the combined contamination, multiplied by u log Z, is

    O( X/(Z log Z) + X^2 log Z/(B(P) log B(P)) ) = o(1).

Here A>=1 gives X/(Z log Z)<=1/log X up to a fixed factor; and
B(P)>=exp(64 kappa X^(5/8)) makes the second term uniformly negligible.
The zero offset is not counted. There is no artificial anchor row and
no J0 factor in this first-slot calculation.

## 4. The original comparable-blocker bound is already small enough

The parent only states B_bad=o(1/u) in its main prose, which by itself
would NOT justify subtracting it from first-slot mass of order
1/(u log Z). Its explicit quantitative estimate is essential:

    u log Z * B_bad
      <<_A X^(17/4)(log X)^7/u^5
                      + X^(-11/4)(log X)^5/u
      = O_A(X^(-1/8)(log X)^7) + o(1)
      = o(1).

The last step uses u>=4X^(7/8). This controls BOTH early acquisition
and comparable positive blockers, with the original J0 and H0 unchanged.

All deletion errors are therefore o(1/(u log Z)). For sufficiently large
n they sum to at most c0/(2u log Z), leaving

    sum_{p in G0(n,P)} 1/p >= c0/(2u log Z).

Hence each complete block supplies at least c0/2 normalized demand.
The number of complete blocks is asymptotic to X/(3 log2), since the
lower log endpoint4X^(7/8) is o(X). Consequently

    D0(n)=sum_P sum_{p in G0(n,P)} u log Z/p >= c_* X

for some c_*>0, pointwise at every sufficiently large integer endpoint.
Nothing is averaged over n, and no bounded-cost subsequence is substituted.

## 5. The remaining owner gate, stated with the new weights

Use the complete actual earlier-owner neighborhood of each first-slot
row. Labels belonging to one selected offset share one owner capacity.
For any legal fractional allocation, let L_b be its total load across
ALL blocks, using weights w0. The sufficient open estimate remains

    sum_b (L_b - X/(sqrt(log X)*b))_+ = o(X)

on every hypothetical unbounded sequence with full anchored W(n)<=C.
Mass conservation and the full-cost budget would give

    D0(n) <= X W(n)/sqrt(log X) + o(X) = o(X),

contradicting D0(n)>=c_*X. No allocation satisfying this estimate has
been constructed.

The uniform one-maximum-per-owner donor in PR187 still has an o(X)
rounding allowance with these larger weights:
O_A(X^(3/4) log X). Fractional flow accounting alone already suffices,
so this observation is not an existence proof or a required rounding step.

## 6. What first-slot geometry gives, and what it does not

For any actual earlier owner b<d0(p) of a first-slot row, all common owner labels
divide BOTH n-b and c0(p). Since n-d0(p)=p c0(p), each such label also
divides d0(p)-b. Distinct primality therefore gives the exact bound

    product_{q owned at b, q|c0(p)} q | d0(p)-b,
    product(...) <= d0(p)-b < p.

This is stronger than a two-target determinant upper bound such as r^2.
Thus specializing PR184 to j=0 is not a new capacity breakthrough.
The problem has become a first-hit weighted graph with a sharp
single-row prime-product budget, but one q can still be reused by
arbitrarily many different p unless a further arithmetic argument
controls it. Shared owners can also carry different q for different p.

For longer windows, the same argument yields a product over the J
nonzero gaps |d(p,j)-b|. Their product is below max(b,Jp)^J when p
remains unacquired at b. This already dominates the coarse uniform
2J-1 determinant envelope of PR191/192. Exact determinant divisibility
is additional data, but its uniform power inequality alone does not
advance the weighted-cover estimate.

The useful change in this note is removal of the slot-profile dimension
while retaining Omega(log n) normalized demand at the same endpoints.
The analytical inputs remain written, and the arithmetic excess theorem
remains open. No new mathematical priority or full-resolution claim.
