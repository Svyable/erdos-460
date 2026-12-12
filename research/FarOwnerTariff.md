# Far positive-owner retirement on the same endpoint

WRITTEN reduction + exact finite regression; Lean candidate, NOT a full solution.
Parent #170: deb2c3e28072df1039362bb48830a32bca002c7f.
Actual anchored strict ledger, W(n) sums ALL positive selected offsets below n.
No density averaging and no bounded-prefix substitution.

Let X=log n, Z=X^A (A>=1), J=floor((log X)^2), and take exactly
the complete dyadic blocks of #170 (u=log P>=4 X^(7/8), 2P<=n^(1/3)).
Write B(P)=exp(kappa u^3/X^2), H=2JP. For every actual earlier
positive blocker q of row (p,j), its owner b=tau(q) is selected,
0<b<d=n mod p+jp, and q divides d-b. Define normalized incidence
I_P(q)=(u log Z/J) sum_{rows in G(n,P) having blocker q} 1/p.
This is an upper bound on ANY assignment's mass through q, not
an assertion of distinct owners or a chosen artificial owner.

At a fixed b,q,P there are at most floor((H-b)/q) distinct hit
offsets. Each can have at most X/u target primes p in this block,
since their product divides n-d<n. The unique j is determined by
p,d. Thus I_P(q) <= 2 X log Z/q. This elementary estimate does
not need the sieve. Since there are O(X) blocks, sum_P I_P(q)
<< X^2 log Z/q.

At a fixed owner b the distinct prime labels q with q>Y have
sum log q <= log(n-b) <= X, so there are at most X/log Y of them.
For q>=F*b, summing over actual owners, never counting an owner
cost twice, gives
    sum_{q>Y, tau(q)>0, q>=F tau(q)} 1/q
      <= X W(n)/(F log Y).                         (T)
No averaging or smooth-anchor restriction enters T.

## New two-band retirement

1. SMALL MODULUS: q<=B(P). The written #170 sieve (1), summed
over at most J slots, gives I_P(q)<<1/q. For all such incidences
with q>=X*b, (T) with Y=Z and F=X gives total
    << X W(n)/log Z = o(X)
on any same-endpoint bounded-cost subsequence.

2. MIDDLE/LARGE MODULUS: q>B(P). Here log q >=64*kappa X^(5/8).
Take F=X^(3/2) and Y=exp(64*kappa X^(5/8)).
Use the elementary row bound above and (T), not the sieve:
    sum_{P,q>B(P), q>=X^(3/2)*b} I_P(q)
    << X^2 log Z * X W(n)/(X^(3/2)*64*kappa X^(5/8))
    << X^(7/8) log X W(n) = o(X).
All sums are over the same n. This includes repeated q across
blocks and multiple q at a single owner. Counting all allowed
incidences only overestimates the mass of a legal assignment.

Combined: remove rows having at least one such far-earlier legal
blocker. Their total normalized mass is o(X) under W(n)<=C.
If #170's written Omega(X) good-row supply is correct, the
remaining good rows still have Omega(X) mass, and EVERY legal
blocker q of a remaining row obeys
    b>q/X (small modulus) or b>q/X^(3/2) (middle modulus).
This is a genuine reduction of the weighted reuse gate, not
a proof of it. No transfer from prime-reciprocal excess or
a density-one claim; no assumption about full-tail behavior.

EXACT WALL: control the normalized load of these remaining
late/near owners, simultaneously across blocks, or produce
an actual bounded full-cost subsequence with Omega(X) load.
A failure of an individual tariff is not a falsifier of #460.
Do not reintroduce the retired far labels when testing assignments.

Comparison: #150/#165/#167 already cover backward packing or wheel
shadows; not claiming those as new. #170 retires far COMPARABLE
blockers per block; here the thresholds apply globally to all
its admissible sub-comparable labels, split at B(P). Novelty beyond
the checked drafts and independent review remain unverified.

Finite controls: 399 complete actual endpoint scans n=2..400,
factor vs gcd, 20,843 incidences, 7,808 q-block caps,
14,994 far-label checks and 25,536 weighted tariffs, normal and
optimized Python exit 0 in this session. These use integer base-2
log surrogates only for finite product/cardinality inequalities,
not the analytic supply or the exact asymptotic thresholds.
Lean file imports #170's SeedRetirement, and its new declarations
need exact-head CI. No merge, external claim, or registry click.
