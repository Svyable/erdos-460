# Far-owner retirement on the same endpoint — December 12, 2026

## Status and scope

Written analytic reduction on the actual strict anchored acquisition ledger.
The original small-modulus estimate and high-block supply remain written
inputs from [PR #170](https://github.com/Svyable/erdos-460/pull/170), pinned at
deb2c3e28072df1039362bb48830a32bca002c7f. The stronger middle estimate below
uses the classical interval upper Selberg sieve. None of those analytic
inputs is asserted to be a Lean theorem here.

The finite Lean dependency chain now includes actual owner binary budgets,
weighted resource tariffs, preserved quotient roughness, and the exact
quotient interval. Certification is tied to the exact commit and run linked
in [PR #181](https://github.com/Svyable/erdos-460/pull/181); parent or
previous-head success is not transferred. Full #460 remains open.

## Exact reduction

Use the parent's X=log n, fixed A>=1, Z=X^A,
J=floor((log X)^2), R=floor(X^(1/4)), dyadic target blocks (P,2P],
u=log P>=4X^(7/8), 2P<=n^(1/3), H=2JP, and
B(P)=exp(kappa*u^3/X^2). Let G(n,P) be the parent's genuine late,
seed-free, rough-cofactor rows with every legal blocker q<p/R.

An actual legal incidence is (P,p,j,q), with positive owner b=tau(q)<d(p,j).
Its normalized weight is u log Z/(J p). Count every legal incidence,
including repeated q across rows and several prime labels at one owner.
Let W(n) be the full strict positive selected reciprocal sum, through n-1.

Set
  T_s = X sqrt(log X),
  T_m = X^(5/3) sqrt(log X).

Retire a row if it has any legal edge satisfying either condition:
  small:  q<=B(P) and q log q >= T_s b;
  middle: q>B(P) and q(log q)^(2/3) >= T_m b.

Then, subject to the named written analytic inputs,
  D_removed(n) <<_(A,kappa) X W(n)/sqrt(log X).

On every unbounded sequence of the SAME endpoints with W(n)<=C, this is
o(X). If the parent's high-block supply holds, the surviving demand is
still >>X, and every legal blocker of every surviving row satisfies the
reverse strict inequality in its class. No sublinear bound for that
residual cover or its tariff excess is proved.

The middle threshold is smaller by a factor log Z than the first version
of this branch. The improvement retains roughness after division by q.

## Small-modulus proof

The parent's estimate (1), summed over j<J and normalized, gives
O(1/q) per (P,q). There are O(X) target blocks.

For one actual positive owner b, the product of its DISTINCT prime labels
divides n-b; hence their logarithms sum to at most log(n-b)<=X.
A retired small label satisfies 1/q<=log q/(T_s b). Thus the full
small-edge mass is at most
  O(X^2 W/T_s) = O(X W/sqrt(log X)).
Every prime and owner multiplicity has been retained.

## Middle-modulus improvement: preserve quotient roughness

Fix P and an actual legal label q at owner b. Put T=ceil(H/q).
Because q<p/R<=2P/R, we have H/q>J R.

Distinct later q-hits have d=b+kq, k>=1. Their exact positive quotients
m=(n-d)/q lie in one consecutive integer interval of length at most T.
For a qualifying row,
  n-d=p*c,  p>Z,  c is Z-rough,  q divides c.
Therefore m is Z-rough. The module QuotientRoughness.lean transports these
hypotheses and proves injectivity on the actual divisibility fiber.
The target prime p is above Z for all sufficiently large n in the chosen
target blocks; this condition is explicit in the finite theorem.

The interval upper Selberg estimate states, uniformly in interval location,
  #{Z-rough m in an interval of length <=T} <= T/log z + z^2
for each integer 2<=z<=Z. Take z=floor(min(Z,T^(1/4))).
For fixed A and sufficiently large n,
  log z >>_A log Z,  z^2<=sqrt T=o(T/log Z),
because T>J R>>X^(1/4)(log X)^2. Also ceil(H/q)<=2H/q eventually.
The number of qualifying distinct offsets is consequently
  O_A(H/(q log Z)).

One offset d can support at most X/u distinct target primes in (P,2P],
since their product divides the positive integer n-d. Each has just one
slot j at that offset and weight at most 1/P before normalization.
Hence the normalized full incidence mass for (P,q) satisfies
  I_P(q) <<_A (u log Z/J) * H/(q log Z) * X/(u P)
         <<_A X/q.

This replaces the old elementary bound 2X log Z/q. The factor X remains.

For fixed q in the middle range, writing v=log q, the condition q>B(P)
implies u<(X^2 v/kappa)^(1/3). There are at most
O_kappa(X^(2/3)v^(1/3)) eligible dyadic blocks. Thus that label's total
middle edge mass is at most
  O_(A,kappa)(X^(5/3) v^(1/3)/q).

For a retired middle label,
  v^(1/3)/q <= v/(T_m b).
Apply the same actual owner log-product budget and sum over owners:
  removed_middle << X^(8/3) W/T_m = X W/sqrt(log X).

This bounds all repeated incidences. No preferred assignment,
owner injection, average over n, or density-one argument enters.

### The interval-length boundary matters

Use the envelope T=ceil(H/q), even when the actual suffix after b is
short. The unsupported bound O((H-b)/(q log Z)) without an error is
false on a one-point interval containing a sufficiently large prime.
The large envelope H/q>J R is what absorbs the upper-sieve error.

Also, count distinct offsets first and then their target-prime
multiplicity. For example, at n=73 the owner b=1 holds q=2, and offset
d=3 supports both target primes 5 and 7. Identifying the quotient with
a unique target row would undercount.

### Uniform alternatives

One can instead retire q>=X*b in the small range, at cost
O(X W/log Z).

In the middle range, retire q>=X^(5/4)log X*b. For each P, one owner
has at most X/log B(P) eligible distinct labels. The new I_P(q)<<_A X/q
bound and
  sum_P 1/log B(P) <<_kappa X^(1/4)
give total cost O_(A,kappa)(X W/log X).
The old elementary estimate required X^(5/4)(log X)^2 here.

## Finite owner resource theorem

WeightedOwnerBudget.lean derives, for any noduplicated finite list Q
of prime labels actually owned at b<n,
  sum_(q in Q) floor(log_2 q) <= floor(log_2(n-b)) <= floor(log_2 n).

This capacity is proved from the ledger's incidence law and distinct-prime
product divisibility; it is not an assumed label-count bound.

For integer-scaled nonnegative masses, reciprocal weights b*w(b)=S,
and a common per-label incidence cap q*m(b,q)<=L*S, it proves:
  T*b<=q*floor(log_2 q) for every included label
  ==> T*sum_b sum_q m(b,q)
      <= L*floor(log_2 n)*sum_b w(b).

The actual specialization sums over costSupport n tau, the full strict
positive support from the same endpoint. Every label's entire repeated
row load may be included in m(b,q). Distinct prime labels at one owner
still share the single bit budget. The real-log comparison and arbitrary
rational scaling interpretation are written mathematics; this exact
Lean theorem is stated over Nat common-scale data.

The previous cardinal tariff, translated progression, and residual
arithmetic remain in FarOwnerTariff.lean.

## Controls

The finite modules retain these falsifiers and boundaries:

- Repeating the label 2 twice overspends the binary budget of mark 2.
  Prime labels must be deduplicated within a fiber, even though their
  aggregated incidence masses include every repeated row.
- At n=120, owner b=1 holds 7 and 17. Their binary sizes sum to
  floor(log_2 119), showing that unequal sizes are retained.
- Without p>Z, Z=2,p=2,c=3,q=3 gives quotient 2, which is not rough.
- Without cofactor roughness, Z=3,p=5,c=14,q=7 gives quotient 10.
- Without divisibility, Z=3,p=5,c=7,q=11 gives truncated quotient 3.
- Repeated cofactor factors are allowed: p=5,c=49,q=7 yields the
  3-rough quotient 35.
- Empty owner fibers, zero-length later-hit intervals, the excluded
  owner endpoint, and shared actual owners are retained.

The checker compares independent factor-owner and gcd scans. It uses
exact rational masses at 506 complete finite endpoints and checks
progressions, quotient intervals, actual owner bit budgets, roughness
transport and both tariff forms. It runs normally and with python -O.
These finite controls do not certify the asymptotic estimates.

## Dependencies, duplicates, and remaining wall

The interval sieve is the classical donor specialized in
[ReciprocalSelbergBlockers.md, section 1](https://github.com/Svyable/erdos-460/blob/deb2c3e28072df1039362bb48830a32bca002c7f/research/ReciprocalSelbergBlockers.md).
The quotient-sieve approach also appears in
[MultiscaleDelayedCertificate.md, section 3](https://github.com/Svyable/erdos-460/blob/deb2c3e28072df1039362bb48830a32bca002c7f/research/MultiscaleDelayedCertificate.md).
The primary logarithmic normalizer is BoundingSieve.log_le_sum_selbergTerms
in [Tau Ceti Bounds.lean](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve/Bounds.lean).
That external file is Apache-2.0; no external Lean implementation was copied.

The high small-modulus near-scale retirement is already in PR #177;
it is not a new result here. PR #185 treats cut necessity, and #187
bounds maximum tickets for rounding. The improvement here concerns
the full repeated middle-incidence mass, with the same original rows
and the same bounded full-cost endpoints. Historical novelty is not claimed.

EXACT WALL: even after the stronger retirement, small blockers may satisfy
q log q<T_s b and middle blockers q(log q)^(2/3)<T_m b. Arbitrarily late
owners relative to q remain legal. One must still bound the residual
weighted cover or its global owner-tariff excess by o(X), on the same
endpoints with bounded full W(n). The analytic supply and that residual
bound are not certified by any declaration in this dependency closure.
No merge, upstream submission, or registry action.
