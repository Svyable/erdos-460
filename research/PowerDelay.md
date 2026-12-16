# Power-delay obstruction and the remaining direct mass gate

WRITTEN analytic deduction; finite arithmetic Lean candidate; computational
controls run locally. Not a solution of Erdős 460. No priority claim.
Parent PR95 head 01562f192be3827fefe0bb5c4ba46e06945653c9. Read PR43
82acd0e2fa29b1be0364152957af6201ddd0c2ab (DelayObstruction.md),
PR97 5cdca730e9f1d04104b040d8ccf2a0539d477636 (candidate moments).
The old small-excess target is already falsified in PR43's written
argument. This pass strengthens it and identifies a competition gap;
it does not revive that target as a sufficient lemma to prove.

## Statement

Fix 0<delta<1, X=log n, n=P(Y), D=floor(sqrt(n-1)),
alpha=1-delta/8, W=X^alpha, L=ceil(exp(2W)).
Let I consist of complete dyadic prime blocks with lower endpoint >=L
and upper endpoint <=n^(1/3). Write a(p) for the first acquired owner
if it exists through D; otherwise infinity. For every sufficiently
large Y, pointwise at this exact primorial,

  sum_{p in I, a(p)<=2 X^(1-delta) p} 1/p = O_delta(1).          (A)

In fact the contribution with p<=a(p)<=2 X^(1-delta)p is o(1).
The root contribution a(p)<p is O(1).

For EVERY legal assignment sigma through D, the distinct assigned
middle-owned primes in I have harmonic mass >=c_delta log Y.
Consequently for all 0<=T<=X^(1-delta),

  E_sigma(T) >= c'_delta log Y,                               (B)

even if computed prime by prime rather than aggregating co-owners.
In the same range of T the clipped credit on I is O_delta(1).
These are written deductions from the localized prefix-cover and
quotient-sieve machinery, with the upper-band estimate extended
in its F=1 special case below. No formal analytic certification.

## 1. Extend the proper-weight upper sieve

For any pairwise coprime set of marks n-a, 1<=a<=D, let S(W) be
the weight of those with a>=exp(2W) and least factor <=a.
For (C X^2 log X)^(1/3)<=W<=X/8, the argument of PR95's
UpperBand.md gives

  S(W) << exp(-W)+log(X)/X^2+X^2 log(X)/W^3.                 (1)

Here is the parameter audit for extending the printed W<=X^0.9
restriction. In the strict middle a proper mark is composite
(for n>4, n-a>a). Its least prime q is unique to the owner.
The q<=exp(W) part is at most exp(-W). The a>=X^2 q part
is at most X^-2 sum_{q<=sqrt(n)}1/q. Otherwise write
a=n mod q+jq, 1<=j<=X^2, and k=floor(n/q)-j. The cofactor
k has no prime below q. For q in (P,2P], u=log P>=W-log2,
use Z=exp(eta u^3/X^2)<P for sufficiently small absolute eta.

For d<=P^(1/5), e<=Z^2 the count of integers b in (P,2P]
with d|b and floor(n/b)=j mod e has main term P/(de).
Substitute b=dv, then the condition is a length 1/e interval
for frac(n/(dev)). Erdos-Turan at height exp(u^3/X^2) and
Suzuki Lemma 3 (equation 32, primary HTML checked:
https://arxiv.org/html/1811.02556v2#S3 ) give error
O((P/d) exp(-beta u^3/X^2)) with absolute beta>0:
log(P/d)>=4u/5, log(hn/(de)) comparable to X and
Pe/(hn)<=exp(-X/2+2 eta u^3/X^2). Endpoint and frequency-log
errors are absorbed since u^3/X^2>>log X with a large constant.
All these estimates need only u<=X/2 and the stated lower bound;
none needs W<=X^0.9.

Use separate square Selberg upper majorants on b and k with
levels P^(1/10) and Z, as in PR95. The squarefree weights have
absolute value <=1; their main quadratic forms are 1/G_R and
1/G_Z, G_B=sum_{d<=B,squarefree}1/phi(d)>>log B.
The errors sum to O(P exp(-beta u^3/X^2)(1+u)^3 Z^2),
since sum_{d1,d2<=R}1/lcm(d1,d2)<< (1+log R)^3.
Choose eta small, C large. This is absorbed in the main bound
O(P/(u log Z)), uniformly in j. As a>=jP, sum reciprocal
weights over j with sum 1/j=O(log X), then over dyadic u
with sum u^-4=O(W^-3). This proves (1), without a
restriction on W beyond those stated. The argument only
uses upper sieves, not a lower sieve at the parity barrier.

## 2. Actual early acquisition is rare

For p in I with a(p)<p, a(p)=n mod p and gcd(floor(n/p),n)=1.
The one-slot upper sieve in DelayObstruction.md (#43, Suzuki
Lemma 7 checked at the same primary HTML, eqs 102-103) bounds
this reciprocal mass by O(1). In its proof the per-block count
is O(N(P)/log Y+P Y^-8). This holds in I because W grows
faster than X^(2/3)(log X)^(1/3), and X comparable to Y.

For p<=a(p)<=Jp, p>=L implies a(p)>=L and the mark is proper.
Distinct such primes at one owner have product <=n-a<n,
so their count is <=X/log L<=X/(2W). Each 1/p<=J/a.
Sum over owners, not rejection occurrences:

  sum_{p in I, p<=a(p)<=Jp} 1/p <= J (X/(2W)) S(W).           (2)

Take J=2 X^(1-delta). Inserting (1) gives O_delta(
X^(-delta/2) log X + X^(-7delta/8))=o(1) (the displayed
second term even bounds the weaker 1/X error in PR95).
This proves (A). The early mass upper bound does not assume
any particular witness assignment or that all primes are acquired.

## 3. Localize the forced supply and combine

Repeat the simultaneous-prefix cover lemma of #43 Middle.md,
starting L0=ceil(log_2 L), iterating K=floor(L0(log L0)^4)
(with the current L0 at each step), stopping before 2^K
exceeds the largest dyadic endpoint <=n^(1/3). All prefix
exceptions are O(2^k/k), by the written uniform selection
sieve. The final level is >>X/(log X)^4, and the disjoint
reciprocal masses telescope to >> (1-alpha)log X-O(loglog X).
Primes in I cannot belong to the anchor, and owner 1 contributes
at most X/(L log L). Hence every assignment through the full
D has middle-owned mass >=c_delta log Y in I. This is the same
written prefix lemma, localized to a different high band;
no new claim about its formal status.

By (A) only O(1) of this mass can have a(p)<=Jp. For each
remaining p and T<=J/2, (1/p-T/a(p))_+ >=1/(2p).
The owner excess dominates the sum of these individual excesses
by positive-part superadditivity. This proves (B). The upper
bound E_sigma(T)=O(log Y) is immediate from Mertens.

In fact clipped credit on I is bounded by root mass plus
T S(W): partition owners into those with any billed p<=a
(proper, a>=L), and those with all billed p>a (root mass).
For T<=X^(1-delta), T S(W)=o(1). Thus even polynomial
tariffs cannot extract the localized logarithmic charge.

Optional near-linear refinement: use W=X/(log X)^5 and
J=X/(log X)^22. The localization gives >>loglog X since
final level >>X/(log X)^4. Bound (2) is O(1/log X);
root mass is O(1). Therefore E_sigma(T)>>loglog X uniformly
for 0<=T<=J/2. No claim of logarithmic mass in this narrower
band. All estimates are for a fixed endpoint, not endpoint averages.

## 4. Competition versus the actual divergence gate

PR97's written two-slot moment estimate applies to the complete
blocks I for fixed delta because their lower endpoint exceeds
2^ceil(Y^(3/4)). For J0=floor(log^2 Y), the harmonic mass of
primes with NO anchor-eligible candidate before J0 p is
o(log Y). The entire I mass is (1-alpha)log Y+O(1).
But (A) bounds actual acquisitions by the much later deadline
2 X^(1-delta)p by O(1); that deadline is still below D.
Thus a harmonic mass (1-alpha+o(1))log Y has at least one
eligible candidate by J0 p but no acquisition by the polynomial
deadline. This is a written pointwise competition separation,
not independence and not density of endpoints. It does not say
the candidate rows have distinct owners or certify a new
lower bound on selected weight.

The actual remaining target is NOT a stronger reciprocal-prime
charge. Above the PR95 threshold L'=ceil(exp(2 X^(2/3)
(log X)^(2/3))), PR95's written bound reduces the selected
upper-band weight to the forced rough sum
  sum_{L'<=a<=D, P^-(n-a)>floor(X)*a} 1/a + o(1).
Neither its divergence nor boundedness is proved. Below L'
all selected weight still matters. For the strict middle,
a bounded subsequence needs BOTH pieces bounded on the same
primorial subsequence. Divergence of M along primorials alone
does not settle all n. No proper-only, limsup or averaged
resolution.

Concrete next analytic attack: separate prime marks from
composite forced marks. For composites the least prime p
is >floor(X)*a, a=n mod p, and the cofactor floor(n/p)
has least factor >=p. This is an exact one-to-one root
description (least prime ensures no multiplicity). The wall
is a lower bound on the weighted thin fractional-part region
with this large-factor cofactor filter, or a bounded subsequence
for BOTH upper rough and lower selected mass. The upper
sieve (1) cannot be reversed to supply that lower bound.
Clone plan only: distinguish candidate supply and actual
acquisition with owner-height budgets in other reservation
systems. No proof status transfers.

## Replay and limitations

python3 research/check_power_delay.py
python3 -O research/check_power_delay.py
lean -DwarningAsError=true research/PowerDelayCore.lean

Both Python modes actually ran locally: 8820 exact cutoff/tariff
controls, actual greedy co-owner falsifier n=184,a=9,p=5,7,
root boundary n=70,a=1,p=3, rational exponent controls.
The core-only Lean file is scaled arithmetic, not the analytic
sieve, greedy trace or full theorem; Lean unavailable locally,
exact-head CI pending. No PURE label. No independent referee
audit of the full analytic stack. No Palomar submission.
