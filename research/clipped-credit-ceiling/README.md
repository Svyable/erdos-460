# Quantitative clipped-credit ceiling: where the positive lane must live

Status: written conditional analytic refinement + independently checked finite
arithmetic. Neither full Erdős #460 nor primorial divergence resolved.
Base 467868252cc82b072a0d3ed76562f45b078af8b4, Lean 4.36.0.
Read-only dependency pins:
- PR #43 82acd0e2fa29b1be0364152957af6201ddd0c2ab,
  research/DelayObstruction.md, especially §2 eq. (3) and fixed-j sieve;
  analytic statements written, finite bridge reported checked.
- PR #84 a4a0d363ae72176449eaba066ded67a955ad5734: clipped credit of
  partial distinct-prime families. PR #85 2191a06cf7a0582a4f6eb11bbf3a88fc1fefcc26:
  fixed sublogarithmic tariff positive-share proposal.
- PR #86 fba2058505824e929681b935d8273d014880bd88: variable local tariff
  on exponent octaves; different target. PR #90 c3608330cbc1cf1bb769bb24b6c821cf519c43bb:
  sparse-band payment. Do not conflate these with fixed-tariff share.
- PR #74 1d9e73694440e9437abe7cb560ebecfb3a1c0733:
  finite forced-prime optimum remains valid, but the small-excess
  asymptotic target is superseded by the written obstruction in #43/#79.

## Exact setting and analytic input

Let Y be a sufficiently large integer, n=P(Y), D=floor(sqrt(n-1)),
B(n) the anchored greedy selected positive offsets a<n. Let a(p) be
the unique owner of any actual blocking prime p in a selected
distinct-prime subfamily, with p<=D and Y<a(p)<=D. Prime ownership
is unique by coprimality, no witness assignment or full cover required.
For a set A of owners define H_a=sum_{p in family, a(p)=a} 1/p and

    C_T(A) = sum_{a in A} min(H_a,T/a).

All logs natural except log_2. Set L=log Y and H=2^ceil(Y^(3/4)).
The analytic input, not re-proved or kernel-checked here, is the
per-dyadic-block fixed-j sieve in #43 DelayObstruction.md §2:
for dyadic P>=H, P<D, integer 0<=j<=L,

    #{P<p<=2P : gcd(floor(n/p)-j,n)=1}
        <= C (N(P)/L + P Y^(-8)),

where N(P) is the number of primes in that block and C is absolute.
The original written argument derives it from Suzuki's prime
exponential-sum bound, discrepancy and Selberg weights. We use the
bound as a premise, not assume a distribution of actual greedy owners.
For any actual owner a(p)<=Jp, the cofactor is
floor(n/p)-floor(a(p)/p), coprime to n. Thus summing over integer
j=0..floor(J) upper-bounds the early-prime mass for real 0<=J<=L.
No converse is used.

For any union I of these dyadic blocks (partial intersections allowed,
upper-bound by full blocks) write S(I)=sum_{p in full blocks}1/p,
and assume the blocks lie between H and 2D. There are O(Y) blocks
by Chebyshev log n=Theta(Y). Since N(P)/P<=2 sum_{P<p<=2P}1/p,

    sum_{p in I actual, a(p)<=Jp}1/p
       <= C' (J+1) (S(I)/L + Y^(-7)).                 (E)

Using full blocks only enlarges the bound; the ownership condition
is imposed only on actual primes <=D.

## Refined theorem: dyadic delay integration

For 1<=T<=L/4, let T0=ceil(T) and J_i=2^i T0, stopping at the largest
J_m<=L. Then J_m>L/2 and m=O(1+log(L/T)).
By subadditivity of min at nonnegative weights,

    C_T(A) <= sum_{p: a(p) in A} min(1/p,T/a(p)).

This may overcount the cap at an owner with multiple primes; that
direction is correct for an UPPER bound. On primes in I:
- a(p)/p<=J_0: their credit is <= their mass, at most
  C'(J_0+1)(S(I)/L+Y^(-7)).
- J_i<a(p)/p<=J_{i+1}: credit <= (T/J_i)/p; using (E) at
  J_{i+1}<=L gives <=3C'T (S(I)/L+Y^(-7)) per band.
- a(p)/p>J_m: credit <= (2T/L)/p.

Hence, uniformly over actual distinct-prime subfamilies in I,

    sum min(1/p,T/a(p))
       <= C'' T (1+log(L/T)) (S(I)/L+Y^(-7)).         (C)

The estimate for T=1 includes the ceiling errors; T<=L/4
guarantees T0<=L for large Y. Constants do not depend on I,
the witness selection, the owner distribution, or T.

For all high primes H<p<=D, S=O(L) by Mertens. Therefore

    credit from high primes <= O(T (1+log(L/T))).

This improves the earlier sqrt(T L) delay split in #43 §4. In
particular it is o(L) for every 1<=T=o(L), since x log(1/x)->0.
A smaller tariff is bounded by the tariff-1 case by monotonicity.

## Owner localization, including low-prime leakage

For owners a>=H^2, any p<=H contributes at most T/H^2 to the
per-prime upper bound. Distinct primes number at most H, so the
aggregate of those terms is <=T/H. This requires no qualification
on p and no counting of repeated demands. Combining with (C) yields

    C_T({a>=H^2}) <= O(T (1+log(L/T))) + T/H.          (O)

This holds for every actual distinct-prime subfamily with p<=D,
including all available blockers. A split by owner rather than by
prime is legitimate because each prime has exactly one actual owner.

Consequently any fixed-tariff clipped-share proof of
C_T >= c log Y with T=o(log Y) MUST obtain c log Y-o(log Y)
of credit from a<H^2. This is a necessary localization, not a proof
of such a lower bound. At T=sqrt(log Y), the high-owner contribution
is O(sqrt(log Y)*(1+log log Y)), so it cannot supply a fixed fraction.
No claim that lower-owner credit is attainable.

For comparison to #60: H^2 lies strictly inside its mesoscopic owner
interval (A0,A1) for sufficiently large Y. Indeed log A0 =
exp(sqrt(log Y))*log Y = Y^o(1), log H^2=Theta(Y^(3/4)), and
log A1=Y/exp(sqrt(log Y))=Y^(1-o(1)). Thus the high-prime mass
lower bound in #43 and #60's localization do not imply positive
clipped mass in the remaining low part.

## Local exponent-octave ceiling

For a fixed exponent scale h>=2 log H+2, consider owners
exp(h)<=a<exp(2h), clipped to <=D. For this local statement restrict
to qualifying primes p<=aY^2 (as in #43/#60), so p<=exp(2h)Y^2.
Primes p<exp(h/2) contribute at most T exp(-h/2), by the same
distinct-prime count argument. The other primes lie in
[exp(h/2), exp(2h)Y^2], with dyadic covering blocks P>=H
(up to the terminal partial D block). Their full-block reciprocal
mass is O(1), by Mertens: the ratio of the logarithms of the endpoints
is bounded, including the factors of 2 and Y^2 since h>>log Y.
Applying (C), for all 1<=T<=L/4,

    C_T({exp(h)<=a<exp(2h)})
       <= O((T/L)(1+log(L/T))) + O(T exp(-h/2)).      (B)

The negligible Y^-7 term is absorbed into 1/L. Thus each such
high exponent octave has o(1) clipped credit at sublog tariff,
uniformly across octaves. This rules out a fixed positive local
credit hypothesis at a sublog tariff in the high region.

This does NOT kill #86's actual tariff k, which is comparable to
log Y in high groups. Moreover the harmonic payment of the high
group indices alone is bounded: k runs from
(3/4) log_2 Y+O(1) to log_2 Y+O(1), so sum 1/k=O(1).
A divergence proof via #86's constant-per-group lower bound needs
lower groups carrying unbounded harmonic payment. No upper bound
on their actual credit is provided here. Do not infer bounded M(Y)
from a bound on credit, since C_T<=T M(Y) points the other way.

## Disposition and next unavoidable obligation

#43/#79's written delay obstruction supersedes our #74's proposed
small-excess sufficient target; the finite forced-cover theorem survives.
The direct sublogarithmic clipped-share route (#84/#85) remains open
only if it can establish, for some 1<=T(Y)=o(log Y), some c>0, all
sufficiently large integer Y, and actual distinct-prime subfamilies,

    sum_{Y<a<H^2, a in B(P(Y))} min(H_a,T(Y)/a) >= c log Y.

By (O) this is equivalent up to a constant change to the global
clipped-share existence target for these families. It would imply
M(Y)>=c log Y/T(Y)->infinity, excluding bounded primorial subsequences
but not resolving all-input #460. Proving even this lower-scale share
requires new prime/offset correlation or a different certificate;
no conditional mean over starting integers suffices.
The separate negative lane still requires a real bounded subsequence.
No candidate obtained. No priority or public-registry assertion.

## Certification

CreditCeiling.lean certifies the min-splitting, cross-multiplied
delay-band credit, summation, small-prime count leakage, and complete
finite band assembly for nonnegative scaled natural inputs. No
admissions. Initial run exposed core Nat transitivity syntax and
unused simp argument; repaired. Strict check on Lean 4.36.0 exited 0,
five axiom sets standard only. Common-denominator scaling gives the
finite rational counterpart; analytic logarithms, dyadic indexing,
prime distribution and sieve estimate are written, not Lean-certified.
The bound is conditional on the specified written #43 analytic input,
not an independent verification of Suzuki's estimate.
No full Lake build, solution-file change, merge or external submission.

Independent fresh-process leanchecker replay of compiled standalone module: exit 0.
