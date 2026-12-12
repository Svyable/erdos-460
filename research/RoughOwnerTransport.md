# Rough owner quotients improve the middle-modulus incidence budget

Status: the finite arithmetic transport compiles on Lean 4.36.0 with
warnings fatal and standard axioms only. The analytic specialization
below is a written proof using the existing classical Selberg interval donor. It is not a formal proof of the analytic estimate, a new
general sieve theorem, or a resolution of Erdős #460.

Parent definitions: #170 at `d327350599674839c2bc544013d803aba396c6e7`.
Donor: `research/ReciprocalSelbergBlockers.md`, section 1, same commit, blob
`20c9f59b8b327e30b1fd61136fed140d09bff860`.
That note states the uniform interval upper bound

    # {a < v <= a+U : every prime factor of v exceeds z}
        <= U/log z + z^2                  (a>=0, U>=0, integer z>=2).

The donor itself records its remaining formalization gap. No donor proof
status is inherited by this bridge.

## 1. Exact arithmetic transport

Fix the actual anchored acquisition ledger at one endpoint n. Suppose a
target row (p,j) has d=n mod p+jp<n, cofactor c=floor(n/p)-j>0, and an actual
earlier positive blocker q at b=tau(q)<d, with q dividing c. Put

    m=(n-b)/q, t=(d-b)/q, ell=c/q.

All three quotients are integers. The owner and row incidences give q|n-b
and q|n-d, hence q|d-b and t>=1. Subtracting the exact identities gives

    n-b = q m,  n-d = p q ell,  d-b = q t,
    m = t+p ell,  m-t = p ell > 0.              (A)

If p is prime, p>Z, and c has no prime factor <=Z, then m-t has no prime
factor <=Z: every such divisor would divide p or ell, and ell divides c.
For all rows with d<=H<n, t<=floor((H-b)/q). Different offsets give
different t. Different target labels on the SAME offset give the SAME t
and must still be counted separately.

Consequently, if no offset carries more than K target labels, then

    row_count <= K * #{1<=t<=floor((H-b)/q) : m-t is Z-rough}.       (B)

The same statement holds for weighted rows, replacing K by an upper bound
on the TOTAL row mass at one offset. The finite theorem needs no sieve,
distribution assumption, hypothetical graph, or asymptotic input.

## 2. A uniform sieve specialization in the actual #170 ranges

Use X=log n, fixed A>=1, Z=X^A, J=floor((log X)^2),
R=floor(X^(1/4)), a complete block P<p<=2P, u=log P, H=2JP.
The #170 range has u>=4X^(7/8), 2P<=n^(1/3). For large n, H<n/2.
Every legal label under consideration obeys Rq<p. Thus, for

    U=floor(H/q),

we have U>=JR. In particular U grows at least as a constant times
X^(1/4)(log X)^2.

Do NOT use the short suffix floor((H-b)/q) as though it had this lower
bound. It can be tiny for a late owner. Instead enlarge the actual t-set
to [1,U]. Since b<H and 2H<n, n-b>H and therefore m>U. The positive
integers m-U,...,m-1 form an interval of exactly U elements and contain
every transported m-t.

Choose the integer cutoff z=floor(min(Z,U^(1/4))). Eventually, uniformly
over these rows and owners, z>=2 and log z is bounded below by a positive
absolute constant times log X. Also z^2<=sqrt U=o(U/log X). The donor
therefore gives

    # {1<=t<=U : m-t is Z-rough}
       <= # {1<=t<=U : m-t is z-rough}
       <= U/log z + z^2
       << U/log X.                                (C)

At one rejected offset, distinct target primes in (P,2P] have product
dividing n-d<n. Hence their number is at most K=ceil(X/u). A fixed p has
only one slot j at that offset. Each #170 normalized row weight is

    w(p,j) = (u log Z)/(Jp) <= (u log Z)/(JP).

Combining (B) and (C), and using U<=2JP/q, log Z=A log X, and uK<=X+u
<=4X/3, yields

    I_P(q) <<_A X/q.                              (D)

This applies to EVERY legal label q<p/R; it does not require q<=B(P),
Suzuki discrepancy, the localized selected-mass estimate, prime averaging,
or a bounded-W hypothesis. The actual owner quotient and its rough short
interval provide the missing logarithmic saving. It improves the raw
middle-modulus envelope O(X log Z/q) by a factor comparable to log X.

## 3. Global far-owner retirement in the middle-modulus range

Let B(P)=exp(kappa*u^3/X^2), where kappa>0 is fixed. For any real F>0,
consider legal middle-modulus labels with q>B(P) and q>=F*b, b=tau(q)>0.
The distinct labels attached to one actual owner divide n-b. Therefore
their number in this block is at most

    X/log B(P) = X^3/(kappa*u^3).

Using (D), their total normalized incidence at this owner and block is
O_A,kappa(X^4/(F u^3 b)). Complete dyadic block logarithms are
separated by log 2. With u0=4X^(7/8),

    sum_{blocks} u^(-3) << 1/u0^2

eventually. Summing over actual positive owners, with the FULL reciprocal
weight W(n), gives the same-endpoint inequality

    total normalized far middle-label incidence
       <<_A,kappa X^(9/4) * W(n)/F.                (E)

The weight of rows possessing at least one such label is no greater than
this incidence sum, even when labels share owners or several labels occur
at one row. No injection of labels into owners is used.

Thus for ANY f(X)->infinity, setting F=X^(5/4) f(X) retires o(X) mass on
every hypothetical bounded-FULL-W endpoint sequence. For example,

    F=X^(5/4) sqrt(log X)
    implies retired mass O_A,kappa(X W(n)/sqrt(log X)).

Unlike #170's small-modulus estimate, this middle-range deduction has no
Suzuki or localized-sieve premise. It is an unconditional written use of a
classical upper sieve. Its analytic portion remains outside the finite
Lean certificate.

## 4. Concrete strict gain and falsifiers

At n=721, take P=8,J=1,Z=3,R=2,H=16. The actual owner of q=5 is b=1.
Targets 11 and 13 are acquired at 50 and 32, so both are delayed past H.
Their slot-zero rows share d=6, and n-d=715=5*11*13. Their only legal
earlier blocker is 5. The owner quotient is m=144 and U=floor(16/5)=3.
The three translated values are 143,142,141, of which only 143 is 3-rough.
With the actual fibre cap K=2, the exact row bound is sharp: two target
rows share one rough index. The generic logarithmic cap
ceil(log(721)/log(8))=4 is a separate, coarser bound.
The raw progression bound permits three indices. Discarding multiplicity
would make the claimed bound false even at this actual endpoint.

If p>Z is omitted, n=43,p=5,j=1,q=7,b=1,Z=5 gives c=7 (5-rough) but
m-t=5 (not 5-rough). If cofactor roughness is omitted, n=23,p=5,j=0,
q=2,b=1,Z=2 gives c=4 and m-t=10. The strict inequality b<d excludes
the owner's self row t=0.

The suffix trap also occurs in an actual history. At n=173, q=5 is
acquired at b=18 and p=29 is acquired at 144. Take P=16,J=1,R=4,H=32,Z=2.
The target's slot-zero hit is d=28, cofactor 5, and Rq=20<29. Nevertheless
floor((H-b)/q)=2<JR=4. The safe full envelope has U=floor(H/q)=6>=JR and
m=31>U. A lower bound on the short suffix is therefore not available.

`check_rough_owner_transport.py` reconstructs the actual greedy history by direct
gcd comparisons, then independently verifies the quotient identities,
rough transfer, distinct-index capacity, rational total row mass, and
these falsifiers. Normal and optimized Python are required. Finite checks
do not certify (C)-(E).

## 5. Exact remaining wall

The residual late/low-ratio owners q < X^(5/4) f(X) b can still carry
large total normalized incidence. Neither (D) nor (E) bounds the global
weighted Hall deficit or rules out a bounded-W sequence. The written
#170 supply theorem remains a separate analytic input. This improves a
real middle-modulus bound and narrows the residual, but does not resolve
the unconditional conjecture or establish new mathematical priority.

Repository duplicate comparison: #177 `ExpensiveOnlyIncidence.md` at
`db0e30a9537faaff59be7d604999f88b6fbea20e` uses the raw K*H/q count and
retains X log Z/q. #180 uses the resulting high-ratio threshold
X^(5/4)(log X)^2. `ReciprocalSelbergBlockers.md` already contains the
classical donor and a different relaxed-rough harmonic specialization;
this note transports it to #170's actual owner-quotient row incidences.
No literature-wide priority search was performed.

## 6. Formal interface and reproducibility

The module imports the actual AcquisitionFixedPoint ledger through
SeedRetirement. actual_row_transport proves the exact quotient identity
and roughness transfer. actual_rough_offset_card injects DISTINCT OFFSETS
into the rough-index set; it does not inject target labels. The natural
weighted capacity uses a combined per-offset cap. The rational capacity
proves the same statement directly for Rat weights, without a common
denominator adapter. The per-offset cap is an explicit hypothesis; the
real logarithms and the analytic prime-product estimate stay in writing.

Reproduce with:

    bash research/check-rough-owner-transport.sh

The gate checks the named standard-only axiom reports, four negative
audit controls, fresh Lean kernel replay, and exact regressions in both
normal and optimized Python. The workflow checks the PR HEAD. Leanchecker
is a fresh Lean kernel replay, not an independently implemented verifier.
The exact committed-source receipt and remote workflow status are reported
separately; queued CI is not certification. No full Lake build is claimed.

The replay covers all 899 endpoints n=2..900: 78,397 actual positive-owner
incidences, 141,114 roughness transports, 16,307 grouped capacities and
32,614 exact rational weighted capacities in each Python mode. Finite
checks do not prove the analytic sieve or real-logarithmic conclusions.
