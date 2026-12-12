# Adaptive shifted-wheel arithmetic and complete packed cores — #460

## Scope

Pinned parent PR #235: fc3795b2ded382f5eb6721ae56e26667d61184fe.
New standalone core-Lean module imports the actual strict anchored
acquisition ledger, complete Legal graph, fixed-hit divisor budget, and
the previous weighted packed-core construction. It supplies the missing
finite shifted-window mass cap instead of assuming it. It does not
resolve GreedyDivergence or produce a bounded-full-cost subsequence.

This is distinct from #223's written uniform shifted-period estimate
and #235's written independent-block estimate. #206/#209 give degree
pruning, #224 gives binomial carrier compression, #202 gives written
rough quotient interval estimates. Here the exact quotient-wheel
count, full weighted period grouping, adaptive geometric summation,
and actual complete-neighborhood deletion are proved in Lean. No
priority claim beyond this repository comparison.

## 1. Exact finite wheel — LEAN

Fix an actual Ledger n tau and a legal row r=(p,j), label q.
Write a=hit(n,p,j), b=tau(q), k=(a-b)/q and m=(n-b)/q.
Validity requires j<n/p and a<n. Lemmas legal_quotient and
quotient_wheel_coprime establish

    0<=k<m, n-a=(m-k)q,
    gcd(m-k,M)=1

when every prime divisor of n-a exceeds Z and every prime divisor
of the positive auxiliary wheel M is <=Z. Legal already forces k>0.
No independent phase/residue is substituted for the actual owner.

For arbitrary natural center c and width T, let

    pool(m,c,T,M) = {k<m : c<k+T, k<c+T, gcd(m-k,M)=1}.

Write phi(M) for the exact number of coprime residues in [0,M).
Let a0=max(0,m-(c+T)). For k in pool, u=m-k lies in
[a0,a0+2T]. The map

    k -> (floor(u/M)-floor(a0/M), u mod M)

is injective into a grid of (floor(2T/M)+2) * phi(M) positions.
This proves in Lean, including boundary and empty cases,

    M * |pool| <= (2T+2M) phi(M).

The actual row list must be duplicate-free. At a fixed q,k all
rows share the same hit. Two distinct rows with identical target
prime would have identical slot, so the target primes in that group
are distinct and divide n-a. If p*w_r<=D*floor(log2 p) and P<=p,
then their full group mass is <=D*floor(log2 n)/P, by the imported
certified divisor-bit budget. Summing the exact pool partition gives

    M P * sum_{rows with |k-c|<T} w_r
       <= D floor(log2 n) (2T+2M) phi(M).

This is actual_window_budget. The resulting integer cap
C(n,D,M,P,T) is the right side divided by M P, rounded down.
actual_near_cap derives the nearMass input of the previous theorem.
All of these are finite theorems, not applications of an
uncertified analytic sieve.

## 2. Adaptive widths and exact global arithmetic — LEAN

For a dyadic target block B=floor(log2 p) put P=2^B.
Legal gives Rq<p, with R>0, and therefore s=floor(log2(Rq))<=B.
Take a positive integer h, base width T, d=B-s, and

    T(q,B) = T * 2^(d-floor(d/h)).

For h=1 this is the old uniform width. For large h the growth
approaches a linear function of the dyadic scale ratio. The positive
integer width is fixed for each (q,B) throughout the deletion.
With L chosen so that n<=2^L=U, every actual block B<=L and q<=U.

For any distinct sparse list of d<=H the proved finite geometric
bound is

    sum_d 2^(H-floor(d/h)) <= 2h*2^H.

Group by floor(d/h); the remainders inject each group into [0,h).
Then use the exact geometric sum 2^(H+1)-1. Applying this to the
scaled window caps gives the new one-label bound

    R q M * sum_{B incident to q} C(q,B)
       <= 8 h D floor(log2 n) phi(M) (T+M).

It includes separate arbitrary centers in every block. With
duplicate-free distinct (q,B) keys and a duplicate-free inventory
Q of incident labels, use U<=2 q floor(U/q) to obtain

    U R M * sum_{q,B} C(q,B)
      <= 16 h D floor(log2 n) phi(M) (T+M)
                      * sum_{q in Q} floor(U/q).           (A)

This is adaptive_global_budget. No bound for the prime reciprocal
sum is needed as a premise. The finite reciprocal sum is explicit,
not replaced by an oracle or an unproved analytic estimate.

## 3. Integrated complete-graph packing theorem — LEAN

actual_adaptive_core combines (A), the actual ledger, explicit
integer caps, and the certified iterative weighted peel. Assume the
row list is duplicate-free, targets prime <=n, slots j<J<=Z with
j<n/p, strict hits a<n, full translates Z-rough, and scaled weights
p*w<=D floor(log2 p). Keys are exactly the nonempty original
(q,floor(log2 p)) fibers. Every original Legal edge must have a key;
each key edge is exactly Legal and correct block membership. The
prime inventory is the exact label image. Each wheel prime <=Z.

For every natural K there is a sublist of retained rows such that
all original legal edges on these rows survive and the loss satisfies

    U R M (original mass - retained mass)
        <= K*16 h D floor(log2 n) phi(M) (T+M)
                         * sum_{q in Q} floor(U/q).

Every nonempty retained key fiber contains a list of K+1 positive-
weight rows with distinct primary primes. Every two have ACTUAL hit
gap at least q*T(q,B). The theorem derives the scale and near caps
internally; the inputs do not include a supplied local cap, a prime
distribution estimate, an owner assignment, or a limit theorem.

This does not force every original row to have a legal label; the
existing #170 supply ensures that property on the intended inventory.
No claim of preserved independent older degree bounds is made.

## 4. Stronger uniform asymptotic retirement — WRITTEN

Use #170's original scales X=log n, R=floor(X^(1/4)),
J=floor((log X)^2), Z=X^A, A>=1 fixed, and normalized row weights
w=(log P)log Z/(J p). Their scale coefficient D0 is
(log 2)*log Z/J=O_A(1/log X) in p*w<=D0 floor(log2 p).
To use (A) for rational weights clear common denominators; the real
weight comparison is a written adapter by finite approximation or
the same elementary real summation. This adapter is not kernel
formalized here.

Divide (A) by URM and bound floor(U/q)/U<=1/q. The parent #207
elementary Euler product bound gives sum_{q prime<=n}1/q<=e log(1+X).
Thus the sum of explicit local caps is at most

    O_A( h X * (phi(M)/M) * (T+M)/R ).                     (B)

For sufficiently large R let ell=log log R and
y=floor(log R/(4 log log R)). The auxiliary wheel M is the product
of primes <=y; M<=y^y<=R^(1/4), y<=Z,
phi(M)/M<=1/H_floor(y)=O(1/ell) by the written finite Euler-product
comparison. The wheel counts quotient residues: no congruence is
imposed on n. Choose

    h=K=max(1,floor(ell^(1/8))),
    T=floor(R*ell^(1/4)).

Then (B) is O_A(X ell^(-5/8)) and the deletion loss is
O_A(X ell^(-1/2))=o(X). Both h,K grow. Every remaining nonempty
prime/block fiber has K+1 distinct primary primes and every pair
has actual hit gap at least

    q*T(q,B) >= (T/R) P * (Rq/P)^(1/h).

This inequality follows from 2^d >= P/(Rq) and
d-floor(d/h)>=d(1-1/h). Relative to the original fixed T*q
separation the gain is the exact factor 2^(d-floor(d/h)).
The parent all-endpoint linear supply is still WRITTEN; if valid,
the surviving mass is Omega_A(X). This reduction applies at every
sufficiently large endpoint, without bounded W, before the later
hypothetical bounded-full-cost contradiction. The real logarithmic
conversion, elementary prime harmonic estimate, wheel-density
estimate, and asymptotic choices remain written here. No
distribution theorem has been formally imported.

## 5. Controls

- Actual n126 (parent certified whole greedy history), q5 owner1,
  targets17,19,23 in block4, periods8,6,2. Base T2 triple energy6;
  adaptive width4 at R=1,h=2 gives triple energy0. This strict
  improvement is kernel certified. This specific fixture tests the
  width/energy comparison (J=4,Z=1); it is not an example of the
  integrated J<=Z theorem.
- Shifted wheel pool(12,8,2,6)=[7], phi(6)=2 is kernel certified.
- Duplicate (q,B) keys can make (A) false even if key IDs are
  distinct: nine copies of q2/block1 at n64,D64,M1,R1,T1,h1,L6.
  Kernel-certified arithmetic falsifier. The duplicate list does not
  purport to be a unique actual graph.
- Independent Python checks arbitrary centers, including outside
  the owner quotient, sparse geometric inventories, genuine strict
  anchored histories using the parent's two full scans, full legal
  graph preservation, exact cap losses, and both explicit-cap and
  exact-near-cap pruning. Explicit caps may be conservative at
  small endpoints; report the observed nonempty K>0 cases, not
  inferred asymptotic evidence.

## 6. Exact remaining wall

The next arithmetic target is to show on the SAME unbounded
hypothetical sequence with full selected reciprocal cost W<=C
that the surviving adaptive-packed actual graph cannot have
Omega(log n) demand. The #235 within-block moment route can use
the stronger variable-width separation, but the variable-width
global Holder transfer would require its own adapter (the current
module proves the packing peel). There is no proof of an o(log n)
energy upper bound, no complete analytic supply formalization, and
no unconditional resolution. High packing rank alone is not a
contradiction. #234's arbitrary finite CRT histories warn against
mistaking combinatorial density or high degree for a full-height
obstruction. Any new estimate must retain actual endpoint height,
owner chronology, and full reciprocal cost.

Reproduce: bash research/check-adaptive-wheel.sh. Dedicated
standalone closure, pinned Lean4.36.0, warnings fatal, named axiom
audits, separate leanchecker, normal and optimized Python. No full
Mathlib Lake build, merge, external submission or registry action.
