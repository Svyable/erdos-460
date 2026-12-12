# All-input bridge: mesoscopic witness cover and history-free envelopes

Base ce825392dea9732f44d1f1641af21bdb966b572d, on the isolated mandatory
kernel branch. Observed main 11102288b8d9ca653de02710142dd96da0c94c44;
live PR #43 2e611d252636cc0660c598a376ee26f770ab1323 (new Delayed.lean
and owner_scan.cpp). Neither branch overwritten. No merge/submission.
The aim is the original all-input truncated sum, not only primorials.
This is an unconditional written reduction using classical sieve inputs,
not a proof of either answer to #460.

## 1. An all-input theorem, independent of primoriality

Let n be ANY sufficiently large integer; anchor at zero. Let B(n) be
the positive selected offsets 1<=a<n, W(n) their reciprocal sum,
D=floor(sqrt(n-1)), x=log n, s=log x, J=exp(sqrt(s)), and put

    A0=exp(s J), A1=exp(x/J).

All logarithms are natural except explicit log_2. For each rejected
d<=D, choose arbitrarily one actual blocking prime p, including a
prime of n if the anchor blocks d. Let a(p) denote its unique owner,
possibly zero. Call a use paid if

    A0<a(p)<A1, p>(log n)^2, p<=a(p)(log n)^2,
    d<=p^((log_2 log_2 p)^4).

Let R be the distinct primes with at least one paid assigned use.

**Theorem (written):** there are absolute c>0, n0 such that for every
n>=n0, EVERY choice of witnesses satisfies

    sum_{p in R} 1/p >= c log log n.

In particular the prime-cover lower bound is all-input and survives
removal of both ends of the owner-scale range. Neither a prime-distribution
conjecture nor any density assumption on n is used.

### Proof: uniform simultaneous-prefix covering

For a family of primes Q with one residue class each define
V(i)=product_{p in Q,p<=2^i}(1-1/p), F(i)=-log V(i).
Use Kevin Ford's Sieve Methods Lecture Notes, Theorem 3.6, printed
p.38, https://ford126.web.illinois.edu/sieve2023.pdf#page=38
(the displayed fundamental lemma was independently inspected). For a
length 2^j interval, sift through 2^floor(delta j), with fixed delta>0
sufficiently small. The residue counts have error at most one for every
squarefree modulus by CRT; g(p)=1/p on Q, zero elsewhere, and the
dimension-one product bound follows from Mertens. At level 2^floor(j/2)
the summed error is O(2^(j/2)), negligible compared with 2^j V(floor(delta j))
since V(i)>>1/(i+1). Hence the survivor count is between
c0 2^j V(floor(delta j)) and C0 2^j V(floor(delta j)) for all large j;
the upper bound extends to small j by increasing C0. This also holds
for arbitrary single residues after a change to progression coordinates.

We reproduce the record-minimum argument of PR #43 Middle.md
(72e67ff) with its hypotheses exposed. Suppose for every integer
L<=k<=K=floor(L(log L)^4) the prefix through 2^k is covered by the
prime classes with p<=2^k, except at most C 2^k/k positions. Let k
minimize F(k)-alpha log k over [L,K], with fixed small alpha in (0,1/4].
For L<=i<=k,

    F(k)-F(i)<=alpha log(k/i).                         (1)

Suppose k>=L(log L)^2. Put h=floor(delta k). Lower-sift through 2^h.
Any survivor is an exception or belongs to one of the later prime
classes p in (2^(i-1),2^i], h<i<=k. Such a class contains at most
2^(k-i+1) positions. In its progression coordinate, the earlier sieve
primes still each exclude one class (p is different); pad the interval
to length 2^j, j=k-i+1, and upper-sift through 2^floor(delta j),
which does not exceed the original cutoff 2^h. If w_i is the reciprocal
mass of that prime bin, division by 2^k V(h) gives

    c0 <= C/(k V(h)) + C1 sum_{i=h+1}^k w_i V(floor(delta j))/V(h).

Here C1 absorbs the factor 2 from padding, since 2^j<=2*2^k/p.
The first term is O((L/k)^(1-alpha)) by (1) and Mertens.
For every 1<=J'<=k-h, the last J' prime bins have total mass
at most F(k)-F(k-J') <= C_delta alpha J'/k.
When floor(delta j)>=L, (1) bounds the product ratio by O_delta((k/j)^alpha).
Otherwise Mertens bounds it by O_delta((k/L)^alpha L/j).
Group j dyadically; the first range costs
O_delta(alpha sum_{2^r<=k}(2^r/k)^(1-alpha))=O_delta(alpha).
The second costs O_delta(alpha (L/k)^(1-alpha) log(2L))=o(1).
Constants uniform for 0<alpha<=1/4. Choose alpha small, contradiction.
Thus k<L(log L)^2. Minimality against K implies
F(K)-F(L)>=alpha log(K/k)>=c log(K/L).
Since -log(1-1/p)<=2/p, we obtain

    sum_{p in Q,2^L<p<=2^K}1/p >= c' log(K/L).          (2)

### Proof: apply to every integer n

The exact finite rejection witness satisfies p<=d (Lean theorem
full_rejection_witness). Fix any assignment on d<=D. Start at
L0=ceil(2 log_2(log n)). Apply (2) in successive stages L->K while
2^K<=D, using Q=all primes assigned at some d<=2^K. For every
intermediate prefix, all rejected d<=2^k are covered by a class
n mod p with p<=2^k. Exceptions are selected offsets only.

The uniform bound on exceptions is O(2^k/k), with an absolute
constant: for a prefix of length X=2^k<n charge selected translates
with a prime <=X^(1/5) injectively to such a prime (pairwise coprimality);
the other selected translates lie in an interval of length X and
are X^(1/5)-rough. The Selberg upper-bound sieve gives O(X/log X);
alternatively use the fundamental lemma above with a sufficiently
small fixed exponent delta and Mertens. The finite small-X constants
are harmless. This proves the simultaneous-prefix premise for every
n and every assignment, without anchor eligibility or parity
restrictions on n.

The counted prime ranges are disjoint and each counted prime has a
use d<=2^K<=p^((log_2 log_2 p)^4). The final reached L* has
L*>>log D/(log log D)^4 by the stopping rule, and L0~log log n.
Thus sum log(K/L)=log(L*/L0)=(1-o(1))s. This yields reciprocal prime
mass >=c s before owner restrictions.

Anchor-owned primes >x^2 have mass <= log n/(x^2 log(x^2))=o(1),
by the product dividing n. For every positive owner a, its distinct
primes p>a x^2 have mass <=log n/(a x^2 log 2). Sum this over
owners; the same uniform sieve upper bound gives W(n)=O(s), hence
the discarded mass is o(1). If a<=A0, the remaining p<=a x^2
are <=A0 x^2; all primes in that range have reciprocal mass
O(sqrt(s)+log s) by Mertens. If a>=A1, then the qualifying use
d>a forces log p >= x/(C J s^4) because p<=D. The mass of all
primes in this range through D is O(sqrt(s)+log s).
These errors are o(s), uniformly. The resulting R is exactly
a subset of the paid primes. This proves the theorem.

## 2. Eliminate witness choice and state the actual all-input gate

For each rejected d<=D, let its clause be the set of all actual
blocking primes, including the anchor. If any use is not paid, drop
that clause (it can choose a free witness). All remaining clauses
are nonempty and paid. Define F_n={p : some remaining clause is {p}}.
Let J_n be any set covering all remaining clauses disjoint from F_n.
Use H_a, E_T and E*_T as in MandatoryPrimeKernel.md, now with
A0<a<A1. The exact finite monotone-cost sandwich and the theorem above
give, for every T>=0,

    c s <= T W(n) + E*_T
        <= T W(n) + E_T(F_n) + sum_{p in J_n minus F_n} 1/p.   (3)

Indeed any cover yields a witness assignment, free on dropped
clauses; its paid charge is at least c s and at most T W+E_T.
Choose the optimal cover or the explicit F_n union J_n.
In particular an all-input estimate
E_{T(n)}(F_n)+residual cost=o(s), with 0<T(n)=o(s),
would prove W(n)->infinity. Unlike the primorial gate this is
sufficient for the ORIGINAL all-input conclusion. Conversely every
bounded-W sequence has E_T(F_n)+residual cost >= (c-o(1))s
for EVERY residual cover and every T=o(s). This is a necessary
obstruction, not a claim that excess is always small.

The finite test in MandatoryPrimeKernel.md uses different, smaller
primorial-only paid cutoffs. Do NOT transfer its 7/8 kernel optimality
to these mesoscopic cutoffs or to all integers. Only the exact cover
theorems transfer. The analytic argument above is written, not
kernel-checked. It uses standard unconditional sieve/Mertens theorems,
not the profinite covariance model or prime-gap conjectures.

## 3. A complementary negative bridge without witness assignment

For ANY n and 1<=d<n define Eligible(n,d) iff gcd(n-d,n)=1.
Let P_d consist of all prime factors p of n-d that also divide n-e
for SOME earlier eligible positive e<d. This depends on n, not on
greedy acceptance bits. Define a deadline for p at t if t is eligible,
p divides n-t and either P_t is empty or P_t={p}.

* If P_t is empty, t is accepted and every prime factor is acquired.
* If P_t={p}, p must be acquired by t, whether t is accepted or rejected.
* If p has a deadline t<d and divides n-d, d is rejected.

Define arithmetic sets in a prefix [1,D]:

    L(n,D) = {eligible d : P_d empty}
    U(n,D) = {eligible d : no p|n-d has a deadline t<d}.

Then L(n,D) subset B(n) intersect [1,D] subset U(n,D).
The Lean core proves the actual gcd-based scan implications
(no abstract unconnected witness predicate). It uses the elementary
Prime definition and factor-existence lemmas from f618b07,
research/middle-delay/Delay.lean, with attribution in the source.
Transport to the Mathlib Greedy API is written (replace d by n-d),
not kernel-checked here.

Use reciprocal weights for these sets. The uniform sieve upper bound
on selected marks at d>=sqrt(n) is O(1). Consequently:
- if the lower envelope through D=floor(sqrt(n-1)) diverges uniformly
  for ALL n, full divergence follows;
- if the upper envelope has bounded weight along ANY sequence
  n->infinity, divergence is false.

For n=P(Y), the prefix through Y is exactly 1, so only the envelope
middle Y<d<=D needs bounding. These are sufficient opposite routes,
not an equivalence unless one proves a bounded envelope discrepancy.
The first envelope pass is not the greedy recurrence: deadlines
are built from all prior eligible offsets regardless of acceptance.

## 4. Exact finite evidence

The C++ segmented scan independently builds seen (eligible), due
(certified acquisition), and actual (greedy) prime flags. The first two
never use actual flags to compute envelopes. Prime p>D/2 cannot block
two odd offsets, so omitting it is harmless on primorials (including
the empty-candidate test). Integer enclosures in 10^-12 units.
Ten primorials Y=7..41; all W enclosures agree byte for byte with
the values in PR #43 middle.csv. At Y=41:
D=17442771, forced=697425, actual selected=756333, upper=757247,
unresolved rejections=914. The gap U-W is at most 0.002027780223;
L=1.1380075..., W=1.173243..., U=1.175271....
This is the middle only; add 1 for the first offset.
The independent Python checker factors actual translates and uses
direct gcd selection: all n=3..3000 through sqrt(n-1), and five
primorials through Y=19. It checks exact counts/enclosures against
the C++ scan, plus all certified deadline acquisitions.
This does not justify a uniform gap estimate, convergence, or
interpolation to untested starts.

## 5. Scope and reproducibility

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/AllInputDeadline.lean
    c++ -O3 -std=c++17 research/deadline-envelope.cpp -o /tmp/deadline
    /tmp/deadline 41 > /tmp/deadline.csv
    diff -u research/deadline-envelope.csv /tmp/deadline.csv
    python3 -O research/deadline-envelope-check.py

16 audited declarations (3 reused elementary prime lemmas, 13 new
finite statements); only standard axioms, local strict check exit 0.
The initial check rejected unsupported by_contra; repaired by cases.
The adjacent-input shift is now kernel-checked in both directions for
the strict anchored/unanchored scan predicates (anchored_to_unanchored,
unanchored_to_anchored). The written telescoping reciprocal-weight
difference is between 1/n and 1/2 for n>=2, so both conventions have
the same full divergence or bounded-subsequence status; do not transport
rough/proper labels. The weight inequality itself is not new Lean code.
No claim of formalization of the real-valued envelope sums, sieve,
or all-input asymptotic theorem. No reuse of an admitted spec.

**Single remaining global wall:** either prove the uniform owner
excess plus residual estimate in (3) for all n (positive resolution),
or construct an unbounded sequence with bounded actual middle
(or, more strongly, bounded arithmetic upper envelope). The
quantifier gap and finite arithmetic interface are now bridged;
the uniform number-theoretic estimate is not.
