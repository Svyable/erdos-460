# Unified causal owner-cover certificate

2026-12-07. Integration of the relaxed lower-sieve supply (PR #10),
reciprocal Selberg block capacities, multiscale delayed covers, and
semiprime deadlines (PR #11). This is a written reduction plus a finite
integer certificate regression. It does not solve pointwise divergence,
certify a new Palomar result, or establish priority.

## 1. One set of owner columns, one budget

Fix n>=2, either initial convention b, and the actual positive selected
offset set S. Its weight is W=sum_{a in S}1/a. Every prime p<n is
acquired exactly once (possibly at zero). Call its owner a(p).

Let E be any superset of S inside {1,...,n-1}. It may be restricted by
proved acquisition deadlines, hypothetical delays in a contradiction
argument, and exclusion of positive offsets sharing an initial prime.
For each positive demand offset d<n not already blocked at zero, put

    C(d) = {a in E : a=d or (a<d and gcd(n-a,n-d)>1)}.

The actual S intersects every C(d): if d is selected it covers itself;
otherwise greediness supplies an earlier positive blocker. For any
finite collection T of such demands, any nonnegative real y_d with

    sum_{d in T : a in C(d)} y_d <= 1/a   for all a in E

gives the unconditional (or explicitly conditional) lower certificate

    W >= sum_{d in T} y_d.                         (UC)

Proof: each demand is covered at least once by S. Sum its nonnegative
mass over the selected covering columns, interchange finite sums and
apply the per-column budget. Alternatively assign each demand one actual
owner and bound each assigned fiber by the full column load. The
assignment never has to be computed to construct or verify the dual.
A positive demand can appear only once in T; if two research routes
give it charges, add the charges in its y_d and check the same budget.
It is invalid to add independently certified lower bounds on W without
rechecking their combined owner loads.

This is weighted set-cover duality applied to the causal offset graph,
not a new general optimization theorem. All offsets and columns can
be derived from n without computing the greedy set; using actual delays
is permitted only in a separately labeled conditional diagnostic.

## 2. General deadline, not only semiprimes

Suppose p divides n-d and every other prime factor r of n-d satisfies
r>d. Then a(p)<=d. If p were acquired later, d could not be selected,
and any earlier blocker would have to be a distinct r<=d: r divides
the positive gap d-a, including a=0. Contradiction.

In particular this proves the semiprime deadline for n-d=pq and q>d.
More generally if no prime factor of n-d is <=d, the offset is forced
and all its primes are acquired there. If exactly one prime factor is
<=d, that prime must be acquired by d. Repeated powers do not matter.
For each prime p<n let U(p) be the earliest such arithmetic deadline
(or n if absent). Every allowed positive owner a of p satisfies a<=U(p).
These deadlines do not depend on the observed greedy process. The BHP
bound from SemiprimeDeadlines.md provides another valid upper deadline;
take the minimum with U(p) whenever its hypotheses hold.

A delayed assumption a(p)>=L(p) also forbids a<L(p) when p divides
n-a. For a demand with d<L(p) and p|n-d, self-selection and earlier
p-owners are forbidden. Every remaining covering a is strictly earlier
and shares a different prime q dividing (n-d)/p. Its gap gives the
stronger exact deadline a<=d-q. If a cofactor is z-rough, q>z. If its
only eligible distinct prime is q, all incident demands can be charged
to the same q once, using the earliest d-q. For q>sqrt(n), distinct
such primes cannot share an owner, recovering and strengthening the
previous distinct-large-prime certificate.

A singleton C(d)={a} forces a in S, without knowing S. Delete every
other column sharing a prime with this forced owner. A simultaneous
one-pass deletion using all singleton demands is sound by pairwise
coprimality. Rebuilding singletons until closure can effectively replay
the greedy process; we use just one pass in the experiment, and do not
present it as a new asymptotic argument.

## 3. Put the sieve estimates into the SAME owner budget

For a direct relaxed-rough block X<=d<2X, with cutoff X^theta and
a fixed candidate owner a, include the self hit if present. Every
strictly later hit it can cover has a prime q|n-a, q>X^theta, with
d-a a positive multiple of q. The number of these hits is at most
the sum, over such q, of the reciprocal Selberg interval bounds on the
quotient (n-d)/q. From ReciprocalSelbergBlockers.md the per-q bound
is O_theta((X/q+1)/log(2+X/q)) when q<=2X; no hit is possible when
q>=2X. Dividing by X gives the earlier harmonic load bound.
Use the exact intersection with C(d) where available, not a sum of
separately normalized lower certificates.

For a delayed-prime window U of primes P<=p<2P and H quotient
steps, suppose all a(p)>2Hp. Let I be its rough prerequisite
incidences (p,d), where z=floor(H^eta), d=r_p+kp, H<=k<2H.
All such hits have the same earlier-owner constraints in section 2.
Remove the zero-blockable demands if b includes zero. Let I_a be
the number of remaining incidences whose d is covered by candidate a.
For each q|n-a, q>z, use the smaller of the two upper bounds in
MultiscaleDelayedCertificate.md:

  - the sum of the per-p quotient Selberg counts (and raw spacing);
  - the number of distinct q-divisible hits in the offset envelope,
    bounded by the reciprocal Selberg estimate when P>z, times
    floor(log n/log P).

Exclude p=q, and impossible pq>n pairs; enforce a<d and a<=d-q.
Summing over q gives an upper bound on I_a; this overcount is safe
because it is an upper bound, not a lower bound. If several incidences
share d, their proposed nonnegative charges must be aggregated into
the same y_d. For example, if each incidence in a window has charge
t, then its total contribution to the column a is t I_a, not t times
a count of distinct offsets. The direct blocks and delayed windows
can now be mixed with any nonnegative coefficients, as long as the
sum of their column loads, including self hits, is at most 1/a.

The lower linear sieve supplies many rough incidences before removal
of zero-blockable hits; any use of this supply must separately bound
those removed hits. The upper Selberg sieve supplies upper bounds
on column load, never a lower-sieve theorem. Medium/large dichotomies
and near-cutoff exclusions from the earlier notes remain valid
local inputs; this is the common accounting inequality they must
satisfy, rather than parallel estimates that double count owners.

## 4. Optional stronger dual: prime prices

Every prime p<n not initially used has exactly one positive owner.
Let F be that prime set. For arbitrary signed real prices lambda_p,
one may replace the column constraint by

    sum_{d : a in C(d)} y_d + sum_{p in F, p|n-a} lambda_p <= 1/a.

Summing over S proves

    W >= sum_d y_d + sum_{p in F} lambda_p.

Zero-owned primes are excluded. This combines the causal coverage
inequalities with exact prime reservation. Negative prices are
allowed precisely because each prime is counted once, not merely at
most once. This stronger dual is a written consequence; the current
script tests the zero-price specialization only.

## 5. Exact finite regression and a real obstruction

scripts/check_owner_cover.py constructs all demand/owner columns,
then increases a demand's dual mass by the minimum remaining budget
of its candidate owners. Integer units are 2^-40; capacities are
floor(2^40/a). A separate pass verifies every column inequality.
The greedy map is used only to validate unconditional certificates
and to generate explicitly conditional delay scenarios.

Observed local run, both conventions, n=3..512 and 768, 954, 1024,
2048, 4096: 1030 inputs, 223702 demands. Unrestricted dual exceeded
the rounded forced-rough baseline on 1016 inputs; minimum ratio to
the actual weight 0.980758438. Unconditional arithmetic deadlines
removed 167331 owner columns (summed across inputs); the strengthened
dual matched the rounded greedy weight on 1029/1030 inputs.

The exception is n=954 without initial zero. Candidate owner a=19
has translate 935=5*11*17. The actual future selected owners of 5
and 11 occur at 29 and 41; their reciprocal sum exceeds 1/19.
Thus the proposal to charge every selected demand its full weight
fails on this column. The ascending dual heuristic falls short by
5600162311/1099511627776 (about 0.0050933). This is not a counterexample
to the optimal LP dual. Offset 2 is independently forced by a singleton
demand and its translate 952 contains 17. The one-pass conflict filter
removes column 19, repairing the finite obstruction. After this
filter all 1030 rounded weights matched exactly. The conditional
delay heuristic separately improved the pre-filter result at one input;
it is not part of the unconditional lower bound.

These checks are finite evidence only. In particular matching rounded
greedy values does not imply equality of the optimization relaxation
for all n or any divergent lower bound. The cost of the finite
certificate need not beat directly running the greedy algorithm.

## 6. Aligned frontier

A proof of full pointwise divergence now needs a uniform family
of feasible combined charges with total tending to infinity, for all
sufficiently large n in either convention, or a contradictory bound
on hypothetical bounded-W sequences. The arithmetic deadlines,
one-pass forced-owner exclusions, prime prices and Selberg loads
are exact ways to restrict that search. No uniform choice is proved.
The best next mathematical target is an explicit analytic dual
using several disjoint logarithmic scales and the signed reservation
prices, not just an optimized numerical certificate.

Dependencies: PR #10 https://github.com/Svyable/erdos-460/pull/10 ;
PR #11 https://github.com/Svyable/erdos-460/pull/11 ;
Tau Ceti release e0e414ce57522ba17560057ad0d7f2edab91bf0c.
Existing root toolchain, Comparator statements and registry scope
are unchanged. The new Lean finite statements require CI; the
analytic bridge and signed-price extension are written only.
