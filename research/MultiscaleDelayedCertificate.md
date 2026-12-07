# Multiscale delayed-prime prerequisite certificate

2026-12-07. Written mathematical reduction building on PR #10 and
ReciprocalSelbergBlockers.md. No new lower-sieve theorem, priority,
pointwise-divergence proof or Lean certification claimed.

## 1. Work in the quotient time of a delayed prime

Use either greedy convention. Let a(p)>0 be the selected owner of prime
p<n. Let r_p be the least positive residue of n modulo p, in [1,p].
If a(p)>2Hp for an integer H>=2, then every offset

    d=r_p+kp, H<=k<2H,

is positive, less than a(p), and less than n. It must be rejected by
some prime q!=p acquired strictly before d. The positive quotients
m=(n-d)/p form a consecutive interval of length exactly H.

Fix 0<eta<1/2 and 0<delta<1-eta. Put z=floor(H^eta), K=H^(1-delta).
The classical lower linear sieve (as in PR #10) gives at least
c_eta H/log H values with P^-(m)>z, uniformly in the starting point,
for sufficiently large H. Every such incidence has an earlier q>z
dividing m, because p is not yet used. Choose one such blocker.

## 2. Medium/large dichotomy with a constant reciprocal threshold

Let B_mid be the distinct primes z<q<=K acquired before 2Hp.
For fixed q in this range, m/q over the q-divisible quotient hits
ranges through a consecutive interval of length <=H/q+1.
Every counted m/q is z-rough. Choose the Selberg cutoff
w=floor((H/q)^min(eta/2,1/4)); for large H this lies in [2,z].
The reciprocal interval bound in ReciprocalSelbergBlockers.md gives

    # rough hits blocked by q <= C_eta,delta H/(q log H).

Indeed H/q>=H^delta; the main term has log w comparable to log H
and the w^2 error is uniformly absorbed. The same upper bound holds
if the actual interval has fewer than H/q+1 terms.

Thus, with a fixed epsilon=c_eta/(2 C_eta,delta)>0, either

    sum_{q in B_mid} 1/q >= epsilon,

or at least (c_eta/2) H/log H of the rough hits require a chosen
blocker q>K. Each such q can hit at most ceil(H/q) <= H^delta+1
values in this quotient window, independently of its owner.
Consequently the second case requires at least

    c'_eta,delta H^(1-delta)/log H

distinct large blockers. In the second case every owner is before
2Hp, and a single owner can supply at most log n/log K such primes,
since their distinct product divides its positive translate (or n
for initial zero). Hence the count of owners including zero is at
least c'' H^(1-delta)/log n. This does not alone give a divergent
greedy reciprocal weight: owners can be late and shared.

This is stronger than the raw prerequisite count in PR #10:
small/medium blockers must carry a constant reciprocal mass, not
merely Omega(1/log H) when the large-blocker alternative is absent.

## 3. Share-aware simultaneous version

For P>=2 let U be any set of primes P<=p<2P with a(p)>2Hp.
Use the above p-dependent window for every p. All offsets are in
[PH,4PH), so all assigned primes q are acquired before 4PH.
Let B_mid and B_large be the acquired primes in the corresponding
ranges at that time. The medium incidence total is at most

    C |U| H/log H * sum_{q in B_mid} 1/q.

The same constant threshold therefore forces Omega(|U| H/log H)
large incidences whenever the shared medium reciprocal mass is small.
For each fixed q>K, its assigned incidence count I_q satisfies

    I_q <= |U| ceil(H/q),
    I_q <= (floor((4PH-1)/q)+1) floor(log n/log P).

The second bound counts distinct offsets divisible by q in their
envelope, times the maximum number of distinct prime factors >=P
in each positive translate. If pq>n, that pair cannot contribute.
These bounds require no independence.

There is a further sieve saving in the second bound. If P>z, every
assigned offset satisfies (n-d)/q z-rough: it equals p*(m/q), and
both factors are z-rough. For fixed q the quotient ranges over a
consecutive interval of length at most T=ceil(4PH/q). Select
w=floor(min(z,T^(1/4))). For w>=2, section 1 of the preceding note
bounds the distinct assigned offsets by T/log w+w^2. Always also
retain the exact raw count bound above. For T small or z<2, use raw
count only. Multiplying the improved distinct-offset bound by
floor(log n/log P) gives a second independent cap; take the minimum
of all available caps, not their sum. This is a direct two-sided
use of the same interval Selberg bound.

## 4. Logarithmic scale charging

Let H_j=2^j for j in a finite set J, all sufficiently large to use
section 2, and fix U with every owner later than 2H_j p for all j.
Write J_good for the scales whose shared medium reciprocal mass is
at least epsilon. For a fixed q, membership in the medium range
floor(2^(eta j))<q<=2^((1-delta)j) implies

    log(q)/((1-delta)log 2) <= j < log(q)/(eta log 2).

The floor condition is equivalent to 2^(eta j)<q since q is an
integer. Summing 1/j over this interval is at most
C_eta,delta=1+log((1-delta)/eta), by comparison with the integral
(start at the least integer in the interval).
Because owners are unique and the acquired sets lie in the common
prefix before 4P max(H_j), interchanging finite sums gives

    epsilon sum_{j in J_good} 1/j
        <= C_eta,delta sum_{q acquired before 4P max H_j} 1/q.

For all other scales, the large-incidence certificate from section 3
holds. This gives an explicit necessary multiscale alternative:
a persistent delay either consumes reciprocal prime mass across
logarithmic quotient scales or produces large-blocker incidences on
a weighted set of exceptional scales. It is valid also for singleton
U. A proof that the large-incidence alternative is too costly along
a bounded-W sequence is still absent. The total available prime
reciprocal mass itself can grow like log log n, so the displayed
inequality is not a contradiction.

## 5. Finite test and scope

scripts/check_delayed_cover.py exhaustively builds both greedy owner
maps for 3<=n<=768, uses six P bins and six H scales, and checks the
causal witness, exact per-p spacing, two-prime incidence caps, and
roughness after division by q when P>z.

Observed local result: 6,632 nonempty delayed-prime windows;
57,592 rough prerequisite incidences; zero reused-blocker incidences
under the deterministic least-prime assignment in this small range.
The last figure is a coverage limitation, not evidence that reuse
is impossible. The numerical test does not validate asymptotics,
the lower sieve, or the Selberg cutoff estimates.

Sources and limitations:
- https://github.com/Svyable/erdos-460/pull/10
- https://github.com/Svyable/erdos-460/pull/11
- https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/SelbergSieve.lean
- https://ford126.web.illinois.edu/sieve2023.pdf (classical lower linear sieve)
The new inequalities are written mathematics only; no independent
review, Lean audit, or full pointwise solution is asserted.
