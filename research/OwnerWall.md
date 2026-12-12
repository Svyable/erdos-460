# Second window and the owner-budget wall (Erdős 460)

**Status:** finite Lean-certified lemmas, exact replay, and written analytic
reductions. No full divergence, bounded primorial subsequence, novelty or
registration claim. No external submission, issue, contact, or merge.

## Pin and scope

Requested main: 2dd20eeff17a6455433680dd3c74eb99b758ef57.
PR #43 requested 4615315803303240d40ed0b18f5d8ad61520fbdc;
observed live head 72e67ff67ed28a400afadac8103fb898c4b7a89d (one commit ahead).
The comparison reports changes only to middle.yml, Middle.lean, and new
Middle.md and verify_middle.cpp. Escape.md, EscapeCore.lean and escape.py
have identical Git blobs at the two heads. PR #44 observed head is exactly
4f6aea1b7b177bd998f472df5226fff229e75773. Its bracket concerns a profinite
covariance model, not the deterministic middle. Neither PR is overwritten.
This branch is based on the observed #43 head. Source commit
549c8e1b94ad960990379d305da4c02cad0700b4; replay commit
bb071a7c24098799a3b3e5ca8e55b876d152fc66.

Use strict offsets 1<=a<n, anchor 0, B(n) the increasing greedy scan.
W_n(I)=sum over a in B(n) intersect I of 1/a.
D=floor(sqrt(n-1)); the middle for primorial n=P(Y) is Y<a<=D.
The source's written shift and uniform tail give the two winning shapes:
bounded middle along an unbounded primorial subsequence refutes divergence;
a lower bound tending to infinity for ALL sufficiently large n proves it.
Divergence on primorials alone is not enough. No rough/proper labels are
transported across the shift. No unrestricted sum is used.

## 11–16: shell prices do not close a growing band

Use the written uniform admissible-shell estimate in Escape.md:
W((A,2A])=O(1/log A). Summing its tail expression on (Y^j,Y^(j+1)]
costs O(1/(j log Y)+log((j+1)/j)). A fixed number of such blocks has
bounded total price. The bound obtained for the first J blocks is
O(log(J+1)), not O(1) uniformly for growing J. In particular the logarithmic
part telescopes for ANY partition of the same contiguous interval:
log(log A_last/log A_first). Merely regrouping this bound cannot give a
summable price over a band with unbounded log-ratio.
For n=P(Y), log n is comparable to Y; the full middle reaches j of order
Y/log Y. Discarding the tail a>=n^theta for a fixed theta>0 costs O_theta(1)
and leaves a growing initial band. The O(1) growing-batch hypothesis is
neither proved nor disproved by this calculation.

## 21–25: exact second window and CRT compatibility

If n is a multiple of P(Y), anchor eligibility implies all prime factors
of a>1 exceed Y. Consequently a<=Y^j implies at most j-1 prime factors
counted with multiplicity (j>=2). In particular primes only through Y^2,
prime or semiprime through Y^3, at most three factors through Y^4.
Extra prime factors of n can exclude some of these.

Let even n have least omitted prime q. For 1<a<n and a<=3q:

    a in B(n) iff gcd(a,n)=1 and gcd(a-1,n-1)=1.

Proof: an eligible nonunit earlier b is at least q, and both a,b are odd.
A common divisor r>1 of their marks is coprime to n, hence r>=q and odd.
It divides (a-b)/2<=q. Equality forces r=q=b, but then r divides n,
a contradiction. This proves the iff by the actual greedy acceptance
rule, including the always-selected 1. The core-only Lean predicate
Greedy spells out that rule, with no assertions outside (0,n).
It uses the explicit equivalent minimum-eligible-integer condition
(all integers 1<r<q not coprime to n); the equivalence with least omitted
prime is the elementary prime-factor argument above.

For anchor-eligible a, a conflict with 1 is exactly
a=2r+1, r>=q prime, r|n-1. Indeed the gcd divides (a-1)/2, and is at
least q, while (a-1)/2<2q. Hence the gcd equals that half; it is prime
because it is <q^2 and has no factor below q. Lean proves the gcd/divisor
half-gap statement, without the prime-factor terminology.
For q>=5 the only eligible nonunit offsets through 3q are primes;
for q=3, 9 is also eligible and accepted if in range.

Sharpness: n=14, q=3, offset 11 passes anchor and owner 1 but mark 3
conflicts with offset 5 (mark 9). Greedy prefix through 11 is {1,3,5,9}.
The arithmetic witness is Lean-decided; the greedy scan is replayed.

Fix any #43 first-window residue assignment (all primes q<=p<2q
accepted, rough/proper mask prescribed by its residues).
For a prime a in (2q,3q], acceptance is independently prescribable
except that a=2r+1 with r>=q prime and the already fixed residue
n mod r=1 is forced rejected. These are the only compatibility constraints:
set n mod a=2 for desired acceptance, 0 for desired rejection;
the old residues determine all possible owner-1 collisions, since
r=(a-1)/2<2q. CRT extends the old prescription and gives infinitely
many starts above 3q. For q=3 keep the forced extra offset 9.
Choosing a nonzero residue at a forced zero cannot rescue it.
This is a written CRT corollary of the certified finite rule, not
a formalized CRT theorem. No statement is made beyond 3q.

## 31–35: kill the raw per-owner harmonic budget

For any n, define o_n(p) as the first selected offset a>=0 whose mark
n-a is divisible by p, or undefined. Pairwise coprimality including
the anchor makes an owner unique. For a positive owner a and a prime
p it owns, define

    R_(a,p)(I)={d in I: a<d<n, gcd(d,n)=1, d=a mod p}.

These are all rejected (not necessarily uniquely by p).
The anchor-eligible rejected set is the union over positive owners
and their primes. Its exact weight is the sum of 1/d over this union;
the prime-wise sum counts each rejected d once per blocking prime,
not once per owner or once per rejection. The anchor-blocked offsets
are separate (gcd(d,n)>1). An intersection for two distinct primes
lies in a single CRT class modulo their product and above both owners;
in (A,2A] its cardinality is <= A/(p r)+1. One owner may own multiple
primes and one rejection may have multiple blockers.
The exact replay below measures this multiplicity, without assuming
unique blockers.

**False uniform bound:** the weight of anchor-eligible offsets in the
strict middle rejected by a given positive owner is at most C/a, with
absolute C. Even a single prime at that owner defeats it.

Simple certified family: n_k=8*16^k. Offset 3 is accepted, p=5 divides
n_k-3, and every d=3+10t<n_k, t>=1, passes the anchor and is rejected
by owner 3 through p=5. The theorem many_middle_blocks proves that for
each T one can choose k with all t=1..T in the strict middle (2,sqrt n).
Their harmonic weight is >= (1/13) sum_{t=1}^T 1/t, which is unbounded.
The individual acceptance/rejection and square-cutoff quantifiers
are kernel-certified; the harmonic lower bound is elementary written
math. No conclusion about the total SELECTED weight follows.

**Stronger written counterexample with growing Y and small modulus cost.**
For every sufficiently large integer Y take P=P(Y), q the next prime,
p the following prime. Choose t_0 in [1,p-1] satisfying
P*t_0=q mod p. Set t=t_0 unless q|t_0, in which case t=t_0+p.
Then t<2p=O(Y) by Bertrand, p and q do not divide n=tP,
and n=q mod p. Thus q is the least omitted prime and is accepted.
Its mark owns p. In the middle, every d=q+pj with gcd(d,n)=1,
j>=1, is rejected by q. This is an actual family of starts with
log n=log P(Y)+O(log Y), not merely a huge CRT extension.

Put delta=phi(n)/n. Since t=O(Y), it adds at most one distinct prime
above Y for large Y. Mertens gives delta >> 1/log Y, and Chebyshev
gives log n comparable to Y and omega(n)=O(Y/log Y). Because p is
coprime to n, for each divisor s of rad(n), exactly one j residue
mod s solves s|q+pj. Inclusion-exclusion on any interval of J
consecutive j gives J*delta+E with |E|<=2^omega(n).
For dyadic J>=n^(1/8) and q+p(2J-1)<=D, this count is >=J*delta/2
for large Y. There are >> log n such disjoint blocks.
The reciprocal weight in each is >=delta/(4p) because q<p.
Consequently the blocked weight is >>1/log Y, and multiplying by
the owner offset q gives >>Y/log Y, which tends to infinity.
This refutes a uniform raw blocking budget even on n=tP(Y) with
t=O(Y) and with only the strict middle counted. It is NOT a
counterexample on n=P(Y) itself, NOT a lower bound on all selected
weight, and does NOT force an arbitrary witness assignment to use
this prime rather than another blocker. In particular charging
distinct prime reciprocals once, as Middle.md does, is a different
currency; the simple example charges p=5 at most once.

## Extend the live wall to the all-input quantifier (written, conditional)

This uses exactly the written simultaneous-prefix covering lemma in
the newer Middle.md at 72e67ff, and the written uniform sieve bound.
Neither is claimed kernel-checked. The proof below is a new application
of those premises, not a new independent certification of the sieve.

Let n tend to infinity without any primorial restriction; put
Y=ceil(log n), D=floor(sqrt(n-1)). For every rejected 1<=d<=D,
choose ANY prime witness p|n-d with a unique earlier owner
a in B(n) union {0}, a<d. Then p<=d by divisibility of the difference.
For each a>Y in B(n), a<=D define H_n(a) as the sum of 1/p over
DISTINCT assigned primes p satisfying

    p>Y^3, p<=a*Y^2,
    a<d<=p^((log_2 log_2 p)^4) for at least one assigned use d.

Claim conditional on the two written sieve inputs: for all sufficiently
large n and every witness assignment,

    sum_{Y<a<=D, a in B(n)} H_n(a) >= c log Y

for an absolute c>0. The original Middle.md uses primorials, but this
higher initial prime cutoff removes the need for that restriction.

Proof: start L=ceil(log_2(Y^3)), and repeat K=floor(L*(log L)^4)
while 2^K<=D, then L:=K. At each step use as R the family of primes
actually assigned through 2^K, one residue n mod p per prime.
For every prefix 2^k, L<=k<=K, its rejected d has a witness p<=d,
so all but the selected O(2^k/k) exceptions are covered by this
same family restricted to primes <=2^k. The simultaneous-prefix
lemma yields >=c_0 log(K/L) reciprocal prime mass in (2^L,2^K].
The prime intervals are disjoint; every counted p has a use
d<=2^K<=p^((log_2 log_2 p)^4).
At stopping, final L* >> Y/(log Y)^4, whereas initial L is O(log Y).
Thus the log(K/L) sum telescopes to a quantity comparable to log Y.
No assumption on the prime divisors of n was used.

Discard early owners a<=Y, INCLUDING anchor 0 and owner 1.
Each has at most log n/(3 log Y) distinct factors p>Y^3; their
total reciprocal mass over all <=Y+1 owners is
O((Y+1) log n/(Y^3 log Y))=o(1).
For remaining owners a>Y discard p>aY^2: at each owner this mass
is <=log n/(3 a Y^2 log Y). The sum is o(1) by the uniform shell
bound W_n((Y,D])=O(log Y). This proves the conditional claim.

**Exact sufficient missing lemma (all n).** With the above definitions
and T(Y)=sqrt(log Y), for every epsilon>0 there exists N_0 such that
for every integer n>=N_0 there exists a witness assignment of all
rejected offsets d<=D for which

    sum_{Y<a<=D, a in B(n)} max(H_n(a)-T(Y)/a,0)
        <= epsilon*log Y.

If proved, and if the written covering/sieve inputs are valid, the
finite excess transfer (already in Middle.lean) would give
W_n((Y,D]) >> sqrt(log Y)=sqrt(log log n) uniformly for ALL large n.
This changes the quantifier of the *conditional route*: unlike a
primorial-only divergence result, it would settle the full strict
anchored divergence, hence also the unanchored one via the written
shift. The excess lemma itself is open. The raw blocking counterexample
does not falsify it. A bounded-primorial-subsequence route also remains
open. No candidate bounded sequence has been established.

## Verification

Executed Lean 4.36.0, arm64-apple-darwin24.6.0, compiler revision
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Core-only, no Mathlib/Lake
build required for this standalone file. Initial elaboration errors
(core lacks by_contra and decide cannot solve a free-variable goal)
were repaired using by_cases, simp, and direct divisibility arguments.
Final direct invocation exited 0:

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/OwnerWall.lean
    python3 -O research/owner-wall-check.py

17 axiom audits, all subsets of [propext, Quot.sound], zero admissions
or custom axioms. SHA256 OwnerWall.lean:
8c656925cc592ca8492bee15f75c4cfaac6aafbb561013dea312cd30723beff1.
Git blob e555d71cd3c300c02ebdb65b3ba528e038f18c2f matched locally
and on GitHub at the proof commit. Python SHA256:
9c58b715a70a4fc10828128c0ff1092536314b6e19d7323e2b9a8a901f731c66.
Git blob 1cdeb5e1129e626df3dd408e1ee5e33752d08c74.

Exact source re-fetched by fresh git clone on connected Mac at
bb071a7c24098799a3b3e5ca8e55b876d152fc66. Both commands reran,
exit 0, same hashes and outputs. This is a fresh replay, not an
independent mathematical review by a second researcher.
Original escape.py rerun at matching blob 663f94349d8c2ea8845dd9cd5ca94a47fa0a8d94:
9999 consecutive anchors + 5 primorials; both scans, shifts, 88 masks,
corrected q=3 and strict cutoff controls passed; python -O refused
execution with exit 1 as intended. Original #44 bracket checker at
matching blob 88c8ad3bf1499017c12b47a34e16cb0c067a64a2 passed 3000
antitone and 250 odd trials with python -O. No #44 covariance conclusion
was used. No independent kernel check of its Mathlib source in this run.

New exact replay:
- 24,999 even anchors through 50,000; sharp witness n=14.
- 88 old CRT masks, 1,097 compatible second-window extensions,
  54 forced-zero incidences with nonzero-residue rejection controls.
- Powers of two k=1..6; at k=6, 1,158 eligible rejected offsets in
  the strict middle, normalized raw mass in
  [2167299354051,2167299357525]*10^-12.
- Eight small-multiplier constructions (Y=5..47) via exact
  inclusion-exclusion and exact rational lower bounds, direct
  gcd comparison on smaller blocks. At Y=47, t=26, q=53, p=59,
  26 dyadic blocks, 9,308,274 covered eligible offsets,
  q times raw weight >=1.466751.
- Actual primorial owner-union scan Y=5,11,17,23,29. The two
  independent scans agree through D<=10000. At Y=29, D=80434,
  7,020 anchor-eligible rejections; maximal blocker multiplicity
  five (at 6841). Exact union weight enclosed by
  [387558181551,387558188571]*10^-12; prime-wise sum by
  [523297455058,523297465321]*10^-12. These are bounded finite
  data, not a uniform overlap estimate.

No full Lake build, no new certification of the analytic sieve,
no full literature/priority audit, no solver status change. Next
dependency: all-input distinct-prime owner excess under actual
greedy constraints. Do not rerun the census unless testing a
specific proposed bound or counterexample.
