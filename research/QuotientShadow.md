# Quotient shadows: arithmetic packing and acquisition deadlines

Status: **Lean-certified finite theorem and written analytic obstruction**.
No full divergence, new asymptotic lower bound, novelty or registration
claim. No external submission, issue, contact, or merge.

## Scan / specification / pin

Branch research/460-quotient-shadow starts at PR66 head
99480cc54aaf77c80952e0bccfaffcd8ac86f0d6. PR66 was observed unchanged.
The parent preserves the PR43 middle-band and PR44 covariance scopes.
Read the actual Greedy definition in OwnerWall.lean, the all-input
owner-excess obligation in OwnerWall.md, Middle.md at PR43 head
72e67ff67ed28a400afadac8103fb898c4b7a89d, ReflectionDescent.md (PR33),
and the short predecessor budget / anchor-only counterexample in PR59.
The earlier results already use descending prime-owner forests and local
predecessor injection; this burner changes coordinates to integer quotients
and certifies a global injection across distinct factors and owners.
No claim of exhaustive duplication or mathematical priority audit.

Use the same strict anchored Greedy predicate from OwnerWall.lean.
B(n) consists of selected positive offsets 0<a<n. The anchor is offset 0.
Fix D with D^2<n. Let a in B(n), 0<a<=D, and let d>1, d<=D divide n-a.
All nonunit divisors are allowed, including composite ones.

## Define / attack

Let m=(n-a)/d. For 1<=j<=floor((a-1)/d), put r=a-d*j.
Then 0<r<a, n-r=d*(m+j). The offset r is rejected since it
shares d with a later selected mark. Because d divides that later
mark, d is coprime to the anchor and every earlier selected mark.
Consequently d can be stripped from the rejection test:
there exists an actual earlier owner b (either anchor 0 or selected)
and a common divisor q>1 of m+j and n-b with

    b<r, q<=r-b, gcd(q,d)=1.

The divisor q in Lean is a gcd, not claimed prime. Taking any prime
factor gives a prime witness with the same bound and coprimality.
No tie-breaking or favorable blocker assignment is needed.

Since d<=D, r<D and D^2<n, m+j>=D>r. A prime quotient would have no
nonunit divisor <=r. Thus every integer in the open interval

    ( (n-a)/d, n/d )

is nonprime (indeed composite for a nonempty shadow). Its exact length
in integers is floor((a-1)/d). The first residue n mod d is nonzero;
if d<a, the first quotient floor(n/d) has a divisor >1 and <=n mod d,
coprime to d.

**Global arithmetic packing.** For distinct d<e<=D, if both
n-D<d*x<n and n-D<e*y<n, then y<x. Otherwise x>=D and
e*y >= (d+1)*x = d*x+x > n-D+D = n. Thus quotient shadows for distinct
factors cannot overlap even across different selected owners.
Each nonunit factor has at most one owner by the actual greedy
pairwise coprimality. This proves that the explicit concatenated
list of all earlier quotients, indexed by any duplicate-free list
L of valid (a,d), is duplicate-free. Every element is nonprime
and in [D,n). The exact certified inequality is

    sum_{(a,d) in L} floor((a-1)/d) <= length(C)

for any finite list C containing all nonprime integers in [D,n).
The constructed shadowPool is itself duplicate-free and has length
equal to the sum on the left. Thus no multiplicity from different
prime or composite factors is silently charged to one quotient.
The global count using all composites in [D,n) is too loose to
prove the desired uniform reciprocal estimate; one needs a useful
localized bound for these particular reciprocal windows.

**Acquisition deadline.** If a known owned factor d has a positive
candidate offset r=n-d*k and k has no divisor q with 1<q<=r, then
a<=r. For d<=D and a<=D a prime quotient k suffices. This is a
one-way bound: actual greedy acquisition can occur with a nonrough
quotient. The certified concrete counterexample is n=68, a=5, d=7,
k=9, first residue 5. The selected mark 63 has factor 7, although
its quotient has divisor 3<=5. Do not reverse the deadline implication.

## Concentrate: kill an owner-blind quotient-supply shortcut (written)

Could one prove that almost every prime (in reciprocal mass) has a
rough quotient in its first K=o(log log n) positive hits? If so,
one might bound acquisition delay without using owners. This is false.

Here is a first-principles average obstruction, not a pointwise
greedy estimate. For a large integer X take n uniformly in [X,2X),
primes p in ((log(2X))^3,X^(1/4)], z=floor(sqrt(log X)), and a
positive integer K=K(X)=o(log log X). Let M=prod_{s prime<=z}s,
V=phi(M)/M. Elementary product bounds give M<=z^z=X^o(1) and
V<=1/sum_{j<=z}1/j=O(1/log z): the inverse Euler product includes
all integers <=z. All logarithms here are natural.

Write r=n mod p and u=floor(n/p). The fraction of n with r<z is
<=z/p+O(z/X), including the anchor-owned case r=0.
Otherwise the first K hits are r+j*p, 0<=j<K, all positive and
below sqrt(n) for large X. Their quotients are u-j. If one is
rough at its actual offset, it is coprime to M. For fixed j, the
u values lie in an interval of length <=X/p+2; each u arises from
at most p inputs n. Counting residues modulo M gives an upper
fraction V+O(p*(M+1)/X) of n with gcd(u-j,M)=1. The union bound
therefore gives, uniformly in the specified p,

    Pr(r<z or one of the first K quotients is rough)
       <= z/p+O(z/X)+K*(V+O(p*(M+1)/X)) = o(1).

Summing with weights 1/p does not use independence. Hence there
exists n in [X,2X) for which the reciprocal-prime mass of those
with r>=z and NO rough quotient among the first K hits is at least
(1-o(1)) times the total mass of the specified primes. By the
standard prime reciprocal estimate (Mertens), that total mass is
(1+o(1))*log log X. This produces an unbounded sequence of inputs
and disproves an owner-blind o(log log n) bound on this bad-prime set.
Even testing rough quotients, rather than only primes, does not repair
that shortcut. This analytic argument is written only; it does not
say these primes actually have late owners, are assigned witnesses,
or even have owners inside the strict middle. The latter restrictions
are exactly where genuine greedy information is needed.

## Reduce / queue

The preceding negative result does NOT refute PR66's sufficient
owner-excess lemma. We now have a deterministic necessary condition
for delay in actual owner assignments, stronger than just the
prime-owner forest, including composite divisor shadows and their
global nonoverlap. The strongest next dependency is to use actual
chronological blockers to price the sum of reciprocal masses of
late acquired primes, not to bound the prevalence of composite
quotients over all primes.

For the precise all-input target of PR66 set Y=ceil(log n),
D=floor(sqrt(n-1)), and use exactly its qualifying distinct assigned
prime sets at each a. For a threshold K(Y), split p at that owner into
a<=K*p and a>K*p. If the former has at most L primes, its total load
is <=K*L/a. More generally the excess above K*L/a is at most the
reciprocal mass of delayed primes plus K/a times the positive excess
of the count of nondelayed primes above L. Taking K=L=floor((log Y)^(1/4))
would have K*L=O(sqrt(log Y)), as required by the preceding conditional
transfer. Need an actual witness assignment making the sum of these
two exceptional costs o(log Y) uniformly for all n. Quotient-shadow
packing constrains the first cost, but supplies no such weighted
bound. Multiplicity is the separate second cost. Alternatively any
proof of the original uniform owner-excess estimate suffices.
The prefix-cover lower bound and uniform sieve inputs remain written.
No certified reduction of the full conjecture is claimed here.
No implication to a bounded primorial subsequence is claimed.

## Certification / replay

Lean toolchain 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
as in parent check); use the pinned parent OwnerWall.lean.
First source commit 4662a3921f44a4f42478d69ac6775a48369a739e;
strengthened proof commit 2cdd34dfc771a1dd14b40ca1e358d4a65ac7b5d5.
Final proof-only check ran with warnings as errors, exit 0.
21 named axiom audits all subsets of [propext, Classical.choice,
Quot.sound]. No sorry, admit, custom axioms, or imported admitted
specifications. Initial failures included implicit arguments in
omega and projections of ordered pairs; repaired with explicit
arguments and dsimp. Source SHA256:
e6d15965670a8687774deb9f7c1be19be876bb3314352b1602ccea53d22a5ac6.
Git blob 0e5037384a848085cae54ee063dfca19d8ccc023 matched the checked
local source and committed GitHub blob.

Reproduce in a checkout of this branch:

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o OwnerWall.olean OwnerWall.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true QuotientShadow.lean
    python3 -O quotient-shadow-check.py

Independent exact Python arithmetic replay (no assert stripped by -O):
all anchors n=2..5000, six primorials through P(19).
5,005 anchor cases; 49,448 owned factor incidences (11,176 composite
factors); 13,783 nonempty quotient blocks; 22,429 distinct shadow
points within their respective anchors, of which 14,117 had earliest
anchor witnesses and 8,312 earliest positive witnesses. At P(19)
388 shadow points, 367 earliest anchor witnesses and 21 positive.
All checked: integer equations, complete greedy scan by gcd,
nonprimality, no duplicate quotient, ordered blocks, actual earlier
gcd witnesses, first residue and rough deadline. Prompt nonrough
fixture (68,5,7,9) rediscovered. No full Lake build or independent
mathematical referee review. Python replay is not an asymptotic proof.
