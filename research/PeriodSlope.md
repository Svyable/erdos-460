# Primitive period slopes: global noncoincident target codegree

Status: locally certified finite arithmetic, not a solution of #460.
Parent #207 pinned at b640ffac1fcdbb610777de90ce85519a523fd729.
Import actual OwnerCuts.Legal and Acquisition.Ledger; neither definition
is changed. Compared against #170 seed retirement, #187 multiplicity,
#197 quotient adjacency, #202 rough quotient capacity, #203 shifted
gcd buckets, #207 short-period core and #191 gap-window bounds.
No priority or comprehensive literature-duplicate claim.

For one endpoint n, fix actual labels q,s with the same owner b.
A late target prime p has legal rows (p,i),(p,j), with valid slots
i,j<J, J<=Z, and hit<tau(p). Use R>0. The exact positive periods are
k=(hit(n,p,i)-b)/q and l=(hit(n,p,j)-b)/s. Legality gives q,s>Z,
Rq<p, Rs<p, and the slot bound implies k,l<p.

Let g=gcd(k,l), u=k/g, v=l/g. The two exact identities imply
kq-ls=(i-j)p in signed notation. Thus g divides p*(i-j).
Since 0<g<p, gcd(g,p)=1, so g divides i-j; for distinct slots g<J.
Cancellation yields

    |u*q-v*s| = p*|i-j|/g.

If the same primitive pair (u,v) occurs for another distinct
late target prime r, then p*r divides this same gap. For i!=j,
the gap is positive and <=p*(J-1), contradicting r>J.
This proves global slope injectivity for noncoincident common
targets, even across different target blocks. Neither H<P^2 nor
H<q*s is required in the final noncoincident result.

For positive period caps U,V, the slopes inject into
[1,U] x [1,V], hence at most U*V distinct noncoincident common
targets. This is global_noncoincident_codegree. The earlier
same_owner_codegree version excludes coincident hits automatically
when H<q*s and H<P^2, with targets >=P and hits<=H.
The separate equal_offset_product theorem explains the exact
zero-gap branch: q*s divides n-b and q*s<=k*q when q!=s
and k*q=l*s. No fabricated edges or fixed blocker assignment.

At n=274, q=7,s=13 share actual owner 1, J=Z=4,R=1.
Targets p=17 and r=19 remain unacquired through offset 53.
The first uses slots 2,3 and periods 5,4; the second slots
0,1 and periods 1,2. Both genuine distinct slopes are certified.
At n=865, q=2,s=3 share owner 1, J=Z=R=1. Targets 11,13
are late at offset 7 and both have legal cofactor blockers 2,3
in slot 0. Both have periods 3,2; the slope repeats because
the hit is coincident. Here 7>=2*3; retaining the nonzero
condition is essential. These are actual ledger fixtures, not
arbitrary assignment graphs.

## Written possible next bridge and limitation

For a target block (P,2P] and slot window J, use U=floor(2JP/q)
and V=floor(2JP/s). The new bound controls shared noncoincident
target neighborhoods of a label pair at one actual owner by UV.
One could combine it with pair-count or second-moment bounds
on the target-projected owner graph, retaining zero-gap
multiplicity separately using q*s divisibility of the offset
gap and a distinct-target divisor budget at each shared offset.
No such aggregate saving is asserted here. In particular
a row can have a singleton legal label, a single label can
have high degree, and large U,V can make the rectangle bound
weak. The theorem does not bound all repeated demand or imply
a small owner-cut deficit. The exact missing implication is
still an o(log n) core mass bound on every hypothetical
unbounded sequence with full anchored S(n)<=C, conditional
on the separate written Omega(log n) supply from #170/#207.
The same n and the original full cost must be retained.
No unconditional divergence or bounded full-cost subsequence.

## Reproduction

Lean 4.36.0, warnings fatal, four-module standalone closure.
Source c876298f2e8c7d42c87e07597d0c11de16477632,
blob 0949ca39f6d4a32dd94fa9ca31d5309075f6dc67.
Fresh clean checkout f00db1bf865af3e91a4af726cbb5d38a54fb02b8
passed exit 0 with exact imported blobs 8f72fe48981c6466fd41659726ad9fea33f56ea1
(AcquisitionFixedPoint), 9d75bc4bc9282acefff5fa243ea87c29263f85be
(SeedRetirement), aab46684351c66000e2b2bab5d1a4806e0fdbb06
(OwnerCuts). Twenty named axiom reports use only
propext, Classical.choice and Quot.sound. No admissions/custom
axioms/native_decide. Earlier elaboration failures repaired.
No full Lake build, separate leanchecker replay, independent
referee review, merge or external submission.

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o SeedRetirement.olean SeedRetirement.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o OwnerCuts.olean OwnerCuts.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true PeriodSlope.lean
    python3 check_period_slope.py
    python3 -O check_period_slope.py

Both Python modes passed 899 anchors, 2293 bundles, 3945
comparisons, 268 short-window codegrees, 613 global codegrees,
759 coincident cases, 1534 noncoincident cases. Explicit
actual-history controls for n=274 and n=865. No minimality
claim for either fixture. Exact replay is of the source commit
before this documentation-only addition.
