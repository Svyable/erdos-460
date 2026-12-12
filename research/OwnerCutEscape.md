# Escape from a cut of actual owners

**Status at creation:** Lean candidate pending the dedicated workflow at the
committed head. The workspace went offline before any local compilation.
An independent JavaScript replay passed 699 endpoints, 5,027 admissible
families, including 1,285 with several rows and 50 with a relevant nonempty
cut. The Python replay and independent kernel replay are CI gates.
No claim of a solution of Erdős #460 or of the analytic excess estimate.

## Exact target and source pins

This branch is stacked on #170, commit
deb2c3e28072df1039362bb48830a32bca002c7f. It uses that branch's unchanged
AcquisitionFixedPoint ledger and SeedRetirement module. The canonical agent
guidelines were read at blob 0e9ed03d43828254182649b4f99e02c3832305dd.
Repository license is MIT, copyright Sven Hardy Benson.

The parent reduction needs, on the same endpoints with full strict
selected cost W(n) bounded, a legal assignment whose total normalized
owner excess is o(log n). Its supply theorem uses written analytic inputs,
not a connected Lean proof. This change does not discharge that estimate
and does not replace its endpoints by a density-one set.

## The finite theorem

Let tau be the actual anchored acquisition ledger at n. Suppose p is
prime, tau(p)=b<n, and D>0 is divisible by p. Fix a cut C of owner times
and a rewind limit t with tD<b. Put H=b-D.

Mask every prime r such that

- tau(r)<H;
- r<=H-tau(r);
- tau(r)=0 or tau(r) belongs to C.

Masking means r divides D. Also require every prime r<=t to divide D.
These are explicit arithmetic conditions. The cut may be chosen
arbitrarily; no smallness, independence, or distinct-owner condition is
hidden in the definition.

Then every shadow d_j=b-jD, 1<=j<=t, has an actual earlier blocker r_j with

    r_j prime, r_j | n-d_j, r_j does not divide D,
    r_j>t, 0<tau(r_j)<d_j, tau(r_j) not in C,
    r_j<=d_j-tau(r_j).

The witness primes can all be chosen distinct. More strongly, every
choice of actual blocker labels on these shadows is distinct.

Only cut primes small enough to cross the actual gap need enter D.
Requiring the full radical of every cut mark would be stronger and can
needlessly destroy the height condition.

### Proof

The shadow shares p with the later owner b, so it cannot be selected.
The exact ledger supplies a different prime r acquired strictly earlier.
If r divided D, then it would divide both n-d_j and jD, hence n-b.
Ledger synchrony would force tau(r)=b, a contradiction. Thus r does not
divide D. The mask excludes the anchor and the proposed cut, and the
small-prime mask gives r>t.

If the same r blocked shadows i<j, it would divide (j-i)D. Since r is prime
and does not divide D, it divides j-i. But 0<j-i<t<r, a contradiction.
This does not imply different owners: one earlier selected mark can own
several distinct witness primes.

### A direct height consequence

The named corollary closed_cut_forces_stride makes the obstruction explicit.
If C contains every positive actual owner before H=b-D and the cut mask
holds, then b<=D. Otherwise the first rewind would force a positive owner
outside a cut that already contains all of them. Thus a complete masked
owner cover cannot coexist with a shorter stride; this does not supply a
small mask under a bounded reciprocal-cost assumption.

### Relation to existing work

PR150, commit f3360faf13d5db2e7043eb2d592125d8236bc21e, already gives
masked backward packing with distinct prime labels. PR165 gives
backward cofactor constraints and lifted grids. The additional statement
here is escape from an arbitrary specified cut of actual owners, with
the exact gap cutoff in its mask and with the anchor excluded. Its
dependency closure is checked afresh; no certification from either draft
is inherited. No historical novelty claim is made.

## Controls and falsifiers

At n=107 the actual prime 19 is acquired at b=88. Take D=38, t=2, C={1}.
Owner 1 holds 2 and 53. The relevant cutoff is H-1=49, so 2 must divide D
and 53 need not. The shadows are 50 and 12:

| Shadow d | Mark n-d | Blocker label | Actual owner |
|---:|---:|---:|---:|
| 50 | 57=3*19 | 3 | 2 |
| 12 | 95=5*19 | 5 | 2 |

Both labels escape C, but they share owner 2. This is a genuine falsifier
of a distinct-owner strengthening, even for a nonempty relevant cut.
Adding owner 2 to C breaks the mask, as required.

At n=8, prime 3 is acquired at b=5 and D=3 gives shadow d=2. Its blocker
is 2, owned by the anchor. Dropping the anchor mask would make the
positive-owner conclusion false. A zero stride rewinds nowhere; the
strict positivity assumption cannot be removed.

The replay enumerates all endpoints 2..700, chooses actual source owners,
uses D=lcm(p,lcm(1,...,t)) for t=1..4, and takes the largest cut compatible
with the exact gap mask. It checks every actual blocker at every shadow,
not merely a convenient chosen label. Direct gcd scans and prime-owner
scans must agree. Tests run both normally and under Python -O.

## Weighted consequence and the remaining wall

The following consequence is **written and computationally checked**.
It is not among the named Lean declarations in this change.

Let m be the number of shadows used and K>=1 satisfy
n<=(t+1)^(K+1), with t>=1. A positive owner c outside C can own at most K
of their distinct primes: their product divides n-c<n, while every
factor exceeds t. Hence at least m/K distinct outside owners are needed,
all below H. Their reciprocal cost is at least m/(K H).

This is a same-endpoint arithmetic lower bound. It is usually very weak.
The missing quantitative theorem is to construct enough such masks and
families on the same hypothetical bounded-W(n) endpoints, while paying
the masks' multiplier heights and sharing outside-owner cost across all
families. Adding separate bounds without rechecking owner reuse is
invalid. The condition tD<b remains a substantive obstacle; no uniform
supply or divergent combined tariff is proved here.

## Reproduction

Run:

    bash research/check-owner-cut-escape.sh

The script uses Lean 4.36.0 with warnings as errors; checks the unchanged
parent and seed modules, the new module, every named axiom report, and a
fresh independent leanchecker process; then executes both Python modes.
It accepts only propext, Classical.choice, and Quot.sound, including
axiom-free declarations. The dedicated workflow checks the PR head SHA.
Full Mathlib builds, analytic certification, merge, and registry
submission are outside this artifact's claimed scope.
