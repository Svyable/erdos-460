# Displacement classes remove the identical-slot hypothesis

## Exact result

This extends OwnerProfile.lean at 90310ba5d7c5933b4a55b19ce65422b48b4917cb.
The previous product bound required identical slots at two target primes.
The new finite bounds allow arbitrary slot profiles at one actual anchored endpoint.
Full Erdős #460 and the weighted owner-cut estimate remain unproved.

Fix the exact Acquisition.Ledger n tau, an actual selected owner b<n,
primes p<r with b<tau(p), and distinct prime labels all owned at b.
A label q uses positive cofactor slots i(q)<floor(n/p), j(q)<floor(n/r):
q divides floor(n/p)-i(q) and floor(n/r)-j(q).

If every signed displacement i(q)-j(q)=h, then

    product q < (|h|+1)pr+b(r-p).

If q>=B for all k labels, replace the left side by B^k.
For J-slot windows, P<p<r<=2P and b<=2JP, each displacement class obeys

    B^k < 6 J P^2.

For arbitrary profiles in the J slots, J>0, the complete bundle obeys

    product q < [Jpr+b(r-p)]^(2J-1).

The exact B^k version is also formalized. Main declarations are
same_owner_displacement_product_lt, same_owner_displacement_block_power_lt,
same_owner_arbitrary_profile_product_lt and same_owner_arbitrary_profile_power_lt.
The theorem requires p unacquired at b; it does not require every chosen
row itself to be delayed. It therefore applies to the stricter delayed
rows after their additional hypotheses are supplied.

## Mechanism

Let t=floor(n/p), s=floor(n/r), a=n mod p, c=n mod r. Define

    D_h = pr(t-s-h)-(r-p)(n-b)
        = pc-ra+b(r-p)-hpr.

Since 0<=pc,ra<pr, its absolute value is below (|h|+1)pr+b(r-p).
Vanishing would imply p divides r(n-b), hence n-b; actual synchrony would
acquire p at b, contradicting b<tau(p). Every shared label in class h
divides D_h. Distinct primality combines labels into one divisor.

For arbitrary profiles, each label divides a determinant for one of the
2J-1 displacements from -(J-1) through J-1. All determinants are nonzero.
The whole label product divides their absolute product, and each factor
is below Jpr+b(r-p). Lean constructs the finite displacement inventory
and proves this divisor transport explicitly.

This is an elementary determinant mechanism applied and transported to
the actual ledger. No historical-priority claim is made. The aggregate
bound can be much weaker than the per-class bound: labels can spread
among many displacements, so this does not yet control total owner load.

## Actual-history falsifier

At n=465, b=28 owns 19 and23; tau(13)=296 and tau(17)=176.

| Label | Slot for13 | Slot for17 | Offset for13 | Offset for17 |
|---|---:|---:|---:|---:|
|19|16|8|218|142|
|23|12|4|166|74|

All four rows are after owner28 and before their target acquisition.
Both displacements equal8. The product437 exceeds the old envelope333
but is below the corrected envelope2101. The shifted quotient gap is
zero, while D_8=-1748. Thus zero shifted gaps must remain admissible.
Here q>p, so this tests the finite theorem, not the parent's q<p/R regime.

A separate exact CRT fixture has n=24575451021190070, b=1,
p=323333,r=323339,J=5, labels[7,11,13,17,19], and slot pairs
[(0,1),(1,2),(2,3),(3,0),(4,4)]. Classes are -1,3,0, with three
labels in class-1. All labels divide n-1, so genuinely selected owner1
holds them. Every first-five target occurrence is blocked there.
This is exact prefix arithmetic, not a whole-endpoint scan.

The late-target equality at n=43, repeated-label control, negative
displacement, and anchored n=6 selections[0,1,5] are also retained.
Small endpoints use independently compared literal GCD and prime-reservation scans.

## Why arbitrary profile rigidity fails

For J>=2, choose distinct q_i>J, Q=product q_i, target primes p,r>Q,
and any permutation pi of the slots. CRT gives a,c in[0,Q) satisfying

    a=1-i*p (mod q_i), c=1-pi(i)*r (mod q_i).

Indices0 and1 ensure a,c are neither0 nor1. Choose arbitrarily large n
with n=1 modQ, n=a modp, n=c modr. Actual owner1 holds every q_i
and blocks the first-J target occurrences in the prescribed permutation.
Only ordinary CRT and primes above Q are used, not Dirichlet's theorem.
This written construction makes no roughness, seed-free, or bounded-full-cost claim.

## Certification and remaining wall

The main proof through arbitrary-profile product transport compiled locally
with Lean4.36.0, warnings fatal, exit0. The final power corollary and two
numeric controls were added afterward; the complete eighteen-declaration
audit must be read from the committed-source replay, not inferred from
the earlier compilation. Python normal and -O passed559691 actual
common-modulus checks each, including110894 negative and38888 zero gaps.

Run bash research/check-shifted-owner-profile.sh.
It compiles four modules, audits18new and15old exact declarations,
allows only propext/Classical.choice/Quot.sound, independently launches
leanchecker, and executes old/new arithmetic checks in both Python modes.
Remote CI checks the PR head. Mathlib cache downloads are disabled because
the dependency closure imports only core Lean. Pending CI is not green.

Crossed: actual owner incidence/lateness; signed cofactor displacement;
distinct-label products; arbitrary displacement inventory for one target pair.
Not crossed: count/mass of different target pairs, repeated label use,
load across all prime blocks, or o(log n) cut deficit on every same
bounded-full-cost endpoint sequence. The parent analytic supply remains
a separate written input. No main-branch merge or external submission.
