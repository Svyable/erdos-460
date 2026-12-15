# Complete-neighborhood prime core

## Status

**Written finite theorem; Lean candidate awaiting the exact-source build gate.**
The source has complete proof terms and explicit axiom-report commands.
That is not a successful kernel receipt. Local full-core import startup has
timed out even on a trivial file; the new declarations must not be reported
as Lean-certified until the gate below exits zero.

Base: #187 at 1dbaf8c8405a9029f0ba0283cc396dbed0d29b3e.
The prime-multiplicity budget is reused, not reintroduced as a new theorem.
Its parent maximum-ticket source is pinned at
1519e60791a747f89595b2ae55132aa4cf24e5dc.
No conclusion about full uniform divergence or a bounded full-cost
subsequence follows here. Analytic conversion and supply remain written.

## Exact finite claim

Keep one endpoint n, with the anchored scan and its actual acquisition map
tau. A row is (p,j), with hit n%p+j*p and cofactor n/p-j.
The imported Legal predicate is exactly

    Prime q
    q != p
    q divides n/p-j
    Z < q
    0 < tau(q) < n%p+j*p
    R*q < p.

For the application, rows are the strict, duplicate-free good rows of
[the pinned #170 reduction](https://github.com/Svyable/erdos-460/blob/d327350599674839c2bc544013d803aba396c6e7/research/AllEndpointSeedRetirement.md).
The finite mass theorem requires only n>0, R>0, R<=Z, p<=n, and
nonnegative integer weights satisfying p*w(p,j)<=D*floor(log_2 p).
It is valid even for repeated row occurrences, provided all occurrences
retain their weight. Distinct-target counting additionally needs duplicate-free
rows, j<J, j<n/p, and J<=Z.

Write L(t)=floor(log_2 t). There exists one sublist H of the original rows such
that:

1. Every original legal label of every retained row has more than K neighbors
   in H. The edge relation is unchanged.
2. For EVERY Boolean selector f on the original rows, simultaneously,

       R*mass_w(f, original) <= 8*D*K*L(n) + R*mass_w(f, H).

3. Under the distinct-slot hypotheses, each such legal label meets more than
   K DISTINCT target primes in H. There is no factor J loss.

The canonical wrapper internally uses all prime labels through n. Completeness
follows from q<=R*q<p<=n. The theorem does not assume a supplied sparse
assignment or a caller-selected incomplete blocker graph.

The same owner may hold many labels, and may receive deletion charges from
many of them. No owner multiplicity bound is imposed.

## Finite proof

Start with the complete original graph. If an inventory label has at most K
current neighboring rows, delete that label and ALL its current neighboring
rows. Charge each newly deleted row to this label. Degree-zero labels cost
nothing. Repeat until no eligible label remains.

The label inventory decreases strictly at each step, so the process
terminates. Every charged label is used once, and its fibre contains at most
K rows. The previously proved global prime-multiplicity bound therefore pays
the entire deletion inventory:

    R*(total deleted weight) <= 8*D*K*L(n).

There is no factor for the number of iterations or target-prime blocks.

A retained row cannot be adjacent to a deleted label: it would have been
removed with that label. Hence its complete original neighborhood survives.
Every label touching a retained row consequently has current degree greater
than K.

The certificate partitions the original weighted row multiset into the
retained sublist and disjoint charged fibres. It proves that partition for
every natural row weight. Applying it to w(r) times the indicator of f(r)
gives the simultaneous selector inequality with the same H and the same
global deletion budget.

Finally, if q>Z>=J divides two cofactors at one target p, it divides their slot
difference. For different slots this is nonzero and smaller than J, which is
impossible. Thus a duplicate-free fibre projects injectively to target primes.

## Why iteration and complete neighborhoods matter

At the actual anchored endpoint n=73, tau(2)=tau(3)=1, tau(11)=62 and tau(29)=44.
For J=Z=R=1:

| Row | Hit | Cofactor | COMPLETE legal labels |
| --- | ---: | ---: | --- |
| (11,0) | 7 | 6 | {2,3} |
| (29,0) | 15 | 2 | {2} |

For K=1, label 3 is initially deletable. Removing its row makes label 2
deletable, and the core is empty. A fixed legal assignment sending both rows
to label 2 has assignment multiplicity two, so its one-pass low-multiplicity
filter removes neither row.

All labels here belong to the SAME actual owner. The regression therefore
also rejects an accidental owner cap. A separate n=61 fixture retains two
degree-one fibres at owner 1 while correctly distinguishing the reused label 2.

At n=47, rows (7,0),(11,0) have complete label sets {2,3},{2}, but tau(2)=1 and
tau(3)=2. Dropping label 3 while retaining its row changes whether that row is
forced into owner cut {1}. This is a genuine finite falsifier of deleting
options without deleting all their incident rows. It is not a counterexample
to Erdős #460.

## Uniform owner-cut transfer

For an owner subset U, use the original predicate

    f_U(r) iff every Legal label q of r has tau(q) in U.

The full-neighborhood property preserves this predicate on retained rows.
Keep the SAME owner tariff before and after peeling. For every U, the change
in its forced-row mass is nonnegative and at most the one total deletion
budget. Consequently the same error controls every cut deficit and their
maximum. The Lean result proves the selector inequality; its interpretation
as the maximum deficit of a flow network is written.

A residual supported assignment can also be extended directly, assigning
deleted rows to their recorded peel labels. Adding deleted mass y to an owner
increases positive excess by at most y, since
(x+y-c)_+ <= (x-c)_+ + y. Thus the original whole-row assignment wall reduces
to the core with the same error. This real-valued excess statement is written.

## Written normalization and exact remaining implication

Use X=log n, J=floor((log X)^2), R=floor(X^(1/4)), and real Z=X^A,
with fixed A>=1. In the natural-number Legal predicate use floor(Z):
for an integer prime q, q>Z is equivalent to q>floor(Z). Eventually
floor(Z)>=R and floor(Z)>=J. The #170 row weight in block (P,2P] is

    (log P)*(log Z)/(J*p).

Choose a positive integer D divisible by every target prime p in the finite
row inventory, and use the exact integer weight D*L(p)/p. Dividing the finite
integer inequality by D bounds the rational sum of L(p)/p. Then multiply by
2*(log 2)*(log Z)/J and use log P<=log p<=2*(log 2)*L(p) and
(log 2)*L(n)<=X. This gives the following written real-weight consequence;
no denominator is assigned to an irrational logarithmic weight:

    total deleted normalized mass <= 16*K*(log Z)*X/(J*R).

No sieve or prime distribution input is needed for this upper bound. With
K=floor(R*sqrt(log X)), it is O_A(X/sqrt(log X))=o(X). Thus, CONDITIONAL on
#170's written Omega(X) supply, an Omega(X) residual remains, and every legal
blocker of every residual row serves more than K distinct target primes.

The remaining arithmetic implication is still unproved. On every hypothetical
unbounded sequence of actual endpoints with FULL anchored S(n)<=C, find a
supported assignment on this complete-neighborhood core whose total positive
owner excess above tariff X/(sqrt(log X)*b) is o(X), using one tariff per
actual positive owner b across all blocks. The recorded deletion assignment
would extend it to the full good-row family with only o(X) additional excess,
contradicting the written Omega(X) supply.

This file proves no such bound on the core. High degree is compatible with
large reused load. The finite theorem sharpens the residual graph and closes
the iterative accounting bridge; it does not make the arithmetic contradiction
automatic. It does not use the repo's forced T as a substitute for S(n).

## Reproduction and audit scope

Run from the repository root:

    bash research/check-prime-core.sh

The script checks exact imported source blobs, rejects proof escapes,
compiles the seven-module dependency closure on Lean 4.36.0 with warnings as
errors, verifies 12 named new reports and every printed imported report against
the standard axiom allowlist, and runs independent Python checks in normal and
optimized modes. No whole-project Lake build is claimed.

The computational replay uses literal anchored gcd scans, complete legal
neighborhoods, two deletion orders, actual chronological labels, and uniform
owner-cut comparisons. Both normal and optimized replay passed 302 endpoints, 4,530 core
checks and 9,575 cut checks. Computational success is not a kernel receipt.
