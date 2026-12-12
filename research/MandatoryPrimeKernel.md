# Leap over the witness assignment: the mandatory-prime kernel

Base: live #43 head 72e67ff67ed28a400afadac8103fb898c4b7a89d.
New isolated branch; no modification of #43 or #44. Conditional reduction
plus exact finite evidence. No resolution of the middle band.

## Exact reduction (written proof; generic finite Lean core)

Fix n=P(Y), D=floor(sqrt(n-1)), and the actual greedy offsets. For every
anchor-eligible rejected d<=D, list all earlier positive blocking primes.
A witness use is free if its owner is 1 or it fails the qualification
in Middle.md: p<=a(p)Y^2 and d<=p^((log2 log2 p)^4). Discard a clause
if ANY free witness exists; such demands may always be assigned free.
All remaining clauses C_d are nonempty lists of paid primes. Anchor
rejections are assigned to the anchor and contribute no paid load.
A set S of primes supports a witness assignment iff it hits every
remaining clause (a cover can choose any prime in each intersection).
An assignment can use a subset of S; costs are monotone, so minimizing
over covers equals minimizing over assignments.

Let F={p: C_d={p} for some d}. Every cover contains F. Let R consist of
clauses disjoint from F, and J be any set hitting R. For T>=0 put

  H_a(S)=sum_{p in S, a(p)=a} 1/p,
  E_T(S)=sum_{a>Y} (H_a(S)-T/a)_+.

If E_T^* is the minimum over assignments, then

  E_T(F) <= E_T^* <= E_T(F union J)
           <= E_T(F)+sum_{p in J minus F}1/p.

The final inequality is the 1-Lipschitz property of positive part;
each prime has one owner. If R is empty, F is optimal for every
monotone objective, simultaneously for all T. A simple residual
upper certificate buys the maximum prime in each as-yet-uncovered
clause. This is NOT asserted optimal if R is nonempty.

The exact problem of assignment is thereby reduced to an explicit
mandatory load and residual correction. If some positive T(Y)=o(log Y)
satisfies E_T(F)=o(log Y) and there is a residual cover of reciprocal
cost o(log Y), then the written simultaneous-prefix theorem in #43
gives M(Y)->infinity. Conversely any lower bound on E_T(F) also
lower-bounds every assignment, so a nonvanishing normalized mandatory
excess would kill that particular transfer strategy. Primorial
divergence alone is NOT full #460.

## Build the bridge backward without greedy history

Let P_d be the primes >Y dividing n-d that also divide n-e for at least
one earlier anchor-eligible offset e<d. These are potential blockers;
every actual blocker is among them. This uses only n and the offsets,
not the acceptance bits.

* P_d empty: d is forced accepted, so every factor of n-d is acquired
  by d.
* P_d={p}: p is acquired by d, whether d is accepted or rejected.
* P_d={p} and an earlier deadline already certified acquisition of p:
  d is rejected and p is its sole actual earlier blocking prime.

In particular two potential-private hits for p force the second to
be a singleton. To make it a paid singleton, exclude p|n-1, require
p<=Y^2 times the earliest anchor-eligible hit of p, and impose the
time-of-use cutoff of Middle.md. These conditions imply qualification
for the actual owner without knowing which offset acquired p.

The independent finite replay constructs these arithmetic deadlines
without actual owner data, then checks them against a separate greedy
scan. The arithmetic-private kernel is a certified subset in the
written argument, not an assumed equality.

## Results and scope

C++ scans Y=13,17,19,23,29,31,37,41, D up to 17,442,771.
For these endpoints the qualification d<=p^((log2 log2 p)^4)
is automatic: p>=17, exponent>16, and D<10^9<17^16.
Only primes <=D/2 can block two odd offsets, so event enumeration
covers every possible blocker. Exact weight enclosures in 10^-12 units.
All eight W intervals match the live #43 CSV.
2,089,783 nonfree clauses total; only one residual, at Y=23.
Its greedy completion buys one prime, cost <=0.001485884102.
The independent Python replay through Y=31 checks counts, deadlines,
and private subset; for Y=31 it finds 2633 arithmetic-private primes
out of 2645 mandatory, without consulting acceptance bits to generate
the private certificates. The actual owner loads are computed separately.
This is strong finite evidence, not a uniform asymptotic estimate.
At Y=41, mandatory E_2 lies in [0.705831684012,0.705831779954].
Do not extrapolate fixed thresholds to a growing T(Y).

## Verification

    c++ -O3 -std=c++17 research/mandatory-kernel.cpp -o /tmp/kernel
    /tmp/kernel 41 > /tmp/kernel.csv
    diff -u research/mandatory-kernel.csv /tmp/kernel.csv
    python3 -O research/mandatory-kernel-independent.py
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/MandatoryPrimeKernel.lean

Local Lean exit 0; nine declarations audited, only standard axioms.
Core certifies singleton necessity, cover/assignment equivalence,
residual completion, monotone optimality, integer-scaled excess
Lipschitz, and abstract acquisition/deadline logic. It does NOT yet
formalize the actual Greedy-to-potential-blocker extraction or real
asymptotic estimates. See recorded Lean log.

## Single remaining wall

Prove a uniform asymptotic owner-load estimate for the mandatory
kernel itself, plus a negligible-cost residual cover, or prove the
mandatory load contradicts the proposed transfer. The arithmetic
deadline construction can localize acquisition without guessing
witnesses, but does not yet bound total multiplicity or delay.
The finite evidence suggests optimizing witness assignments is not
the highest leverage. No Palomar, external submission, issue or merge.
