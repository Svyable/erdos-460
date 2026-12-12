# Backward target-conditioned debt — Erdős 460

**Status: unconditional finite Lean theorems, not a solution of Erdős 460.**
Stacked on #137 at 90e26773045ada08849f11ea949999453aa943ee.
The exact inherited strict anchored rule is HalfRough.Greedy true, 0<a<n.
Reviewed neighboring #146 (lock height), #153 (binary wheel), #119
(causal peeling), #182/#185/#205 (actual weighted owner cuts), #196
(negative residues), and #207/#208 (iterative reuse core). This module
does not repeat the owner capacity or binary wheel lemmas. Repository
search found no matching target-conditioned or joint dominance formulation;
no claim of mathematical priority outside the searched drafts.

## Exact reverse chronology

Given a family T of strict offsets, pairwise-coprime marks and anchor
compatible, let Safe_T(b) mean coprime to every target mark except its
own mark when b is in T. The masked scan M_T runs the original order
but admits only safe rows. It exists by well-founded recursion. A
removed row b is "paid" iff some c<b active in M_T (including zero)
has noncoprime mark. Every target is selected in the masked scan.
For D containing T, ALL targets belong to the actual greedy scan iff
every unsafe strict row through D is paid. Both directions prove exact
prefix agreement, and the first unpaid debt is the first disagreement:
actual selects it, masked rejects it. The empty mask proves existence
of the literal original greedy relation.

This is distinct from a legal assignment to arbitrary feasible owners:
the owners come from the independently constructed masked chronology.
At n=73, proposed target 60 is anchor-eligible. Removed rows before it
are 8,21,34,47. Every removed row has an anchor-eligible safe earlier
arithmetic blocker option. Yet row 8 is unpaid in the masked scan:
its only positive safe option before 8 is offset 3, not selected.
Actual rejects target 60. This kills replacement of the mask's
chronological acquisition by static availability. Computational fixture.

## External debt and joint mass

If all targets actually occur and b precedes every target, b is
anchor-eligible and conflicts with at least one target, then b has a
positive actual earlier owner c and prime q dividing n-b and n-c, with
q <= b-c and q dividing NONE of the target marks. If the possible
external primes q<b consist of a singleton p (in the precise conditional
sense in the source), p must already be acquired by some c<=b-p.
For any finite selected inventory S containing T and every selected
offset before b, the exact rational lower bound is

    sum_{t in T} 1/t + 1/(b-p) <= sum_{a in S} 1/a.

This is same-n and additive: c is strictly before all targets, so its
weight cannot already occur in the target sum. Do not sum multiple
singleton-debt prices without a distinct-owner or fractional-capacity
certificate. The theorem supplies one compulsory debt, not divergence.

If every possible external prime is excluded because it divides some
target, simultaneous target selection is impossible. At n=11, row 5
has mark 6, target 7 has mark 4 and target 8 has mark 3. Targets are
pairwise and anchor coprime, yet cannot both be selected. Neither target
alone inherits both primes 2 and 3 of row 5. Lean verifies the joint
certificate and those two failed individual inclusions.

## Virtual earlier witnesses: donor to the quarter-rough program

For strict 0<b<a<n, if marks n-b and n-a share a prime and EVERY prime
q<=b dividing n-b also divides n-a, then a is rejected, independently
of whether b was ever selected. Proof: assume a selected. If b selected,
it conflicts; otherwise b has an actual earlier blocker q<=b, which
also conflicts with a. Contradiction either way. Large/private factors
of n-b need not be shared, since they cannot block b.

For #111/#122 quarter-rough candidate a, every real rejected-row
predecessor has b=a-2p, 2b<a. If every arithmetic predecessor either
fails the anchor test or is ruled out by a virtual earlier witness,
a is selected. This is a finite lower minorant beyond anchor-only
wheel tests, not a uniform supply theorem.

Lean fixture n=1568=2^5*7^2: a=39, n-a=11*139, unique possible dyadic
predecessor b=17, mark 1551=3*11*47. Earlier c=11 has mark
1557=3^2*173. Its only prime <=11 is 3, shared with b. Thus b cannot
be selected whether c is selected or not. In fact c is rejected too.
The fixture proves B(39), not B(17), not B(11), and b=17 passes both
anchor and owner-1 coprimality. Also a^2<n, a>3Y for Y=7, and below
cubic cutoff. No primorial-only conclusion is asserted.

## Next exact wall

Find pointwise a supply of dominance-certified quarter candidates
and/or a family of genuinely selected future targets whose external
debts can be packed into distinct owners or paid by one provable
owner-capacity inequality. Both contributions must occur at the same
endpoint. A singleton external debt does not justify summing over
many rows. The full strict sum remains open; the #95 analytic upper
reduction is not used or certified by this branch.

## Verification

Lean 4.33.1, pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
All 17 named new audit rows passed with warnings fatal; all transitive
axioms are in propext, Classical.choice, Quot.sound. No admissions.
Parent source blobs independently matched #137. The CI workflow
rebuilds every stacked import and runs independent Python scans
in normal and optimized mode. Scoped build, not full root Lake build.
