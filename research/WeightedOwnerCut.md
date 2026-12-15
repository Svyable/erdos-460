# Same-endpoint weighted owner cuts

Source: PR #170, deb2c3e28072df1039362bb48830a32bca002c7f; integrated current parent
9930a75d3e0b6f856a387d26f1c5f8b0aab414f1 (unchanged imported core).
Status: the corrected source passes a fresh three-module Lean 4.36.0
replay with warnings as errors, all nine named transitive-axiom audits,
and the independent arithmetic checker in normal and optimized Python.
Consult the exact-head Actions result separately; no inherited green status.

## Exact finite theorem

Fix one endpoint n and its actual Acquisition.Ledger n tau. A row is
(p,j), with d=n mod p+j*p, c=floor(n/p)-j. Require prime p,
0<d<n, j<n/p, d<tau(p), and no prime divisor of c dividing n.
SeedRetirement proves an actual positive earlier blocker exists.

The full legal neighborhood of this row consists of all tau(q) with
q prime, q!=p, q|c, and 0<tau(q)<d. Such an owner is certified Fresh
at the SAME endpoint. Nothing is sampled over endpoints.

For a finite row inventory R, nonnegative integer row weights w,
owner capacities cap, and any legal assignment sigma, let

    L_sigma(b) = sum_{r in R, tau(sigma(r))=b} w(r).

Let T be a row subfamily and U a finite owner pool containing EVERY
legal owner of EVERY row of T. Then

    (sum_{r in T} w(r) - sum_{b in U} cap(b))_+
      <= sum_b (L_sigma(b)-cap(b))_+.

The right side uses the one complete owner inventory, with each owner
listed once. The kernel theorem also proves exact mass conservation
when the inventory contains all assigned owners. No injectivity from
rows or prime labels to owners is assumed. Arbitrary rational row
weights/capacities are covered by clearing a common denominator.
For transcendental analytic weights use justified rational lower and
upper enclosures; no floating approximation is automatically certified.

## The useful obstruction

This is an assignment-independent lower certificate. It can refute a
proposed low-excess assignment for a given endpoint. It is not an upper
bound and does not prove that a successful assignment exists. In
particular it does not invoke fractional Hall sufficiency to discharge
an indivisible-row assignment.

The graph must include all legal alternatives. At the ACTUAL n=397,
the delayed row (p,j)=(7,1) has d=12 and c=55. Prime11 is owned at1,
prime5 at2, so the legal owner neighborhood is {1,2}. A fictitious
singleton cut {1} would claim deficit1/7 at capacity0, whereas assigning
the row to owner2 at capacity1/7 leaves no excess. The exact arithmetic
replay checks this; the small abstract failure is also a Lean control.

Other controls: full literal anchored scans and full strict costs on
small endpoints; n6 anchored/unanchored distinction; repeated owner31
at Y19 with rejections89/149; count-vs-weight sharpness; all assignments
on small row graphs. The Y19 run is explicitly a prefix control and
is never represented as a bounded full-cost endpoint.

## Exact analytic wall

PR170's written all-endpoint supply and exception retirement have NOT
been imported as kernel facts. Its sufficient remaining claim asks,
along every unbounded sequence with bounded FULL strict W(n), for a
legal assignment having normalized row-incidence excess o(log n) at
tariff log(n)/(sqrt(log log(n))*b).

The new theorem forces every complete owner cut to have at most that
excess. Thus a large closed cut would kill that sufficient implication;
to prove the implication one still needs a genuine same-endpoint
upper bound and an assignment construction. The difficult middle label
range B(P)<q<p/R and shared-owner reuse across blocks remain unresolved.
Finite cuts do not settle those limits, and density-one results do not
satisfy the quantifiers.

This is a finite formalization of a weighted-cover necessity on the
actual ledger, not a claim of new general Hall theory, a full Erdős460
resolution, or an independently novel analytic result.

Reproduce: bash research/check-weighted-owner-cut.sh.
Nine named new declarations are audited transitively, alongside the
existing parent and seed outputs; allowed axioms are propext,
Classical.choice, Quot.sound. No Palomar, upstream, merge, or outreach.

The exact arithmetic replay covers 131 complete small endpoints, 7,688
weighted-cut checks and 2,076 positive-deficit controls per Python mode.
The two small Lean controls are axiom-free. The row-existence and chosen-assignment declarations use
Classical.choice; the cut inequality and selected-owner transport use
only propext and Quot.sound.
For an already installed compiler, set OWNER_CUT_LEAN_BIN to the Lean
4.36.0 executable; the script verifies that version before proceeding.

## Parent update and certification boundary

The parent subsequently added EarlyOwnerRetirement.lean and
FractionalOwnerRounding.md at 9930a75d3e0b6f856a387d26f1c5f8b0aab414f1.
Their contents are preserved. The written rounding note gives
E_whole <= E_fractional + o(log n), conditional on the named localized
sieve, by a classical sorted-slot rounding argument. This extension
does not certify that donor or inherit its status. It proves the
necessary cut inequality directly for whole-row assignments and
certifies the actual-ledger neighborhood transport. The substantive
remaining arithmetic cut estimate is unchanged.
