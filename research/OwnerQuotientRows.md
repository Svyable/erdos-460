# Exact quotient rows on the same anchored endpoint

## The bridge

Fix an endpoint n, owner offset b<=n, positive target stride p and
positive blocker q. Assume q divides n-b and J<=q. Put

    m=(n-b)/q, ell=m mod p.

The new theorem first_window_row_before_iff proves, for every deadline T,

    exists j:
      j<J, j<floor(n/p),
      b < n mod p+j*p < T,
      q divides floor(n/p)-j

if and only if

    floor(m/p)>0,
    ell>0,
    b+q*ell<J*p,
    b+q*ell<T.

The construction is explicit. The unique hit is d=b+q*ell, and a
corresponding slot is j=floor(d/p). The declaration row_parameters
certifies the exact hit identity for any row satisfying the hypotheses.

No primality is required in this arithmetic theorem. In the actual
acquisition ledger, actual_owner_row_before_acquisition_iff derives
q divides n-b from actual owner incidence and specializes T=tau(p).
That keeps rows strictly before the target's acquisition. It does not
replace the ledger or move to another endpoint.

## Why this matters for the owner cover

Pairwise determinant bounds restrict several labels shared by two
targets. One heavily reused label across many targets remains a
different issue. This equivalence identifies its exact set of admissible
target incidences by the owner quotient m=(n-b)/q.

After retaining the existing prime, roughness and ratio conditions, an
eligible target must satisfy

    0 < m mod p
    b+q*(m mod p) < min(J*p,tau(p))
    0 < floor(m/p).

The term b remains inside both comparisons. Dropping it loses the
dependence on owner age that matters for the weighted tariff. Dropping
tau(p) admits rows that occur after target acquisition.

For an actual assignment, the sum of its row weights at a fixed label
is at most the weighted sum over this exact eligible set. The theorem
identifies the set; it does not estimate that weighted sum. In
particular it does not yet prove the o(log n) positive-excess bound on
the same endpoints with bounded FULL strict reciprocal cost.

PR201's heavy-label reduction is complementary: it isolates the demand
on labels reused across many targets. This file provides the arithmetic
description of those target incidences. It does not import or assume
the missing heavy-label mass estimate.

## Proof

For a forward row d, write its positive cofactor as qk. Then n-d=pqk.
Since q divides n-b, it also divides d-b; write d-b=q*ell' with ell'>0.
The slot bound gives d<Jp. Because J<=q, this implies ell'<p.
Consequently

    n-b=q*(pk+ell').

Euclidean division identifies k=floor(m/p) and ell'=m mod p. The
canonical hit, its window and its deadline follow.

Conversely take d=b+q*(m mod p). Division of m by p gives

    n=d+p*q*floor(m/p).

The positive quotient makes d<n. The congruence d=n mod p and the
window bound reconstruct j=floor(d/p)<J, with a positive cofactor
divisible by q. The deadline inequality is preserved exactly.

## Hypotheses that crossed

| Item | Status |
|---|---|
| Same endpoint n and same actual owner b | Preserved |
| Actual owner incidence q divides n-b | Derived from Ledger.incidence in the owner theorem |
| J<=q | Explicit; needed to identify the canonical remainder |
| Positive cofactor | Equivalent to the positive quotient condition |
| Strictly later than the owner | Equivalent to the positive remainder condition |
| Strictly before target acquisition | Preserved by T=tau(p) |
| Target primality, supply roughness and size ratio | Retain these additional eligibility hypotheses when applying the bridge |
| Uniform weighted aggregate bound | Not proved |
| Bounded full reciprocal cost sequence | Not inferred or replaced by a prefix/density condition |

## Exact controls

The combined checker independently enumerates first-window rows at
799 actual endpoints and compares them with the quotient condition.
It checks823332 owner/label/target combinations. There are16552
positive deadline-free carriers, of which5497 precede target acquisition.
The remaining11055 are rejected by the deadline. These are finite
regressions; the equivalence itself is supplied by Lean.

At n=287, actual owner1 holds label11. For target19 the canonical
carrier is78, while tau(19)=2. A deadline-free carrier test would count
it; the actual-acquisition version rejects it.

The kernel-checked controls also show:

- Owner denominator: n=465,b=28,q=19,p=13,J=17 gives the correct hit218;
  substituting n/q for (n-b)/q gives237 and changes the window decision.
- Owner self-hit: n=21,b=1,q=2,p=5,J=1 has positive quotient but zero
  remainder. Without the positive-remainder condition it admits d=b.
- Zero cofactor: n=7,b=1,q=3,p=5,J=2 has positive remainder but zero
  quotient. Without the positive-quotient condition it admits d=n.
- The Python mutation J=4,q=3,n=25,b=1,p=2 admits a later representative
  with zero canonical remainder. This shows why J<=q is retained.

## Certification and provenance

The new module has eight named audit declarations: row_parameters,
first_window_row_iff, first_window_row_before_iff,
actual_owner_row_before_acquisition_iff, actual_owner_first_window_row_iff,
owner_denominator_control, self_hit_control, zero_cofactor_control.

The exact source blob7f7e0b08f4a80018cbd0c14d925ffc0052635ff4 compiled
locally under Lean4.36.0 with warnings fatal and exit0. All eight
transitive axiom reports use only propext, Classical.choice and
Quot.sound, or fewer. The dedicated combined workflow rebuilds the
whole dependency closure at the PR head, checks the exact declaration
inventory, launches separate leanchecker replays and runs both Python modes.
A local source receipt is not a claim that pending remote CI has passed.

The nearby signed, chronological, occupied-profile and heavy-label
modules were checked for overlap. This is new Lean transport in this
branch, not a claim of historical mathematical priority. It imports
only the existing core SeedRetirement/Acquisition modules. No external
proof source was copied. No main-branch merge or external submission.
