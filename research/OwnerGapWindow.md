# One-target gap products and the method comparison

**Written finite theorem; Lean candidate.** OwnerGapWindow.lean has seven
named audit targets. Its local compilation has not yielded a completion
receipt during the current executor stalls, so it is not promoted from
candidate status. The independent normal Python replay completed.
The already compiled OwnerWindow source has separate verification below.

## Stronger actual budget

Fix a strict anchored acquisition ledger at the SAME endpoint n.
Let b<n be actually selected, p a prime with b<tau(p), and J>=1.
Take distinct prime labels q owned at b, each dividing
floor(n/p)-j(q), where j(q)<J and j(q)<=floor(n/p). Positive cofactor
rows satisfy the strict second bound; the finite theorem permits equality.

Put d_j=n mod p+jp and Q=product(q). Then

    Q | product_{0<=j<J} |d_j-b|,
    Q < max(b,Jp)^J.

Every q divides n-b and n-d_j, hence the gap. Since p is still
unacquired at b, p does not divide n or n-b. Thus d_0>0 and no d_j=b.
All J absolute gaps lie strictly between0 and max(b,Jp).
Distinct primality combines their divisibilities into the stated product.

The proof does not require an injection of labels into slots or owners.
It also allows a chosen slot preceding b; its absolute gap remains valid
arithmetic, although such a slot is not a legal chronological edge.
For the actual owner graph, all chosen rows are later than b.

The n=73 control has actual tau(5)=8 and tau(7)=24. For p=7,J=1,
the first hit is3, so the gap to owner8 is negative before taking its
absolute value. Label5 divides |3-8|. This prevents replacing absolute
distance by truncated natural subtraction in the broader finite theorem.

## The determinant power inequality is dominated

For p<r and E=Jpr+b(r-p), elementary inequalities give

    max(b,Jp) <= E,     J <= 2J-1.

Consequently

    max(b,Jp)^J <= E^(2J-1).

The new module states this comparison explicitly. Thus the coarse
uniform-power consequence of the two-target determinant construction is
already implied by one target's gap product. It cannot be presented as
an additional capacity gain. Exact determinant divisibility retains
structural data, but its envelope alone is an exhausted route.

In a first-slot legal row, all labels owned at b divide the SAME positive
gap d_0-b<p. Their product therefore divides that gap and is below p.
This is stronger than a first-slot specialization such as Q<r^2.

[PR83](https://github.com/Svyable/erdos-460/pull/83) already formalized
general common-prime gap divisibility. This module assembles that basic
mechanism over an actual quotient window and certifies the comparison;
no novelty for the underlying gap divisibility is claimed.
The arbitrary-slot determinant extension was concurrently developed in
[PR192](https://github.com/Svyable/erdos-460/pull/192), and PR184 now also
contains it. These drafts should be consolidated after review.

## First-slot reduction

[FirstSlotReduction.md](FirstSlotReduction.md) is a separate WRITTEN
conditional consequence of PR170's analytical inputs. It keeps the
original horizon, uses the uniform individual-slot first moment, and
checks that the explicit comparable-blocker error is small enough for
the thinner first-slot supply. Removing seeds at first-slot height
avoids a J loss. Rescaling those rows by J leaves Omega(log n) normalized
demand at the same endpoints. This does not give an owner allocation.

The single-label reuse and shared-owner weighted excess remain open.
The gap product controls the label bundle for one target; it does not
bound how often one prime q can be reused by other targets.

## Verification ledger

New gap module: compilation, seven-name axiom audit and independent
leanchecker are pending. Normal Python passed499 endpoints,51,977
nonempty windows,9,121 multi-label windows and2,325 windows using at
least one slot preceding the owner. It compares direct gcd selection
with prime-owner reconstruction and includes anchor, lateness, repeated
label, absolute-gap and zero-width controls.

    bash research/check-owner-gap-window.sh

The existing OwnerWindow module completed its full LOCAL source-specific
verifier after recovery: all four dependency modules compiled on
Lean4.36.0 with warnings fatal, all12 named reports were standard-only,
four audit falsifiers were rejected, independent leanchecker replayed
OwnerWindow, and Python normal and optimized each passed1,507,440
pair bundles. Proof blob909ca2298bda8559b6f1cc4a92e0d9ec8d402cc4.
The local checkout printed the old parent90310ba5d7c5933b4a55b19ce65422b48b4917cb
with exact new source bytes; this is not labeled a detached-head replay.
Remote CI remains a separate gate. No status transfers to the gap or
Real-flow modules merely because that earlier module passed.
