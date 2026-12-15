# Refined target-profile hierarchy

Parent #228, exact head 7fc47be363f0a2719b272b2b893a5fd332287a8c.
Strict anchored HalfRough.Greedy true, 0<a<n. Unconditional finite
Lean formulation; not an asymptotic resolution or historical priority claim.

## New arithmetic carrier

PrefixEligible includes positivity, strict endpoint, cutoff D, and
anchor coprimality. eligibleInventory is the entire such prefix.
A target inventory T may contain conflicting marks. Only the
hypothesized ACCEPTED profile U subset T must be compatible.

RefinedDebt: an eligible row b through D is either a missed target
or unsafe relative to U, AND no earlier accepted row in U conflicts
with b. This extends #228 in two independent ways: T need not be
pairwise compatible, and a shadow need not precede the entire T.
ProfileSupport is reused unchanged (earlier positive anchor-eligible
payer outside T, compatible with U, conflicting with b).
A debt already paid inside U must NOT be charged externally.

The actual profile is compatible and every RefinedDebt has a
genuine earlier selected payer outside T. For a finite debt set Q
with nonnegative rational credits, charge each possible external
owner the sum of credits of ALL its supported rows, bounded by 1/c.
The actual accepted target mass plus sum of credits is then at most
the actual selected prefix mass. Certify a common lower threshold L
in every compatible profile, including empty, to get an unconditional
same-endpoint lower bound. The #228 language lifts without losing L.

## Refinement theorem

Let T subset T' and let U' be a compatible profile for T'. Put
U=U' intersect T, V=U' minus T. Starting with ANY old certificate
on U, retire exactly the old rows whose old support meets V.
Every retired debt is covered by a newly accepted target, hence
the total retired credits are at most mass(V) by the OLD capacity
inequalities (sum interchange, no distinct-owner premise).
Remaining debts stay compulsory, their possible external supports
shrink, and their credits are unchanged. Thus

    mass(U)+credit(Q) <= mass(U')+credit(Q_remaining).

This proves monotonicity of certified thresholds under arbitrary
inventory enlargement. It does not assert that an arbitrary greedy
credit-allocation algorithm finds the optimum or is monotone.

## Terminal exactness

With T equal to the complete eligible prefix, every possible
external support is empty. A compatible U which pays every omitted
eligible target internally must coincide with the actual greedy
prefix: prove both membership directions by strong induction on a.
A wrong U therefore has a concrete unpaid target debt with EMPTY
external support. This invalid branch can certify any nonnegative
threshold at no capacity cost. The correct profile needs no debt
credit: its own mass is exactly the actual prefix mass.

Consequently RefinedLowerCertificate on the full inventory is
equivalent to L <= actual selected prefix mass. This is exact
representational completeness, not an efficient algorithm or a
uniformly growing lower bound from a small inventory.

Theorem refined_plus_deep adds any strict same-endpoint deep-rough
inventory above D (least prime > F*a, F>=1) without double counting.
No analytic assumptions enter the finite proofs.

## Sharp comparison and hostile controls

At n=11, D=10, T={5,8}, translated marks 6 and 3 conflict. The
admissible profiles are empty, {5}, {8}. Empty profile has debt 8
with sole external support 2. Profile {5} creates debt 1 with no
support; {8} creates debt 2 with no support. Thus 1/2 is certified
in ALL compatible profiles. Kernel theorems cap EVERY old #228
certificate on {5} by 1/3 and on {8} by 1/5: take the old empty
profile and inspect possible owner 3 or 5 respectively.
The empty inventory cannot produce positive old credits.
This is a strict gain over restricting to compatible subinventories
of this T, not a comparison to all certificates on all inventories.

Computational controls: n=11, T={2,8}, actual U={2}: rejected 8
has no external support because it is paid by 2 internally. Omitting
the EarlierPaid exclusion makes the debt claim false on actual
histories. n=13, T=U={2,8}: row 3 is a genuine interleaved shadow
paid by 1, beyond #228's before-all restriction.

## Verification and next wall

Pinned Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Twenty named new declarations compiled with warnings fatal, exit 0,
only standard transitive axioms; no admissions. Dedicated CI rebuilds
the six parent modules and RefinedProfile, audits all named new
declarations, and runs exact gcd/factor replay in normal and -O modes.

Next: compress this exact hierarchy. Find sparse arithmetic target
inventories or bounded branching depth whose common certificate
threshold grows without bound, or certify enough mass in the deep
band on those same endpoints. Full-inventory exactness by itself is
a reformulation, not a solution. No merge or external submission.
