# Causal row supports and reciprocal-capacity fractional certificates

## Status
Unconditional finite Lean results; the uniform supply implication remains
open. No claim of resolving Erdős #460, mathematical priority, or a new
external LP theorem. This branch is stacked on PR #158 at
d05c205c4e553f0239c6e9ab8c7c973863f185be. Comparisons below are to that
pinned formulation, not every other research route.

## Missing bridge 1: from prime deadlines to arbitrary causal rows
A positive anchor-eligible offset d forces some selected offset a<=d
with a=d or gcd(n-d,n-a)>1. If d is selected, take d; otherwise the
greedy rule gives a strictly earlier blocker. Anchor eligibility excludes
a=0. In particular, a unit mark is handled by self-coverage. Intersect
these possibilities with any sound upper envelope U. The resulting
RowSupport contains a selected positive witness even when no single
prime has a clean-cofactor deadline. This is chronological coverage,
not mere maximal packing.

## Missing bridge 2: from disjoint supports to a fractional dual
For each valid ticket t with support B_t, choose nonnegative rational
credit y_t. At each positive selected offset a impose

    load(a) = sum_{t : a in B_t} y_t <= 1/a.

Then sum_t y_t <= S(n): each ticket has at least one actual selected
witness, hence its credit is bounded by the sum of its contributions
over selected offsets. Interchange the two finite rational sums and use
the per-offset cap. No independent-prime assumption or injection is
used. Multiple tickets may share an owner; the shared offset has only
one capacity. With a certified baseline P, set capacity to zero on P
and 1/a elsewhere; then weight(P) + sum_t y_t <= S(n).

This is the elementary weak-duality direction of a weighted hitting-set
LP, specialized to the actual greedy history. No strong duality or
rounding assumption is needed. Unlike #185's actual-owner weighted cuts,
the candidate incidence and cap here need not know actual owners.

## Prescribed mixed arithmetic certificate
Demand is either a clean prime deadline or an arbitrary anchor-eligible
row in d*d<n. Its support uses the unchanged first deadline upper
envelope U1, and the baseline is the unchanged forced lower set.
ValidFractional checks all nonnegative credits and the cap at every
positive U1 offset, with zero cap on the baseline. The predicate does
not consult the selected set. The arithmetic adapter proves

    deadlineT(n,1) + fractionalCredit(ts) <= S(n).

Every original ValidPacking lifts (one credit 1/D per prime deadline);
the credit is identical, because disjoint supports imply the per-offset
cap. Therefore the earlier ShallowPackingDivergence implies the new
FractionalSupply, which in turn implies full anchored Diverges S.
Neither supply premise has been proved. Any bounded full-cost sequence
bounds every such mixed certificate at exactly the same endpoints.

## Strict gain, actual n=21409
Let H=floor(sqrt(n-1))=146. The arithmetic upper envelope retains 14 and
24. Lean checks that 24,38,50 are outside the forced lower baseline.
The row-38 support is contained in {24,38}, and the row-50 support in
{24,50}; both contain 24. These inclusions and overlap are proved by
finite tables plus arithmetic and the first deadlines of 2 and 3.
The two credits

    y38 = 1/38, y50 = 7/456

sum to 1/24. They fit all capacities, including the shared 24 and the
possible later alternatives. Lean certifies ValidFractional for this
pair and the bound deadlineT(21409,1)+1/24 <= S(21409).
Both individual deadline credits are strictly smaller than 1/24.
Unscaled credits 1/38 and 1/50 overload 24, and Lean proves the
resulting certificate is invalid. This is a falsifier to the certificate
rule without the capacity constraint, not a claimed false bound on full S.

Independent replay enumerates the exact two row supports and finds that
the only earliest clean prime deadlines with supports avoiding the
baseline are (7,38) and (13,128), with supports {24,38} and
{24,50,102,128}. Later deadlines for the same prime only enlarge the
support and decrease credit. Hence the optimal previous disjoint
prime-only credit at this endpoint is 1/38. The new gain over it is
7/456. The optimality enumeration is computational, not a Lean theorem;
the strict two-ticket comparison and arithmetic fractional certificate
are kernel checked. No comparison to the optimum of every other
existing research formulation is claimed.

## Exact next gate
Find, for every threshold C and all sufficiently large n, arithmetic
mixed certificates with baseline plus fractional credit >= C. This
is a sufficient criterion, not known equivalent to divergence. The
new constraints give a target for a sieve-based construction of dual
credits: bound total load at *each* U1 candidate across all scales,
including common early candidates. No averages or primorial-only
arguments suffice. Alternatively, disprove the uniform supply
criterion by a provably bounded sequence of its exact optima; that
would not itself refute full #460.

## Replay
Pinned Lean 4.36.0. Run bash research/cofactor-deadline/check.sh.
It compiles the full package, checks the named transitive axioms,
runs leanchecker on each package module and runs both Python modes
of the old and new regressions. The new modules are FractionalSupport
and FractionalControls. This is a scoped core-Lean audit, not a whole
Mathlib/Lake build. No merge, registry or upstream submission.
