# Same-endpoint mixed prime/owner deficiency core

## Scope

Finite Lean progress toward Erdős #460. Pinned starting parent #207,
b640ffac1fcdbb610777de90ce85519a523fd729. The actual acquisition ledger,
Legal relation, distinct prime ticket bound and elementary prime harmonic
budget are imported from AcquisitionFixedPoint, SeedRetirement, OwnerCuts,
PrimeTicket and PrimeReuseCore. SupportDeadlines supplies the finite greedy
certificate used in the witness. The all-endpoint rough-row supply in
#170 and the short-period retirement in #207 are separate written inputs;
their analytic status does not cross this bridge.

No historical-priority claim. This increment is different from the
uniform low-degree PRIME peeling in #187/#207/#208 and the classical
weighted Hall equivalence in #186/#205. It uses weighted OWNER pruning
which preserves the full cut optimum exactly, and combines the two
deletion systems into a unique maximal terminal sublist.

## 1. Exact owner retirement (Lean)

At one fixed endpoint n, rows are the original (p,j) identities, not
just integer offsets. E(r,q) is the complete Legal prime-label relation,
and O(r,b) holds iff at least one legal q has actual owner tau(q)=b.
All capacities c_b and row weights w_r are nonnegative integer units.
Owners are counted once. For a row selector A, write

    delta(A) = (sum_{r in A} w_r - sum_{b in N(A)} c_b)_+.

N(A) is the complete actual owner neighborhood, computed with the same
unchanged edge relation on every retained sublist.

If owner b has total current incident mass <= c_b, delete every row
incident to b. For every original A, the restricted cut A' has
delta(A') >= delta(A): if b is absent from N(A), no mass is removed;
otherwise removed mass is <= c_b and at least c_b of owner capacity
disappears. Other owners can only disappear, not become new neighbors.
Conversely any cut in the filtered list is the original cut with the
filter intersected into its selector. Thus for EVERY T,

    (forall A, delta(A)<=T) iff (forall A', delta(A')<=T).

This is exact equality of maximum weighted deficiency. It is not a
statement that an owner is assigned all its incident rows, or that
the same capacities may be repeated per prime.

## 2. Interleaved mixed core (Lean)

At every step choose either:
- a prime label with positive current degree <= K; or
- an actual owner with positive current incidence count and total
  incident weight <= its tariff.

Delete its entire current row neighborhood; do not delete individual
edges. Strict list-length descent proves existence of a terminal core.
Every processed prime label is distinct even if owner steps intervene.
The terminal condition is monotone under enlargement of a row sublist:
a terminal sublist of the original survives every allowed deletion.
Consequently the terminal core is UNIQUE as a list, independent of
the order, and is the largest terminal sublist of the original.

Let R>0, R<=Z, and p*w(p,j)<=D*floor(log2 p), p<=n for all rows.
Use the existing #187/#207 distinct-prime budget. For every original
row selector A and the SAME terminal rest T, Lean proves

    R*delta_original(A) <= R*delta_T(A intersect T)
                             + 8*D*K*floor(log2 n).

Each prime step pays its actual removed row mass once, via
legal_batch_bound; each owner step adds ZERO cut error. The prime
budget is paid once globally, not once per round, owner or block.
The actual specialization constructs the complete owner relation
from Legal and the inventory of all positive Fresh offsets <n;
that inventory is duplicate-free. For every surviving row and every
one of its original legal labels q, both

    degree_T(q)>K,
    sum_{r in T incident to tau(q)} w_r > c_{tau(q)}

hold. All retained edges are the original edges. If every original row
has a legal blocker (as required in the written #170 supply), every
retained row still does. For duplicate-free (p,j) with j<J<=Z, the
existing SeedRetirement.same_prime_two_slots_impossible implies degree
counts distinct target primes; that adapter is written here, not a new
separate Lean declaration.

The same theorem also proves

    R*mass(original) <= R*mass(T) + 8*D*K*floor(log2 n)
                                       + R*sum_b c_b.

No lower bound on mass(original) is assumed or proved by the finite
module. No Hall/max-flow theorem is needed for this cut transfer.

## 3. Actual falsifiers and controls

At n=116, J=8, Z=2, R=1, K=3, D=128, use
w(p,j)=floor(128*floor(log2 p)/p). The complete actual Legal
neighborhood of the ten supplied rows is kernel-checked.
Owner times are tau(3)=5, tau(5)=1, tau(7)=25.
The capacities c(1)=0, c(5)=176, c(25)=0 are deliberately NONharmonic
to isolate the finite combinatorial obstruction.

The alternating trace is:

    prime 7: deletes (11,3)
    owner 5: deletes (7,1),(11,1),(11,7),(17,3),(19,3),(31,0)
    prime 5: deletes (11,5),(17,1),(19,1)

One complete prime-only pass followed by one complete owner-only pass
leaves those final three rows and is not terminal. The mixed trace
terminates empty. The Lean witness proves the full actual greedy history
and exact E and O relations on the supplied rows, plus the trace and
the failure of terminality of the one-pass output. It does not claim
minimality over endpoints or that these finite parameters are the
asymptotic ones.

A second actual restricted row at n=116, (7,1), has two distinct legal
owners 1 and 5, weight 36, and capacities 18 each. With K=0 the one-row
core is terminal, both incident owners are individually overloaded,
yet every cut has deficit zero. Lean checks all Boolean selectors.
This falsifies the inference from local owner overload to positive
global deficit; overlapping demand cannot pay twice.

Independent Python reconstructs actual histories by gcd and by
factor-owner scan and checks complete positive rough legal graphs,
three deletion orders, every selector for <=9 rows (deterministic
sample otherwise), exact owner-only optima by owner subsets, and both
nonempty and cascade fixtures. Normal and optimized modes are required.

## 4. Written bridge to the analytic target

With X=log n and the #170 parameters J~(log X)^2, Z=X^A,
R~X^(1/4), choose K=R and actual owner tariffs
c_b = X/(sqrt(log X)*b). Use arbitrary sufficiently fine common
integer scaling M at each finite n. Round demand weights downward and
capacities upward, choosing M so the total rounding errors are o(X).
The normalization w_r=(log P)*log Z/(J*p) satisfies the binary-log
ticket condition with D/M=O(log Z/J)+o(1); choose M large enough
to absorb the ceiling. The scaled prime loss is then
O(X log Z/J)=O(X/log X). Owner retirement incurs no additional
deficit loss. Its raw demand loss in the mass inequality is at most
the entire tariff sum, O_C(X/sqrt(log X)) on a hypothetical sequence
with full strict W(n)<=C. Thus, conditional on the written #170
Omega(X) supply and the #207 short-period deletion, an Omega(X)
terminal core remains at the SAME endpoints; every surviving legal
prime is reused by >R distinct targets, every surviving edge has
period >R, and every surviving owner is strictly overloaded in the
complete-neighborhood incidence sense. Short-period deletion is done
before the mixed core; it is not silently added to the Lean theorem.

The remaining target is to rule out this mixed core at mass Omega(X)
on every sequence n_j -> infinity with FULL strict W(n_j)<=C.
Equivalently it suffices to show its mass is o(X) there (using the
separate written supply); or to prove its complete cut deficiency
is o(X). The finite core is canonical and every cut is preserved
up to o(X), but no arithmetic concentration estimate ruling it out
is proved. In particular one cannot infer an upper bound on
aggregate owner load from individual overload or count a common row
more than once. The n116 balanced control tests exactly this issue.

No divergence proof, explicit bounded full-cost sequence, analytic
formalization, full Mathlib Lake build, or external submission.
Draft only.

## Reproduce

    bash research/owner-deficiency-core/check.sh

Lean 4.36.0, fatal warnings, named transitive axiom audit and separate
leanchecker for both new modules. The full exact-head gate is recorded
separately from the mathematical statements.
