# Far-period collision energy: an actual-owner bridge for Erdős #460

## Status / scope

New finite Lean bridge on the strict anchored scan at one fixed n. It
does not prove divergence or construct a bounded full-cost subsequence.
Stacked on PR #207 at b640ffac1fcdbb610777de90ce85519a523fd729.
Uses its actual acquisition ledger, Legal relation, complete row accounting
and n106 history, and the distinct-prime divisor budget of #187.
No historical-priority claim. No proof status transfers from #170's
written analytic supply.

Compared with #206 (per-target-bucket bounded multiplicity), #207
(initial short-period retirement and complete prime peeling), #197
(quotient-row adjacency), #202 (rough quotient interval capacity), and
#205 (weighted Hall optimum), the increment is a *translated-period-window*
budget and a *same-label separated-pair* quadratic certificate. The
complete-neighborhood theorem does not ask for any specially chosen
matching or an injective label-to-owner map.

## 1. Exact setup

Let X=log n, J=floor((log X)^2), R=floor(X^(1/4)), Z=X^A for a fixed
A>=1, as in #170. The duplicate-free row inventory G has target primes p
in disjoint dyadic blocks (P,2P], j<J, j<n/p, and positive hit a<n.
The full translate n-a is Z-rough (in #170 this follows from its rough
cofactor and p>Z). Every row has a nonempty complete Legal neighborhood
of q: q prime, q!=p, q|cofactor, Z<q, 0<tau(q)<a and Rq<p.
Here tau is the actual strict anchored acquisition ledger, not a freely
chosen residue representative. Write

    w_r = log(P) log(Z)/(J p),    D = sum_r w_r,
    W = sum_{0<b<n, selected b} 1/b.

All assertions below hold for subsets of this inventory, including the
#207 retained core, with their original complete legal neighborhoods.
The old supply D >>_A X on the relevant full graph remains a written
input. Retiring o(X) preserves it if that input is valid.

For each incident label q let F_q be the complete fibre of rows for q,
b_q=tau(q), and k_q(r)=(a_r-b_q)/q. The actual period is an integer
at least one, not a residue class. For integer T>=1 define

    L_q = sum_{r in F_q} w_r
    M_q = max_{r in F_q} sum_{s in F_q : |k_q(s)-k_q(r)|<T} w_s
    F_q(T) = sum_{ordered (r,s) in F_q^2 :
                       |k_q(s)-k_q(r)|>=T} w_r w_s
    M(T) = sum_q M_q
    E(T) = sum_q (b_q / floor(log2 q)) F_q(T).

The empty fibre has M_q=F_q(T)=0. Ordered pairs are intentional; the
diagonal is excluded for T>=1. No charge is added for a duplicate row.
A label shared by different target primes is not split into artificial
new owners.

## 2. The quadratic bridge (finite Lean + exact rational scaling)

For any nonnegative finite fibre, the near/far partition gives

    F_q(T) = L_q^2 - sum_r w_r * near_q(r)
           >= L_q (L_q-M_q)
           >= (L_q-M_q)_+^2.

This uses no probabilistic approximation. It holds for any assigned
sub-fibre with the same full-window upper cap; deleting rows cannot
increase either near mass or far pair energy.

For any actual legal assignment, let l_q be its assigned mass. Its
mass sums to D, so

    (D-M(T))_+ <= sum_q (l_q-M_q)_+.

Cauchy with resource u_q=floor(log2 q)/b_q gives

    (D-M(T))_+^2
       <= (sum_q u_q) (sum_q F_q(T)/u_q).

At one actual owner b the product of its distinct prime labels divides
n-b. Therefore

    sum_{q : b_q=b} floor(log2 q) <= floor(log2(n-b)),

and the actual owner budget, counted once, yields

    sum_q u_q <= floor(log2 n) W.

Thus the new exact bridge is

    (D-M(T))_+^2 <= floor(log2 n) W E(T).                  (ENERGY)

This is a same-endpoint inequality for the complete original graph.
No fractional-matching or distinct-owner assumption is needed. The
kernel also verifies a linear variant for arbitrary common-scale caps
and energy upper bounds. In the exact Nat formulation, let
p_q and e_q be capacities and charges with F_q<=p_q e_q,
b_q p_q<=A0 floor(log2 q), and A0<=b cost(b).
Then the conclusion is

    (D - sum M_q)_+^2 <= (floor(log2 n) sum cost(b)) sum e_q.

All weights here are nonnegative scaled integers. For rational inputs,
choose a common denominator of the row weights, near caps, p_q, e_q
and cost(b), where e_q=F_q/p_q in the same scale. The two-factor bound
scales on both sides by the square of that denominator. Taking p_q=u_q
and cost(b)=1/b gives (ENERGY); finite nonnegative real weights follow
by continuity, or directly by the displayed real Cauchy proof.
The Real adapter is written; the exact scaled Nat apex, weighted
Cauchy and owner partition are in FarPeriodEnergy.lean.

The theorem also proves every b in its exact owner inventory is
positive and Fresh for the *actual* Ledger. No arbitrary surrogate
owner list can be counted in W.

## 3. New all-endpoint shifted-window retirement (WRITTEN)

We can make the total M(T) negligible for T *larger* than the previous
R-period cutoff, without a localized prime distribution estimate.

Fix one q and one integer period k. Every row there hits the same
a=b_q+kq. Different primary primes within that group divide the same
positive integer n-a. The duplicate-free slot inventory implies they
are distinct: fixed p and a determine j. Consequently

    sum_{rows at (q,k)} w_r
        <= X log Z/(J R q).

This is the real analogue of #207's certified fixed_period_budget;
it uses no owner separation. The quotient m_q=(n-b_q)/q is integral.
At a legal period k, m_q-k=(n-a)/q is positive and Z-rough.
For any positive squarefree M whose prime factors are <=Z, each
eligible period in any interval of length L is in one of phi(M)
residue classes modulo M, shifted by m_q. Therefore its number
is at most L phi(M)/M + M, uniformly in the center and in the
actual owner quotient. For a near window L=2T-1, allowing a
negative lower end only enlarges the upper count.

The elementary Euler-product comparison in #207 gives
sum_{q<=n prime} 1/q <= e log(1+X). Summing the fixed-period bound,

    M(T)/X <= e*(log Z log(1+X)/J)
                    * [(2T-1)/R * phi(M)/M + M/R].         (WHEEL)

The maxima in M_q can be chosen independently AFTER observing the
entire actual graph. This is why the translated, uniform count matters.
There is no CRT assumption on n or on the centers.

For an explicit growing width, put y=floor(log R/(4 log log R))
for sufficiently large R, and M=product of primes <=y.
Then y<=Z and M<=y^y<=R^(1/4) for sufficiently large R.
Also phi(M)/M <= 1/H_floor(y) = O(1/log log R), by expansion of
the finite Euler product over all positive integers <=y.
Choose

    T=floor(R sqrt(log log R)).

Here T/R tends to infinity. The bracket in (WHEEL) is
O(1/sqrt(log log R)) + O(R^(-3/4)); the prefactor tends to e A.
It follows unconditionally, uniformly over endpoints and all permitted
inventories, that

    M(T) = O_A(X / sqrt(log log R)) = o(X).                 (SHIFT)

No bounded-W or supply hypothesis is used. No increasing CRT modulus
is imposed on n; the auxiliary wheel only counts residues in a given
interval. This is not the claim that every fibre's total mass is small:
only its largest local period-window mass is small in aggregate.

The analytic comparison, wheel count, real logs and limit are WRITTEN.
The exact finite tests verify the period grouping, shifted wheel counts
and near/far inequalities in genuine histories. They are not a formal
analytic limit theorem.

## 4. Exact arithmetic pair support and the remaining implication

For a common legal q, the kernel proves the following equivalence:

    |k_q(r)-k_q(s)| >= T  iff  |a_r-a_s| >= T q.

Both hits satisfy the true acquisition progression from b_q.
If q>J and T>=1 the two primary primes must be different: two
slots of the same p with q dividing both cofactors would have a
nonzero slot-index difference divisible by q, which is impossible.
These are therefore genuinely separated cross-target incidences.

The energy can be rewritten exactly, without a choice of blockers,
as the weighted two-row sum

    E(T)=sum_{r,s} w_r w_s
       * sum_{q in Legal(r) intersect Legal(s), Tq<=|a_r-a_s|}
                   tau(q)/floor(log2 q).

Such q divide gcd(c_r,c_s), and also divide a_r-a_s. Retain the
actual owner constraint; replacing tau(q) by a bound may give a
relaxation but does not automatically prove the required estimate.
The kernel certifies the far-gap equivalence and distinct-target
property. The displayed reordered real sum is written.

Assume on the SAME unbounded endpoints W(n)<=C. If the #170 supply
is valid, D_core>=c_A X for some c_A>0, after the old o(X) deletions.
By (SHIFT) and (ENERGY),

    E_core(T) >= (D_core-M_core(T))_+^2/(floor(log2 n) W(n))
              >>_{A,C} X.

Thus the sufficient new analytic target is

    E_core(T) = o_C(X) on the SAME bounded-FULL-cost endpoints.

Proving it excludes the bounded sequence and resolves the positive
alternative. No proof of that estimate is claimed. In particular
a single-label pointwise incidence upper bound cannot simply be
squared without controlling its dependence on q and b_q.

This is stronger structural information than high degree alone:
mass cannot concentrate into one short translated cluster per label,
and a bounded-cost countersequence would require macroscopic
weighted far-pair collisions of the *same prime*. All cross-label
correlations, including co-owned labels, have been absorbed into a
single actual owner divisor budget. Analytic tools for two-target
common divisors or separated incidence moments are now directly
applicable to the written scalar E(T), rather than an owner matching.

## 5. Genuine falsifier and controls

At n106 the two rows (13,1),(11,2) have sole legal label 7,
owner b=1, hits 15,29 and periods 2,4. For unit weights the initial
window k<=1 is empty, but the centered T=3 near window has mass 2,
and far energy is 0. At T=2 the far energy is exactly 2 (two ordered
pairs). Thus deleting only the initial period prefix cannot replace
the maximum of translated windows in (ENERGY). The parent certified
the entire genuine greedy history; actual106_shifted_window imports
that certificate and proves the arithmetic at that actual endpoint.
The control does not refute the asymptotic shifted-window estimate.

The independent exact Python replay compares two complete greedy scans,
checks the full graph and three legal assignments at each endpoint,
tests shifted wheel counts, distinct primary targets and gap equivalence,
owner bit budgets and the complete/assigned quadratic inequality.
It also tests empty cases, multiple co-owned labels, threshold equality
and 2000 deterministic integer Cauchy examples including zero capacities.
All checks use explicit exceptions; optimized Python retains them.

## 6. Reproduction and status boundary

    bash research/check-far-period-energy.sh

The script builds exactly the core dependency closure on pinned
Lean 4.36.0 with warnings fatal, audits every named new theorem and
all printed imported axioms, runs leanchecker when present, and
replays Python normally and optimized. It does not run unrelated
Mathlib modules. The PR body distinguishes exact-head local evidence
from remote CI. No final #460, analytic upper bound, literature-wide
novelty claim, merge, registry or external submission.
