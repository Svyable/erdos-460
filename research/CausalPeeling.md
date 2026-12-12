# Causal peeling: direct first-hit minorant and all-child certificates

Scope: finite Lean-certified reduction, not a solution of #460. Pinned
main at 70d833df35c76fa355398c5545412ef413c5ec8b. Uses the actual
definition-zero Greedy and TranslatedDivergence from the merged
AcquisitionFixedPoint.lean, not a competing greedy definition.
Scanned the live open PRs, especially #101 (rough truncation), #97
(anchor cofactor transition), #93 (owner-count integral), #98
(weighted shadows), and the written small-excess obstruction in #79.
No assumption from their unmerged analytic work is imported here.

## Define / attack

Put C(d) = (0<d<n and gcd(n-d,n)=1). For any predicate T let
F(T)(d) mean C(d) and coprimality of n-d to all n-a with
0<a<d and T(a). The positive part S+ of every actual Greedy scan is
a fixed point of F; F reverses inclusion. Start L_0=empty and U_0=C.
Set L_{k+1}=F(U_k), U_{k+1}=F(L_{k+1}).

Lean proves L_k <= S+ <= U_k, L_k increasing and U_k decreasing.
In particular L_1 admits an entirely owner-free exact description:

    C(d) and for every prime p|n-d and positive j with j*p<d,
    gcd(n-d+j*p,n)>1.

All earlier positive occurrences of every prime factor have failed
the anchor. This strictly contains the ordinary rough minorant
(all prime factors of n-d exceed d). Concrete kernel-checked
control: n=26,d=5,p=3. Second-round strict gain at n=73,d=8
(8^2<73), also kernel-checked.

## All-child Bellman bridge

For every k>=0, U_k=F(L_k), including k=0. Thus L_{k+1}(d)
is equivalent to C(d) and:

    for EVERY r<d with C(r) and gcd(n-d,n-r)>1,
    there EXISTS a with 0<a<r, L_k(a), gcd(n-r,n-a)>1.

The universal candidate-child quantifier cannot be weakened to a
chosen child. This is an exact local arithmetic certificate, not
an analogy to another problem's induction or a guessed blocker.
The RankCertificate structure requires every such child to have
a witness in the proposed family with strictly lower rank. The
soundness theorem puts each certified d in L_rank(d). The finite
reciprocal transfer proves that any family with ranks <=k is priced
at most the minorant cost. A certificate can be constructed without
claiming or using actual membership in the greedy set.

Every unresolved vertex has an earlier unresolved collision of
opposite actual selection status. More strongly, if an actual
positive selected d is absent from L_{k+1}, then there exist
0<a<r<d with a selected and absent from L_k, r anchor-eligible
and rejected, and both consecutive collisions are genuine. If n
is even and every prime below q divides n, there are DISTINCT
primes p,s>=q satisfying p|n-d, s|n-a, p*s|n-r,
2p<=d-r, 2s<=r-a. The prime product uses the pairwise coprimality
of actual selected endpoints; it is not a bound on arbitrary
candidate rows. Thus an accepted d missed at depth k has
d>=1+4*q*k, and both bounds are exact for all d<1+4*q*k.
Without wheel hypotheses the bounds are exact for d<=k.

## Exact remaining analytic gate

Let D(n)=floor(sqrt(n-1)), and define M_k(n) as the exact rational
sum of 1/d for d<=D(n) and d in L_k. The new
FirstHitDivergence proposition is

    for every natural C there exists N such that for all n>=N,
    C <= M_1(n).

first_hit_reduction proves FirstHitDivergence => the merged
TranslatedDivergence target, with no auxiliary distribution,
owner-excess or primorial assumption. More generally the theorem
divergence_of_minorant permits any round and cutoff functions.
The exact-depth equivalence (rounds=n, cutoff=n) is also certified,
but is not an easier analytic problem. This work does not prove
FirstHitDivergence, nor disprove it. A pointwise lower bound for the
explicit first-hit residue predicate, or for a shallow all-child
certificate family, is the intended next attack. Exact primorial
divergence alone does not imply the all-input theorem.
Do not revive the previously obstructed capped-charge estimate.

## Replay / finite evidence

Lean 4.36.0. Warning-as-error exit 0 for the parent and new source;
29 named audits standard axioms only (propext, Classical.choice,
Quot.sound), one of them axiom-free. No admissions or custom axioms.
The executable boolBounds has a certified equivalence to the
propositional bounds. Concrete n=26 and n=73 fixtures use kernel
decide, not native_decide.

Source commits e1876333270666cb769390c6d77aefa5a748eaa7 and
2066a39d3a27747d6887ab3b956a3eba61a0dfd7.
Final Lean SHA256 ad282011ec9c40d9fe439c2836c03cc33a313945a8211fa55341eb5752fe7c3c;
git blob 55e159f71af91661800571e6792d44a76939d16c.
The final committed source matches the checked bytes.

From repository root:

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true CausalPeeling.lean
    c++ -O3 -std=c++17 -Wall -Wextra -Werror causal-peeling-check.cpp -o /tmp/peel460
    /tmp/peel460

Independent C++ test (commit 581675583003ec0e18af84dee4eecd1ec08237cd,
blob 29ad51f7fd3a9e7b22ad58c6c5b300a96975158c) checks every
offset through D for n=2..5000, ten exact primorials P(5)..P(37)
and two repeated explicit fixtures. Prime-incidence chronological
rank scan versus simultaneous two-sided peeling, direct gcd
comparison on small n, monotonicity and sandwich, ordinary rough
inclusion, double-wheel prefix exactness, complete stabilization.
Explicit throwing checks, not assert. Since a common prime of two
different marks divides their positive offset difference, primes
>D cannot affect any prefix collision. Exact reciprocal enclosures
using integer scale 10^12 (not rounded sums). At P(37), n=7420738134810,
D=2724103, strict middle Y<d<=D:

                    count     weight lower (scaled)  weight upper
    rough           104717         847187760283      847187865000
    L1              126444        1073912147933     1073912274377
    L2              134248        1098165879285     1098166013533
    L3              136632        1103028629006     1103028765638
    L4              137006        1103601475943     1103601612949
    greedy=L5       137029        1103641965749     1103642102778

L1 captures ~97.3% and L2 ~99.5% of the finite greedy middle weight.
Stabilization rounds at Y=5,7,11,13,17,19,23,29,31,37:
1,1,1,1,2,3,3,4,4,5. These are finite tests, not an asymptotic rank
bound or proof of divergence. C++ one-pass rank formula is an
independent computational replay, not claimed as a separate
kernel-certified implementation. The analytic gate is not resolved.
No full Lake build, independent referee review, mathematical
priority claim, external submission or merge.
