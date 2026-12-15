# Distinct-prime causal rank: quadratic depth and the prime-anchor obstruction

Status: finite Lean-certified strengthening and obstruction, not a solution
of Erdős #460. Stacked only on PR119 at its unchanged exact head
4af1d0c449b3b1fdba99e8265d1b145470105b4d. No changes to existing branches.
Scanned the newest PRs including the fixed-factor-rank obstruction, the
anchor-sink obstruction, narrow candidate supply, and synchronized block
criterion. None supplies a certified pointwise weighted lower bound.
No analytic theorem from another branch is assumed.

## Arithmetic attack

The previous all-child certificate gives a descending actual path
d>r>a for each selected d absent from lower(n,k+1), where r is an
anchor-eligible rejected candidate, a is an actual selected mark
absent from lower(n,k), and the two adjacent collisions are genuine.
In particular, choose p dividing n-d and n-r, and s dividing n-r
and n-a. The two selected marks n-d and n-a are coprime, so p!=s.

Repeat down k steps. Crucially, the p label at each step divides
a different actually selected mark; the resulting list P is nodup.
It is NOT merely a list of arbitrary graph vertices or blocker choices
and does not count prime labels more than once.

For even n with every prime below q dividing n, every collision gap
is at least twice its prime label. The new certified rank_prime_chain
produces k distinct odd prime labels >=q with

    1 + 2*q*k + 2*sum(P) <= d.

Distinct odd labels >=q have sum >= q*k+k*(k-1). This exact finite
inequality is proved in Lean by removing the minimum of a nodup list
and applying the induction hypothesis with lower cutoff q+2.
Thus every selected d missed after k rounds satisfies

    1 + 4*q*k + 2*k*(k-1) <= d.

Both bounds are exact at every d strictly below this threshold.
This is stronger than the previous linear 1+4*q*k bound. It does
not bound the number of high-rank vertices in an asymptotic band.

For arbitrary n, including odd n, use each positive gap >= its prime
label, and the second prime >=2. The general chain has

    1+2*k+sum(P) <= d,

with k distinct primes >=2. Applying the odd-label lemma to
the injection p -> 2*p+1 proves

    2+8*k+k*(k-1) <= 2*d.

The general exactness threshold is 2*d<2+8*k+k*(k-1).
Let depth(D)=floor(sqrt(2*D))+1. Since 2D<depth(D)^2,
all d<=D are determined by depth(D) rounds. In particular the
strict-middle cutoff D=floor(sqrt(n-1)) needs O(n^(1/4)) rounds
rather than O(sqrt(n)) rounds. This is a deterministic depth
bound, not a computational complexity guarantee or a bound on
the required number of rounds independent of n.

depth_cost_exact identifies the actual harmonic prefix with the
explicit sublinear-depth minorant; sublinear_depth_divergence
certifies MinorantDivergence depth id <-> TranslatedDivergence.
The equivalence uses the FULL cutoff n, not just the middle.
The middle equality is exact, but no additional tail comparison
is silently imported.

## Direct attack on the first-hit analytic gate

For any positive d<n whose entire positive prefix through d is
anchor-coprime, lower(n,1,d) iff every prime factor of n-d exceeds d.
Indeed, a prime p<=d dividing n-d cannot equal d, since then it
would divide n and violate eligibility. The earlier positive offset
d-p is anchor-eligible and collides via p, excluding d from lower 1.
Conversely the rough inclusion is already certified by the parent.

This applies to every PRIME anchor n and every d<n. Therefore

    minorantCost n 1 D = roughPrefixCost n D   (Prime n)

exactly, not just asymptotically or on average. The earlier numerical
improvement at primorials cannot be extrapolated to all input types.
In particular FirstHitDivergence requires the genuinely hard
rough-prefix lower bound along primes. This is a necessary
subproblem, not a falsification of FirstHitDivergence.

More generally, if a first-hit accepted offset d has a prime
factor p<=d of n-d, then p<d and there is an actual distinct
anchor prime s|n with s|d-p and s<=d-p. This proves that every
nonrough first-hit gain must be explained by a concrete anchor
divisor. It localizes the possible improvement; no lower sieve
or distribution of such gains has been established.

The next analytic gate is still an actual weighted lower bound
(or bounded complete subsequence). In particular neither the
rank bound nor first-hit prime-anchor equality proves any
uniform divergent mass. To advance further, control the
reciprocal mass carried by shallow certificates on the same
endpoint, not just their maximum possible rank; or establish
the pointwise rough lower bound on the prime-anchor subproblem.
Do not revive the obstructed small-excess assumption.

## Replay

Lean 4.36.0, import exact parent CausalPeeling and AcquisitionFixedPoint.
Warning-as-error exit 0, 16 named audits all standard axioms
[propext, Classical.choice, Quot.sound]. No admissions or custom axioms.
Initial elaboration errors repaired, no failed theorem in committed file.
Source commit 589bdda856a235322a39a0afdcf9e209218df897,
git blob 3042f0c0cfd28dcb49ed21d963f4b139a674bbfa,
SHA256 7be9d8469d6dc2f8b82680bdf67c67808355965f7ca7ae04690f9c7f58a037e3.
Fresh detached branch checkout at bf6498f02409b8a4e09bb207bf3222a3f5d8b57d
replayed all three Lean files and the C++17 checker, exit 0.

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o CausalPeeling.olean CausalPeeling.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true DistinctPrimeRank.lean
    c++ -O3 -std=c++17 -Wall -Wextra -Werror distinct-prime-rank-check.cpp -o /tmp/460-rank
    /tmp/460-rank

Independent prime-incidence scan with explicit actual chain reconstruction,
checked against direct gcd scan and first-round predicate for n=2..5000:
4,999 anchors, 669 prime anchors, 59,342 selected rows, 7,458 proper
first-round rows, 5,339 nontrivial chains, 5,409 chain labels.
Ten exact primorial cases through P(37) also checked. At P(37) alone:
137,030 selected rows through D, 21,727 proper first-round rows,
10,585 nontrivial chains, 13,786 labels, maximum rank 5.
All checks use explicit throws, not assertions removable by optimization.
The chain labels are distinct WITHIN a path; no claim of disjointness
across different paths is made. The finite checker is not an asymptotic
proof. No full Lake build, independent referee review, priority claim,
merge, or external submission.
