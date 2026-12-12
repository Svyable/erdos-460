# Weighted first-hit quotient shadows

Status: finite Lean-certified increment, not a solution of Erdős 460.
Parent PR81 at 8f70bec9b49f0fd4ec7804b821ef5c2707bb6f85.
No existing branch changed. The strict anchored scan and ValidFactor
are imported from the parent Lean files (no parallel greedy model).
The requested goal is full strict divergence or a bounded subsequence.

## Updated frontier

Read PR79 at 8ebf9683d91feab02144d43592bc90bdb705c9c5,
research/DelayObstruction.md (actual source inspected).
It presents a written counterargument to the small-excess condition
on exact primorials: localize the simultaneous-prefix covering lower
bound to p>2^(Y^(3/4)), then use exponential-sum equidistribution and
an upper sieve of floor(n/p)-j to bound early acquisition reciprocal
mass by O(J+1) for J<=log Y. Conditional on those written estimates,
E(T) is at least c log Y for T<=b log Y, for every assignment.
The Suzuki input, sieve and prefix-cover argument were not independently
verified or kernel-certified here. This is a serious obstruction to
the earlier proposed all-input small-excess lemma; if valid, the
primorial counterexample already refutes that all-input formulation
after matching log n comparable to Y and qualification cutoffs.
Do not infer bounded middle mass or full divergence from it.
Do not infer that the entire clipped mass vanishes from the
obstruction on the localized high-prime range.

## Exact new theorem

Let D^2<n. Take a duplicate-free list L of actual selected owner
offsets a<=D and nonunit divisors d<=D of n-a. Suppose a>K*d for
every pair (a,d). The K first positive multiples of d occur at

    r_i=n mod d+d*i, 0<=i<K,
    k_i=floor(n/d)-i, d*k_i=n-r_i.

The residue is positive because d is coprime to the anchor. All
r_i precede a and are rejected. Each k_i is composite and has a
genuine earlier blocking divisor q coprime to d with q<=r_i-b,
where b is the actual earlier owner (possibly 0).
Across distinct owner-factor pairs all k_i are distinct. This
is first-hit localization of the previous whole-shadow packing,
independent of eventual owner except for the delay hypothesis.

For a nonnegative integer scale S define w(k)=floor(S*k/(n-D)).
Each first quotient carries at least floor(S/d) credits because
n-D<d*k<n. For any finite list C containing all these composite
quotients,

    K * sum_{(a,d) in L} floor(S/d) <= sum_{k in C} w(k).

C can be localized to the candidate first-hit windows; arbitrary
larger lists are valid but weaker. The more general weighted_first_pool
theorem accepts any nonnegative integer weights v(a,d) and w(k) with
v(a,d)<=w(k) on the corresponding first hits. No independence,
unique blocker choice or overlapping quotient charge is assumed.

**Anchor separation.** Retain only k_i coprime to n; let c_d be
their number for a pair. Since d is coprime to n, r_i passes the
anchor iff k_i does. Every retained quotient has a positive earlier
selected blocker. For a list C_+ containing these witnessed quotients,

    sum_{(a,d) in L} c_d * floor(S/d) <= sum_{k in C_+} w(k).

This is the actual positive-owner currency, not K times every
factor's mass. The predicate retaining first hits is explicit
and the filtered pool remains duplicate-free. No claim that
c_d is bounded below uniformly: the anchor-only delay families in
earlier research preclude that. No claim that different quotients
have different blocker primes or owners.

**Tightness guard.** If every d divides S, and C is precisely the
full firstPool, then the reverse inequality is

    (n-D) * sum_{k in C} w(k) <= n * K * sum floor(S/d).

Therefore the raw weighted transformation has multiplicative
distortion at most n/(n-D). Merely replacing owner-factor mass
by the identical quotient pool does not improve the asymptotic
bound. An independently priced capacity of the localized pool
is needed; the finite inequality is not an analytic compression
theorem. This reverse bound is also Lean-certified.

## Certification

New source research/WeightedShadow.lean.
First certified source commit 33fab5795cbbb9a91d5dd43d70032d1bc5710701;
strengthened final source c0be0c62e225789f4be5e07802496aa53227e1f0.
Lean 4.36.0, core-only imports of certified OwnerWall and
QuotientShadow. Warnings-as-errors exit 0; 18 named axiom audits,
all subsets of [propext, Classical.choice, Quot.sound], no admissions
or custom axioms. Source SHA256
c2b73393c51f484c88fb7af2774a06fbb0a92a0e1f649ecb0249371a685fa751
and git blob 86ed75af1b43d9357c2741e4437d08317296726d
match the local final checked source and GitHub commit.
Earlier elaboration and lint failures were repaired before commit.

Run from repo root:

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o OwnerWall.olean OwnerWall.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o QuotientShadow.olean QuotientShadow.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true WeightedShadow.lean
    python3 -O weighted-shadow-check.py

Replay commit 08d8e8974573d3759ac8ede99154a59639a401a7.
Fresh checkout of that commit ran both Lean and optimized Python,
exit 0. The subsequent reverse-tariff extension was checked locally
with the same toolchain and exact blob. The replay uses an independent
prime reservation scan (primes>D cannot block an offset<=D) and a
direct gcd scan compared through n=5000 and D<=3200; all divisors
2<=d<=D are tested, not only primes. Exact integer reciprocal scaling,
no assertion stripping under -O. 4999 consecutive anchors plus
seven primorials (5006 cases), four K thresholds 1,2,4,8.

Consecutive-anchor raw first-hit counts by K: 13644, 9168, 2584, 144;
positive-hit counts: 4361, 4234, 1315, 74.
At P(23), D=14936, K=4, 130 delayed owner-factor pairs yield 520
distinct first quotients, only 34 positive-eligible. Scaled LHS
raw 1354739687156 and positive 71053019829, in units of 1e-12.
At K=8, 384 raw hits and 32 positive. These are finite exact tests,
not a proof of limiting ratios. The optimized checker exercises
the forward bound and anchor split; the reverse theorem is
kernel-checked, not separately included in that Python replay.

## Next unavoidable obligation

Find an independent weighted upper bound for the positive-blocker
quotient pool, with actual chronology and shared-owner capacities,
and separately price the anchor-blocked pool. The raw transformation
is tight and cannot be counted as compression. In view of the
written PR79 obstruction, do not assume small excess even for an
optimized witness assignment. The full pointwise selected-weight
lower bound and the bounded-primorial-middle alternative are both
open. No full Lake build, independent mathematical referee review,
asymptotic result, novelty claim, merge or external submission.
