# EXACT MISSING IMPLICATION: unconditional synchronized forced-tail localization

Strict anchored Erdős #460; no resolution or bounded subsequence.
Parent PR #131, pinned commit 5a3045a40f3fbc313e795a180deb4c0f1d57fcd0.
Compare #120's upper transport and #134's relaxed arithmetic gate; neither
analytic sieve result is imported. This is transport of the entire forced
tail at an arbitrary age cutoff A, not of the selected proper component.

## PURE: finite transport

Let D(n)=floor(sqrt(n-1)), and T(n)=sum_{1<=d<=D(n), P^-(n-d)>d} 1/d.
The unit is rough. For 1<=A<=D(n) define U(n,A) by restricting to
A<=d<=D(n), and V(n,A)=T(n)-U(n,A), the actual lower prefix.

For any h,H natural with n>=2 and n+h<(A+1)^(H+1), the new theorem is

    |U(n+h,A)-U(n,A)| <= h*(1/A+H/(A+1)).             (1)

Moreover U(n+h,A)<=U(n,A)+h/A without a height restriction.

Proof: align each old mark at age d with the new age d+1. An aligned
survivor loses 1/d-1/(d+1). The sum of these losses telescopes to at
most 1/A-1/(D+1); the possible top-boundary term costs at most the
remaining 1/(D+1), where the aligned old interval ends at D.
The lower-boundary entering age A contributes at most 1/A. The only
other loss is expiry at new age p>=A+1: the earlier mark had no
nonunit factor below p, but now fails the roughness test. Hence p is
prime, and p divides the new endpoint. Distinct such primes form a
list with product dividing the endpoint, as Lean proves. If there
are k, then (A+1)^k<=endpoint<(A+1)^(H+1), so k<=H. The exact
rational expiry bill is <=H/(A+1). Iterating gives (1). No sieve,
averaging, distribution hypothesis, or change of anchor convention.

The imported parent Expiry.lean proves the literal strict cutoff,
prime-factor characterization and aligned-cell equality. New named
theorems include expired_height, expired_count, slice_bill_height,
tail_step_exact, tail_block_height, split_weight, synchronized_sample,
forward_tail_growth, and forward_witness.

## EXACT MISSING IMPLICATION (written elementary limiting adapter)

For each sufficiently large integer r partition the dyadic integer range
[2^r,2^(r+1)) into consecutive blocks I of length r^2 (last block may
be shorter). Set A=r^4, H=r+1. Then A^2<2^r for all sufficiently
large r. On a block, the hypotheses of (1) hold, and any two points
differ in U by at most

    delta_r = r^2*(1/r^4+(r+1)/(r^4+1)) <= 1/r+2/r^2.

Let

    K(I) = min_{m in I} V(m,A) + (1/|I|)*sum_{m in I} U(m,A).

Every U(m,A) differs from the block mean by at most delta_r. Hence
each T(m) differs from V(m,A)+mean U by at most delta_r; taking
minima gives |min_I T-K(I)|<=delta_r. All endpoints in the blocks
are actual integers; the tail average and lower minimizer are from
the SAME block, and this is not a density-one implication.

The exact remaining claim is:

    for each C there is r0 such that every block I in every r>=r0
    satisfies K(I)>=C.

It is equivalent to the strict forced-weight flip T(n)->infinity,
because the partition covers every sufficiently large integer and
delta_r->0. Conversely a bounded K(I) along unbounded r produces a
bounded forced-weight subsequence by choosing actual lower minimizers.
Neither inequality nor such a subsequence is proved here. A bounded
forced subsequence alone would NOT falsify full greedy #460.

This exact equivalence is written; the finite synchronized comparison
is Lean-certified. The elementary dyadic limiting adapter and real
asymptotic quantifier transport are not formalized. A raw dyadic mean
lower bound, independent lower/upper minima, or a normal-order result
cannot substitute for the missing uniform block inequality. The
forward_witness theorem also permits a high future-tail witness in a
window of length O(A) to certify a lower bound at n, but no uniform
existence of such witnesses is asserted.

## Replay

Parent: 23 named audits; new: 16 named audits, all standard axioms only.
All new finite statements unconditional. Independent exact Fraction
checker tests product height, prime membership, one-step balance,
multistep transport, synchronized samples, actual finite block minima
versus means, positive/falsifier/strict-square boundary and primorial
expiry bursts. Normal and optimized Python produce identical results.
Lean core uses only Init through the pinned parent, no Mathlib.

    bash research/forced-expiry/replay-tail.sh

No full Lake build, proof of divergence, Palomar submission, priority
claim or merge. Exact-head CI separately required.
