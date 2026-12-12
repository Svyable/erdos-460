# Erdős 460 — prefix-only short-window product capacity

Status: **certified finite bridge**, not full divergence. Base 4f410df
(merged AcquisitionFixedPoint ledger). Lean 4.36.0, core-only. No
unmerged theorem is imported. PR97, PR98 and PR99 motivate the
attack but do not transfer their proof status.

## Exact theorem and proof

Fix an anchored greedy ledger tau at n. All primes <= Y divide n.
Let R be any increasing list of distinct anchor-eligible offsets
in [L,L+Y] below n. Let A contain every positive prime-owner offset
strictly below L, and only offsets below n. For a in A define

    C_a = gcd(n-a, product_{d in R, d>a}(d-a)),
    C = product_{a in A} C_a.

The new theorem **prefix_selected_count_lower** proves

    C < (Y+1)^(K+1)  ==>  #fresh(R) >= #R-K.

Here fresh is the exact imported Ledger predicate, which corresponds
to actual greedy selection via ledger_to_schedule. No candidate
prime, guessed owner, independence, unique owner per row, or future
blocker hypothesis is needed. In particular the prefix suffices:
short_window_fresh_iff_prefix proves that an eligible row is fresh
iff no factor was acquired strictly before L. An earlier owner in
the same window would supply a prime >Y dividing a nonzero gap <=Y.

Each rejected row therefore admits a positive prefix blocker q>Y.
Distinct rows cannot share q, even when their blocker owners coincide.
The product of the distinct assigned primes divides C: each prime
divides the actual owner mark and its gap to the row. Thus if B is
the rejected row count, (Y+1)^B <= C. The theorem follows by monotonicity
of powers. The per-owner theorem strengthens raw mark-height cost to
the gcd with all later row gaps. No future selection is assumed in
computing C.

The earlier candidate-specific variants are also certified, including
prefix_capacity_forces_fresh. The count theorem strictly removes the
candidate-prime and delay hypotheses. Its bound is not an exact
optimization of rejection count: a row with several blockers can
inflate C, and a large blocker can spend several logarithmic units.

## New analytic target (OPEN)

For a disjoint family of windows in the primorial middle band, take
R to be all anchor-eligible rows and A to be the actual positive
prefix owners. Put K = floor(log C / log(Y+1)), and let U be the
window's upper offset. The finite count theorem implies, by ordinary
nonnegative reciprocal summation, the written bound

    M(Y) >= sum_windows max(0, #R-K)/U.

No double counting of selected rows occurs for disjoint windows.
The displayed weighted assembly is written, not separately Lean
formalized. It replaces an ambiguous global excess estimate by a
specific prefix-computable quantity. The next flip is a uniform
lower bound on this sum diverging with Y, or a proof that the bound
itself stays bounded (which would not refute 460). It remains to
control the correlation of actual prefix marks with row-gap products
at increasing cutoffs. Repeated use of owners across windows is
allowed in computing C, not in charging selected mass. Do not use
the same owner-height budget independently across windows to claim
a global bound. Even divergence on exact primorials is insufficient
for the all-input conjecture. The general-n bridge remains open.

## Reproduction

    bash research/window-owner-product/check.sh
    python3 -O research/window-owner-product/middle.py

check.sh builds the imported main-branch parent in a fresh directory,
runs warnings-as-errors, audits 12 named declarations for only
propext, Classical.choice and Quot.sound, and runs Python both ways.
The replay independently compares gcd and factor-reservation scans
on 44 anchors. Across 29,888 overlapping eligible windows, 35,094
selected row incidences are observed and the cardinality lower bounds
sum to 29,914; 22,048 windows have an exact rejection-count bound.
These incidence counts are not independent samples or additive
global reciprocal mass.

middle.py uses exact rational sums on disjoint intervals of width
at most Y, through exact primorial Y=23. Independent direct gcd
and prime-event prefix scans agree. The lower mass at Y=23 is
0.700857340 versus actual middle mass 0.870798057 (ratio 0.804845);
decimal displays are rounded, comparisons exact. This small finite
range provides no asymptotic evidence strong enough to close the
remaining gate.

No full Lake build or independent Comparator replay performed;
no novelty, priority, full solution or registry claim.
