# Adaptive deep-rough profile (Erdős 460)

## Status and exact specification

No solution or bounded sequence. Written implication of the analytic
estimate in PR #95; independent finite Lean proof and exact checker.
The same endpoint is used for every band. No averaging or convention
switch.

Base at creation 4adf6820ddf3083584cd6299e9d1063e7a0556b9.
Read PR95 original 96c08d858780536cbed3acaf4bee17544bc1ea99 and
observed live 01562f192be3827fefe0bb5c4ba46e06945653c9, including the
additional finite UpperBudget reduction. Main advanced independently.
Orientation: Svyable/unsolved-math-lab AGENTS.md retrieved; SOUL.md
not found at repository root. No registry, dashboard, or external
submission. Prior written sieve result is not promoted to Lean status.

For n>1 let B_b(n) be the positive offsets 0<a<n accepted by
greedy scanning marks n-a in decreasing order; b=true also requires
coprimality with the anchor n, b=false does not. The weight is
sum_{a in B_b(n)} 1/a. Set P^-(1)=infinity. For exact primorial n=P(Y),
D=floor(sqrt(n-1)); the residual is the strict middle Y<a<=D.
All estimates below use that same n, not a density statement.

## Written analytic reduction: adaptive threshold with summable cost

Use the written uniform estimate (1) in PR95, UpperBand.md:
with X=log n, sufficiently large absolute C, sufficiently small c>0,
(C X^2 log X)^(1/3)<=W<=X^0.9 and 1<=F<=exp(c W^3/X^2),

  sum_{a selected, ceil(exp(2W))<=a<=D,
                   P^-(n-a)<=F a} 1/a
     <= K [1/X+(log X+log F) X^2/W^3].

This is a premise from that written proof candidate, not a theorem
imported into Lean; all deductions in this note are elementary given
that uniform estimate. In particular this note does not independently
certify Suzuki's exponential sum, the two-variable sieve or their
uniform constants.

Let 1<=H=H(X)<=sqrt(log X). Fix 0<c'<c and take C sufficiently
large also that c'C>=2. Put

  W_0=(C X^2 log X H^2)^(1/3),
  W_j=2^j W_0,          0<=j<=J,
  J=max{j>=0: W_j<=X^0.9},
  L_j=ceil(exp(2W_j)),
  F_j=floor(exp(c' W_j^3/(X^2 H (j+1)^2))).

For large X, J exists, J=O(log X), and all parameters are in the
stated range of PR95. Floors are harmless: F_j>=1 and
log F_j<=c' W_j^3/(X^2 H (j+1)^2)<=c W_j^3/X^2.
Since 8^j/(j+1)^2 increases, F_j is nondecreasing. Define

  Phi_n(a)=max{F_j: L_j<=a}  for a>=L_0,
  Q_b(n;D)=sum_{a in B_b(n), L_0<=a<=D} 1/a,
  Q_*(n;D)=sum_{L_0<=a<=D, 0<a<n,
                       P^-(n-a)>Phi_n(a) a} 1/a.

Q_* has no greedy input. All of its offsets are forced in both
scans, since a common prime would divide a positive difference <=a
(including the anchor difference a). For every selected offset in
the gap Q_b-Q_*, at least one active j has P^-(n-a)<=F_j a.
Charge to the union of these tails, upper bounded by their sum.
Overlaps are allowed; no disjointness assumption is needed.

Applying the written estimate to each tail, the exact gap is
nonnegative and bounded by

  K [(J+1)/X
     + (log X) X^2/W_0^3 sum_{j=0}^J 8^-j
     + c'/H sum_{j=0}^J (j+1)^-2]
  = O(log X/X + 1/H^2 + 1/H)
  = O(1/H).

The constants are uniform in n,D,b,H. Here D<n; if D<L_0 the
band is empty and the assertion is immediate.

Two useful regimes:
* H=1 gives a bounded-error replacement starting at
  log L_0 asymptotic to 2 C^(1/3) X^(2/3)(log X)^(1/3).
  This is smaller than the original vanishing-error cutoff of PR95.
  Boundedness, unlike a precise vanishing-error asymptotic, is
  preserved by this replacement.
* H=(log X)^(1/4) gives log L_0 asymptotic to
  2 C^(1/3) X^(2/3)(log X)^(1/2), still smaller than PR95's
  X^(2/3)(log X)^(2/3). The error is O((log X)^(-1/4)), and
  log F_0 asymptotic to c'C (log X)^(5/4). Thus even at the
  first retained scale F_0 exceeds every fixed power of log n,
  while higher scales increase the factor gap further.
  This does not claim a fixed power of a at subpower offsets.

For either choice, at n=P(Y), for large Y, L_0>Y and L_0<D.
The selected middle weight is exactly its lower portion plus
Q_b(n;D), hence

  M_b(Y) = sum_{a in B_b(P(Y)), Y<a<L_0} 1/a
           + Q_*(P(Y);D) + O(1/H).

The prefix through Y has weight 1 for the anchored scan only.
For the unanchored scan this is just a strict middle identity,
not a claim of its primorial prefix behavior. No identification of
rough/proper labels across adjacent endpoints is made.
On the anchored primorial sequence, the known bounded tail and
prefix reduction imply a bounded subsequence iff BOTH displayed
nonnegative residuals are bounded on the SAME sequence. For arbitrary
n one retains all lower offsets 1<=a<L_0. Divergence of either
residual uniformly on all n would suffice for the corresponding
pointwise theorem; divergence only on primorials would not.

The new flip target is strictly narrowed in the upper arithmetic
component, and the greedy-dependent region is smaller. The proof
does not assert that either residual diverges or is bounded. In
particular the cost O(1/H) cannot be used as an upper bound for Q_*.
The estimate only discards a fringe of selected points, not the
forced deep points. Taking a huge multiplier outside the allowable
range is not justified.

## Finite Lean certificate

Profile.lean imports main's exact core-only Delay.lean for the
prime-factor/divisibility lemmas. Its Scan is the full positive
offset iff for either Boolean anchor convention; no change in
strict cutoff. deep is computed by checking nonunit divisors up
to F*a. deep_iff proves the equivalence with the prime test;
deep_forced proves actual selection. profile is the intersection
of all active tests with the strict slice; profile_forced uses
a base test (L,F) with F>=1. gap_has_fringe finds an actual active
tail whose test failed. profile_sandwich proves both sides of the
finite weighted bound; same_endpoint gives the one-sided bill for
each scan, no factor two. All weights are natural, so choose
w(a)=K/a for 1<=a<n with K a common multiple of the offsets
(e.g. n factorial) to recover the exact rational reciprocal identity.
The list of targets may be arbitrary in the theorem; actual sums
use List.range n (each offset appears once; zero excluded by within).

Seven named audits. No Mathlib adapter or full Lake build claimed.
No analytic asymptotic estimate formalized.

## Computational replay

replay.py independently compares gcd and prime-event scans on the
strict cutoff, uses Fraction harmonic weights, checks profile via
both least-factor and direct-divisor tests, including overlapping
and unsorted bands. Positive gap, equality, inactive next band,
unit, strict boundary, and falsifiers for dropping base or F>=1.
Primorial split checks on exact endpoints through Y=13. Exact
geometric and square-series finite inequalities; no claims about
asymptotic numerical accuracy. Normal and optimized Python both
run with explicit exception checks.

Replay: bash research/adaptive-deep/check.sh

## Residual

Establish uniform divergence of the lower-plus-adaptive-deep weight,
or a single unbounded endpoint sequence on which both terms stay bounded.
