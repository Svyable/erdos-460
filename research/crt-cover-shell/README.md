# Erdős #460 — exact chronological CRT cover and square-shell lift obstruction

**Verdict: EXACT MISSING IMPLICATION; not a resolution.** Written exact finite
theorem, independently computed residue/scan replay, candidate Lean awaiting
exact-head kernel CI. No priority or external submission claim.

Source: main f1f50e81bb4cd59aa74103974ea60395b4770859,
research/AcquisitionFixedPoint.lean (the actual anchored strict Greedy;
anchor 0 selected, 0<a<n charged, no convention switch), Lean 4.36.0.
No new arithmetic or analytic axioms.

## Exact finite result

For D<n and a proposed prefix B subset {0,...,D}, put r_p=n mod p for
each prime p<=D. Define safe residues A_p={r:0<=r<p and at most one b in
B has b mod p=r}. Define E_{p,r} as the missing offsets d<=D with
d mod p=r and an earlier b in B with b mod p=r.

Then the actual greedy prefix equals B iff every r_p is in A_p AND
union_{p<=D} E_{p,r_p} is exactly the complement of B in [0,D].

Proof. Necessity: selected marks are pairwise coprime; rejected d has
an earlier selected b sharing a prime divisor p of n-d and n-b, so
p divides d-b and p<=D. Sufficiency: induct on d. Selected rows cannot
conflict with any earlier selected row (any prime conflict has p<=D).
Every rejected row has its earlier witness present. Includes zero, which
cannot be rejected because it has no predecessor.

Fixing any subset P of the actual prime coordinates whose E sets cover
every rejection gives a full box: every unlocked prime coordinate can
be changed to ANY safe residue independently without altering B.
By CRT, the box has exactly product_{p not in P}|A_p| residues modulo
Q=product_{p<=D}p. Its normalized Haar mass is

    mu_box = product_{p in P}(1/p) *
             product_{p not in P}(|A_p|/p).

This product identity is written (ordinary CRT), not a Lean result.
The Lean theorems certify the exact predicate and locked-box replay
on actual integer endpoints. All boxes together characterize the mask
set; a single reference vector's lock covers need not give every box.

If the written finite small-ball estimate in research/FinitePrefixSmallBall.md
holds, W(B)<=C forces every such box to satisfy
-log(mu_box) >= c D^alpha/log(D)^2 - log 2 for the stated fixed-C alpha.
This conditional consequence does not imply an integer-height bound.

## Square-root shell: exact missing implication

Let W(B)=sum_{0<a<=D, a in B}1/a. Let D=floor sqrt(n-1), so
D^2+1<=n<=(D+1)^2. For each fixed C prove that for all sufficiently large
D there is NO actual integer n in that shell and pattern B of W(B)<=C
such that all residues n mod p are safe and the chronological cover is
complete. Equivalently, every safe covering residue vector for a cheap
pattern has its first lift at or above D^2+1 strictly beyond (D+1)^2.

This is exact for the prefix (Lean shell_low_cost_iff with weights scaled
by a common denominator). It is also equivalent to pointwise divergence
of the FULL strict sum, by the following independent written tail bound.

### Written analytic step: bounded discarded tail

For selected offsets a>D, marks with a prime divisor <=D contribute
at most D/(D+1)<1: every prime can be owned only once, even when one
owner has several primes. All remaining marks are prime or 1, since
a composite with factors >D would be >=(D+1)^2>n-1.
The unit costs <=1. For prime marks, partition offsets into blocks
H<=a<2H with H=2^j(D+1), truncated at n. Uniform elementary upper
sieve (Brun–Titchmarsh with modulus 1) bounds the number of primes
in an interval of length H by O(H/log H). Each block contributes
O(1/log H). There are O(log n) blocks and log H>=log(D+1)>=
(1/2)log n, so the total is O(1) uniformly in n. Thus
W(prefix)<=S(n)<=W(prefix)+O(1), independently of PR95's written
upper-fringe estimate. This analytic bound is NOT kernel-checked here.

No density-only or separate-sequence result can establish the required
integer-lift exclusion. CRT guarantees large lifts but not lifts in a
specified square shell. The exact open statement is the shell exclusion
above, or an unbounded sequence of actual shells containing cheap masks.

## Positive/falsifier/boundary replay

Independent standard-library Python uses direct gcd scans and separately
enumerates safe residue vectors, their chronological covers, and best
locked boxes. Normal and optimized runs both passed:
3226 endpoints over every CRT class for D=0,...,11; 3226 locked-cover
boxes; 42 square-shell boundaries; largest verified box 264 at D=11,
B=(0,1,2,6,8). The minimal simple perturbation n=4 versus n=3, D=2,
shows safety alone is insufficient: B=(0,1) is safe at both endpoints,
but only n=4 has the missing-row witness p=2, b=0.

Lean candidate imports the exact base source, audits 13 declarations,
and includes scaled weighted equality, positive/falsifier/empty controls.
Local Lean not present and network installation unavailable. No build
exit or axiom receipts are asserted before exact-head CI. Workflow
compiles base and new file with warnings fatal, checks standard
transitive axioms and no admissions, then independently runs both replays.
