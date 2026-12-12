# Rectangular cross-target reuse on actual strict greedy endpoints

**FALSIFIER — written unconditional construction, executable exact witness,
Lean finite interface pending exact-head certification.** Not a falsification
or resolution of Erdős #460. No claim of mathematical priority.

## Pin and convention

Base `f1f50e81bb4cd59aa74103974ea60395b4770859`, merged
`research/AcquisitionFixedPoint.lean`, blob
`8f72fe48981c6466fd41659726ad9fea33f56ea1`. Use its actual anchored
`Greedy n S`: scan 0,1,...,n-1, selecting d exactly when n-d is coprime
to every earlier selected n-b. Anchor 0 is tested and has no reciprocal
weight. All positive rows in this note are STRICTLY below n; no
unanchored inference, convention shift, or separate endpoint minima.

Read-only predecessors: #136 at ccc2fe741ffd40001bfb87c0e79333584e4654d0
(pointwise high-block many-child descent, WRITTEN conditional on
the #95/#97 sieve inputs), #54 at bb8f407bdaa4c0fb30fa4327bf30609c7ef7549c
(two distinct rows sharing a label), #102 at c18d773e0341ea7ba18e1c1e01070adaf789d6a9
(cross-prime progression capacity), #126 at f39937182d705fcc1c06e7b59db6df11f8d3dbfa
(many labels at one row), #129 at c557678ff7bf3d78bea07777534cbdf198300747
(weighted single-owner wall). None of their pending analytic claims
or proof status is imported.

## Exact claim

For every integers K>=2, L>=1, R>=1, Y>=2, H0>=1 there are
an even endpoint n>H0, integers J>=L and H with H^2<n, K distinct
target primes p_i in one dyadic block (P,2P], L distinct blocker primes
q_j>Y with R*q_j<p_i, and K*L distinct positive offsets d_ij<=H,
such that:

* n is divisible by every prime <=Y;
* every target p_i is unacquired through H in the actual greedy scan;
* each d_ij is anchor-eligible (gcd(n-d_ij,n)=1), is divisible in the
  translated mark by p_i and q_j, and has NO prime <=Y in n-d_ij;
* each d_ij is rejected; its unique earlier **prime blocker and owner**
  are q_j and offset 1;
* the hits for each p_i are distinct cofactor slots of that very target,
  and all rows in the entire rectangle are distinct.

Here a blocker (b,q) at d means b<d, b selected, q prime,
q|n-b and q|n-d. Thus EVERY permissible choice of blocker labels on this
rectangle uses exactly L labels for K*L incidences. Neither within-target
injectivity, arbitrarily wide multiplicative scale separation, nor
distinctness of all rows suffices to bound cross-target reuse by a
universal constant. This is a falsifier of that finite shortcut, not of
height-sensitive or exact-primorial capacity.

## Proof (written)

Choose J so large that L-1 times the product of the primes <=L is <J.
Choose an integer Z>=max(Y,2J,KJ,2), and write W=product_{r<=Z, r prime} r.
Choose the L column indices j_l=l*product_{r<=L, r prime} r, 0<=l<L,
among 0,...,J-1 (empty product is 1). For each prime r<=Z, the j_l
occupy fewer than r residue classes: all are 0 if r<=L, and there
are at most L<r otherwise. Choose t mod W by CRT so that
gcd(t+j_l,W)=1 for all l. In fact one may use *all* good slots
j in [0,J) with gcd(t+j,W)=1.

Choose 2J distinct primes q_s>Z, s=0,...,2J-1. Let
Q=W*product_s q_s. Take a complete dyadic block (P,2P] containing at
least K primes, with P>R*max_s q_s and P>Q*(K*(2J)^2+3).
Such blocks exist arbitrarily far out: otherwise a bounded number
of primes per dyadic block would make the tail of sum_p 1/p
converge by geometric summation, contradicting Euler's theorem.
Choose K distinct primes p_i in the block.

For each i impose on a_i the congruences
  a_i = t*p_i (mod W),
  a_i = 1-s*p_i (mod q_s) for every 0<=s<2J.
They specify one residue modulo Q. Choose a_i in [2,P] in that
class, avoiding coincidences a_i+s*p_i = a_h+s'*p_h with any
previous h and any s,s'<2J. At most (i-1)*(2J)^2 values are
forbidden, and the chosen lower bound on P supplies more values
than this. Rows for one fixed target are automatically distinct.

Set H=2JP, d(i,s)=a_i+s*p_i. For 0<=j<J all such rows are <H.
For every prime r<=H impose on n the following compatible residues:

  r<=Z:     n=0 (mod r)
  r=q_s:    n=1 (mod q_s)
  r=p_i:    n=a_i (mod p_i)
  otherwise: choose n mod r unequal to every good-row d(i,j_l) mod r.

The last choice is possible because r>Z>=KJ and there are only KL<=KJ
forbidden residues. The three specified prime sets are disjoint.
Choose a positive CRT lift n greater than H^2, H0, and the CRT modulus.

Offset 1 is selected for every n>1 (coprime consecutive integers).
If 0<=d<=H and p_i|n-d, the unique Euclidean residue gives
d=a_i+s*p_i, where s>=0 and s<2J since p_i>P. Such a row has d>1,
and q_s divides both n-1 and n-d. Thus every occurrence of p_i through
H is rejected by the already selected offset 1. In particular every
p_i has owner strictly greater than H; this includes occurrences
outside the L chosen slots and rules out circular reasoning.

At a good row d(i,j_l), q_{j_l} is an actual blocker. Any earlier
prime blocker r satisfies r<=d-b<=H because it divides their positive
gap. If r<=Z it cannot divide n-d: n=0 mod r and d=(t+j_l)*p_i
mod r, a nonzero residue. If r=q_s for a different s, then
d=1+(j_l-s)*p_i mod q_s, nonzero relative to n=1 because
0<|j_l-s|<2J<q_s and p_i is prime distinct from q_s.
If r=p_h, its owner is strictly greater than H by the preceding
all-hit argument. All other r<=H were excluded by the CRT residues.
Hence the only possible blocker label is q_{j_l}, whose only owner
is 1 by selected-mark coprimality.

Anchor eligibility is a separate check: a common prime divisor r of
n and n-d divides d<=H. If r<=Z then the good-slot condition excludes
it; if r is a q_s or p_i then n's prescribed residue is nonzero; for
every remaining r the chosen residue excludes divisibility of n-d.
This proves gcd(n,n-d)=1 and finishes the construction. All statements
concern the same actual n. No unproved analytic sieve is used. Euler's
prime harmonic divergence is the only classical infinite input here.

Optional quantitative refinement (written, using Mertens): for fixed
K,A>=1, let J=floor((log Y)^2), Z=floor(Y^A) and take Y sufficiently
large that Z>=KJ,2J. Averaging over t mod W gives exactly
J*product_{r<=Z}(1-1/r) good slots, hence one t with at least that
many; choose L to be the ceiling of this average. Mertens makes
L>=c_A log Y. The same construction then has the cofactor-slot
multiplicity and arbitrary prescribed scale separation of the local
finite hypotheses in #136. It does NOT meet #136's endpoint-dependent
high-block condition or its exact-primorial assumption: the construction
takes n larger than the product of all primes <=H, so log n>=theta(H)
and log P is tiny relative to (log n)^(7/8) for growing P (Chebyshev
suffices). No claim for R=(log n)^(1/4) is made.

## Concrete exact witness

n=9307236, H=239, targets 83 and 89. Both target primes remain
unacquired through H. All four rows are below sqrt(n).

| target | first eligible hit | next eligible hit | unique blocker labels |
|---|---:|---:|---|
|83|31|197|5,7|
|89|61|239|5,7|

The intermediate hits 114 and 150 are even and anchor-rejected.
At every displayed row gcd(n-d,n)=1, and the only noncoprime earlier
selected mark is offset 1, with gcd exactly the specified prime.
All four rows are different, and the blocker primes are different.
This witness is not an exact primorial and has no asymptotic significance.

`RectangularReuse.lean` proves the actual anchored realization interface
from finite arithmetic hypotheses, the exact prefix-check soundness
theorem, and the four-row witness (18 named audits). No CRT unbounded
existence theorem or Mertens estimate is claimed kernel-certified.
The CI compiles the exact merged AcquisitionFixedPoint dependency
with pinned Lean 4.36.0, then the new module with warnings as errors,
audits all 18 transitive axiom sets, and runs the independent replay.
No local Lean executable available at authoring time.

## Exact remaining implication

The high-block hypothesis ties the endpoint height to the target scale.
Our CRT counterexample deliberately does not satisfy that hypothesis.
To resolve #460, a uniform bound on aggregate weighted blocker
multiplicity for the actual same-endpoint high-block fibres under a
bounded full selected sum is still needed (or a direct lower/deep
supply theorem). The finite rectangle shows why per-target distinctness
alone cannot prove that bound. It neither produces a bounded subsequence
of the full selected reciprocal sum nor proves divergence.

Reproduce:
    bash research/rectangular-reuse/check.sh
