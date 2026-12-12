# Positive-wheel descent and the cofinal hard-endpoint reduction

**Result: exact missing implication.** The full pointwise Erdős 460 question
remains open. The new exact prefix decomposition is unconditional and
Lean-certified. The cofinal reduction is Lean-certified with two explicit
prime-tail premises, proved on paper below using classical Mertens.
No dependency on the analytic #95/#134 upper-band reductions.

## Pin and definitions

Stacked on PR #123 at fb7215c713c04903180c954f734d204551a26174.
Uses that exact head's research/shift-tail/ShiftTail.lean and
research/AcquisitionFixedPoint.lean; the parent proof is recompiled here.
Lean 4.36.0. No changes to the parent branch or statement conventions.

For n>=2 use the anchored greedy scan, with unweighted selected offset
0, and then select each offset 1<=d<n iff its positive mark n-d is
coprime to every earlier selected mark, including n. Let B(n) be the
positive selected offsets, W(n)=sum_{d in B(n)} 1/d. Exclude both 0 and n
from the weight. This is Acquisition.Greedy and Acquisition.greedyCost;
the actual scan is unique by the parent theorem greedy_unique.

Wheel(M,Y) means every prime <=Y divides M. The parent #123 classified
positive-shift offsets 2s<d<=Y for n=M+s, M>Y and s>=2. We extend that
to the entire prefix, including a copy of the **complete** smaller
endpoint cost W(s). The older bound counting shifted primes alone did
not give this descent.

## Exact finite theorem

If M>Y, 2<=s<=Y, Wheel(M,Y), and n=M+s, then

    B(n) intersect [1,Y]
      = B(s) disjoint-union ({s+1} intersect [1,Y])
        disjoint-union {s+p : p prime, s<p, s+p<=Y}.       (1)

Consequently, writing T(s,Y) for the weight of the last two sets,

    W(n) >= W(s) + T(s,Y),                                (2)

where T(s,Y)=1_{s+1<=Y}/(s+1)+sum_{s<p<=Y-s} 1/(s+p).
The identity for the prefix is exact, not an asymptotic comparison
or a shift of rough/proper labels. B(s) uses the same anchored convention.

Proof:
* For 0<=a<d<s, any common prime of two marks at either endpoint divides
  d-a, hence is <=Y. For such primes, divisibility of M+s-d is equivalent
  to divisibility of s-d, and similarly for a. Therefore the compatibility
  graph on offsets 0,...,s-1 is identical. Induction on the exact greedy
  recurrence gives B(s) as the complete prefix below s.
* Offset s is rejected because a prime divisor of s divides M and M+s.
  Offset s+1 (when in the range) is forced: any conflicting prime
  would divide M-1 and be <=s+1<=Y, hence would divide M as well.
* Every prime p<=s is already acquired in the copied prefix, including
  the anchor. Indeed, at endpoint s its owner time is <=s-p by the
  exact prime-mark deadline (if the prime mark itself is rejected,
  the shared prime must be p). The corresponding owner at n has p
  dividing its mark by Wheel and prefix divisibility. Thus no later
  selected mark can contain p.
* For s+2<=d<=Y, let p be a prime divisor of d-s. It also divides
  M-(d-s). If p<=s, d is rejected by the previous step. If p>s,
  the offset s+p is selected: any common prime with an earlier
  offset is <=s+p<=Y and divides M-p, hence must be p. Since s<p,
  the only possible earlier p-hit is s, which was rejected.
  Therefore d can be selected only if d=s+p, by unique ownership.
  Conversely every such shifted prime is selected. This proves (1).
* Summing the disjoint support and using nonnegative reciprocal weights
  gives (2). The finite Lean proof uses actual Rat weights and proves
  prefix_support_eq as a list identity, then harmonic_sublist and
  wheel_cost_descent; there is no scaling or real-cast adapter here.

## New exact hard class and flip

For each integer Y0 define H(Y0) to be the set of n for which there is
NO representation

    n=M+s,  Y0<=Y<M,  Wheel(M,Y),  2<=s,  s^2<=Y.          (3)

Zero or unit shift representations do not by themselves exclude an
endpoint; another representation (3) might. Exact primorials P(t) are
in H(Y0): if Y>t then P(t) divides M<P(t), impossible; if Y<=t then
every prime <=Y divides s, which is impossible since a prime factor of
s+1<=s^2<=Y would divide both s and s+1. The reduction gives no lower
bound on their weight. Negative shifts are not excluded by this new
descent; parent #123's separate negative-shift results are not used.

**Written theorem (using the classical prime reciprocal asymptotic):**

    W(n)->infinity as n->infinity
    iff, for every Y0, W(n)->infinity as n->infinity in H(Y0).  (4)

Equivalently, a bounded cofinal subsequence exists iff there exist
integers Y0,C such that for every N there is n>=N in H(Y0) with W(n)<C.

The reverse direction of (4) is not merely restriction to a guessed
hard set. It is proved by threshold induction with exact positive
gain. The two analytic premises of the Lean theorem are:

TailFloor: for all sufficiently large Y, uniformly for 2<=s and
s^2<=Y, T(s,Y)>=1/4.

BoundedTail: for every finite B and every integer k, for all
sufficiently large Y, uniformly for 2<=s<B and s^2<=Y,
T(s,Y)>=k/4.

These are both proved on paper:
For the first, take primes sqrt(Y)<p<=Y-sqrt(Y), which are all >s and
satisfy s+p<=Y. Each contributes >=1/(2p). By Mertens' theorem
sum_{p<=x}1/p=log log x+B1+o(1), their reciprocal sum tends to log 2.
Thus T(s,Y)>= (log 2)/2-o(1)>1/4 uniformly.
For the second, use primes B<p<=Y-B and again 1/(s+p)>=1/(2p).
The prime reciprocal sum diverges, uniformly over the finite range.
These analytic facts are classical; their application here is written
rather than kernel-certified. No custom axioms or admitted declarations.

Assume all H(Y0) satisfy pointwise divergence and induct on k to show
W(n)>=k/4 eventually for all n. For k=0 this is nonnegativity.
Let N be a threshold for k. Choose Y0 large enough for TailFloor
and for BoundedTail at B=N and level (k+1)/4. By the assumed divergence
on H(Y0), sufficiently large hard n satisfy the next threshold.
Any other n admits (3). If s>=N, (2) and TailFloor pay k/4+1/4.
If s<N, (2) and BoundedTail pay the whole (k+1)/4 even without W(s).
So all sufficiently large n satisfy the next threshold. This induction
yields arbitrary integer thresholds by taking k=4C. The forward
direction of (4) is immediate. Negating the exact quantifiers proves
the cofinal bounded-subsequence equivalence. Lean proves this argument
in divergence_iff_hard and bounded_iff_hard_bounded with precisely the
two premises above, and the finite descent theorem unconditional.

The exact missing implication is now divergence on H(Y0) for every
fixed Y0. The all-n theorem remains open. The reduction has not shown
that H(Y0) has bounded or divergent weight. In particular it has not
disposed of the exact-primorial middle.

## Consequence for the global liminf (same descent, written)

Suppose lambda=liminf_{n->infinity} W(n)<infinity. For any fixed
0<delta<1, a sequence n_j->infinity with W(n_j)->lambda cannot have
representations n_j=M_j+s_j, Wheel(M_j,Y_j), Y_j<M_j, Y_j->infinity,
2<=s_j<=Y_j^delta, along an infinite subsequence. If s_j stays bounded
along a further subsequence, the tail diverges. Otherwise pass to
s_j->infinity and use (2); the prime range (Y_j^delta,Y_j-Y_j^delta]
gives T>= (1/2)log(1/delta)-o(1)>0 by Mertens. Since
liminf W(s_j)>=lambda, this contradicts W(n_j)->lambda.
Unlike a direct C-dependent small-shift exclusion, this restriction
applies to EVERY fixed delta<1 on a sequence attaining the global
liminf. It is a necessary condition, not an exclusion of arbitrary
bounded sequences with a larger bound. The main exact hard-class
reduction uses delta=1/2 and does not need this real liminf formulation.

## Verification

Lean 4.36.0, warning-as-error standalone compilation of the exact
three-module chain; separate leanchecker replay. Eleven named axiom
reports, all subsets of propext, Classical.choice, Quot.sound.
No sorry/admit/custom axioms. Initial attempts encountered a center
inequality simplification and core Rat API/decide issues; repaired.
No full Lake build or Mathlib analytic proof is claimed.

check.py: independent direct gcd and prime-event scans on 7,079
positive-wheel prefixes, 287,918 bits, 70,003 selected offsets,
66,700 rejected transient offsets. Exact Fraction prefix weight
and copied-owner deadline checks. For small actual n also check
against full strict scan. Boundary cases s=Y, s+1=Y; falsifiers for
dropping s>=2 (n=31, s=1) and dropping Wheel (M=3,Y=2,s=2,n=5,
actual prefix {1,2}, predicted {1}). No asymptotic inference from data.

Replay: bash research/wheel-descent/replay.sh.
Dedicated exact-head workflow. No external submission or merge.

Residual: prove W(n)->infinity along H(Y0) for every fixed Y0,
or construct one cofinal bounded sequence in a single H(Y0).
