# Erdős 460 — first-principles earliest history

**Status:** new finite history constraint and exact variants, kernel checked.
No proof of full divergence and no bounded full-weight sequence.
First pass derived the chronological alternating path and tested two-link
counterexamples before reopening the drafts. After comparison, the
one-stream quadratic bound was already present in PR #132. This work
strengthens it rather than claiming that earlier result again.

Pinned dependency: #132 at 555679bfd02dc11a9639cc02c94188326783ddd8,
itself on #119 at 4af1d0c449b3b1fdba99e8265d1b145470105b4d.
Main observed f1f50e81bb4cd59aa74103974ea60395b4770859.
Read-only comparison: #130 (quarter-rough distinct witness capacity),
#131 (forced expiry), #133 (growing CRT lifts), #114 (adaptive deep
profile), #120 (aligned transport), #95 (upper-band reduction).
No analytic assertion from another branch crosses as a Lean theorem.

## First principles and exact history

Offset zero is selected when n>0. For 0<a<n, scan increasing offsets;
select a iff gcd(n-a,n-b)=1 for every earlier selected b including 0.
The unit mark n-a=1 is selected. The charged support is strictly
positive and strictly below n.

Pairwise coprimality implies that any prime can be claimed only once.
If p<=n, then the prime mark p at offset n-p gives a deadline: either
p was acquired earlier or the mark p is selected. Thus every such prime
has a unique selected owner tau(p)<=n-p. Rejection means some prime
dividing n-d was claimed strictly before d. Both are checked in
ExactQuestions.lean against the actual parent Greedy rule.

Feasibility (even inclusion-maximal pairwise coprimality) does not
encode the chronological scan. At n=5, offsets {0,2,3,4} are a maximal
pairwise-coprime selection, but the actual selection is {0,1,2,4}.
The alternate selection omits 1 while using the later mark 2; it has no
earlier blocker for that omission. This is a concrete difference, not
a different anchor convention.

A causal lower certificate L_k is defined in the pinned parent.
For a positive actual selected d absent from L_{k+1}, choose an earlier
anchor-eligible rejected r absent from the previous upper/lower
decision boundary. Every actual selected blocker of r is absent from
L_k; otherwise r would have been excluded from the upper bound.
Choose the EARLIEST actual positive blocker a. Then
    0<a<r<d,
    a,d selected, r rejected and anchor-eligible,
    gcd(n-r,n-a)>1, gcd(n-d,n-r)>1,
    for every selected positive b<a, gcd(n-r,n-b)=1.
The final non-incidence is essential. It is not implied by pairwise
owner spacing or the product of their prime labels. This is
earliest_two_step.

Induct backwards through k missed rounds. In chronological order,
    a_0 < r_1 < a_1 < ... < r_k < a_k=d,
all a_i are actual positive selected offsets. Choose left prime p_i
at owner a_{i-1}, and right prime s_i at owner a_i, both dividing n-r_i.
Both streams separately have no repetitions, since each is incident
to a different actual owner. Cross-stream equality is allowed only
at the same selected owner. In particular the terminal right label
s_k cannot occur anywhere in the left stream.

For every j<i-1, gcd(n-r_i,n-a_j)=1. The k-by-k Boolean incidence
matrix with rows r_i and columns a_{j-1} therefore has ones on its
diagonal and zeros below it. Its determinant is one over any field
(written immediate consequence). The finite non-incidence statement
itself is Lean-certified as triangular_history. This is the extra
constraint beyond the older spacing/product-only local estimates.
It is not a bound on the number of such chains globally.

## Quantitative strengthening (even anchors)

Assume 2|n and every prime below q divides n. Actual positive owners
and anchor-eligible rows are odd; their common prime labels are odd
and at least q. Thus r_i-a_{i-1}>=2p_i, a_i-r_i>=2s_i.
Both streams are retained in the exact chain budget:
    1 + 2 sum_i p_i + 2 sum_i s_i <= d.

A list of k distinct odd labels >=q has sum >= q*k+k*(k-1).
Since terminal s_k is absent from the left stream, add it to that
stream and remove it from the right one. The resulting lists have
lengths k+1 and k-1. Applying the same odd-label inequality gives,
for k>=1,
    sum_i p_i + sum_i s_i >= 2*(q*k+k*(k-1))+2.
Therefore
    d >= 5 + 4*(q*k+k*(k-1)).
This improves #132's 1+4*q*k+2*k*(k-1). No claim of numerical
sharpness for actual primes, or of a divergent reciprocal lower
bound, follows. The code also proves the two-sided prefix exactness
threshold 1+4*(q*k+k*(k-1)); the stronger +4 bound applies to k>0.

## Genuine falsifiers

Full concatenated label distinctness is FALSE. The independent
enumeration found the first two-link reuse at n=73, chain
(1,3,8,18,62), internal label 5. For even anchors the first is
n=116, chain (1,11,25,39,105), internal label 7. The two streams
are individually distinct; the repeated label belongs to the
same interior owner. These examples are genuine chronological scans.

Choosing an arbitrary actual blocker instead of the earliest one
does not guarantee triangular exclusion. First two-link counterexample
in the independent enumeration: n=173, (1,5,12,19,52), where r=19
also collides with earlier owner 1. First even example n=368,
(5,11,25,95,199), where r=95 collides with earlier owner 5.
Minimality here is computational over all two-link actual chains
at smaller integer endpoints in the stated parity scope, not a
kernel theorem or a claim about arbitrary longer paths.

## Exact questions and both directions

ExactQuestions.lean defines canonical anchored S(n), an independently
recursively defined unanchored U(n), and rational divergence with
integer thresholds. The anchored rule at n equals the unanchored rule
at n+1 after shifting all offsets including 0 by one. For n>0:
    U(n+1)=1+sum_{a>0 selected at n}1/(a+1).
    S(n)<=2 U(n+1), U(n+1)<=S(n)+1.
These suffice for exact equivalence of divergence AND bounded
subsequence propositions; the sharper telescoping difference is not
needed. No rough/proper label equivalence is assumed.

T(n) is exactly the forced rough weight with 0<d<n, d*d<n, all
prime factors of n-d exceeding d (unit allowed). T<=S; divergence
of T implies divergence of S; bounded S implies bounded T, not vice
versa. A bounded-subsequence proposition is equivalent to existence
of a sequence ns with ns(j)>=j and uniformly bounded full S(ns(j)).
The proof is logical, not an exhibited bounded full sequence.

For arbitrary L and F>=1, define lower weight on selected 0<d<L,
deep weight on all offsets L<=d<n with d*d<n and every prime factor
of n-d exceeding F*d, and fringe as the remaining selected terms.
The deep terms are forced. At the SAME n,
    S(n)=lower(n)+deep(n)+fringe(n).
The joint divergence and joint bounded-subsequence equivalences
explicitly require a uniform bounded fringe, NOT a mean bound.
The joint bounded proposition is equivalent to lower and deep
being simultaneously bounded at arbitrarily large SAME endpoints.

The actual primorial P(Y) is the product of all primes <=Y.
Cofinality is proved by Euclid's argument on P(Y)+1. The full
pointwise theorem implies primorial divergence. A bounded
primorial full subsequence implies a bounded full subsequence.
The primorial middle uses exactly Y<d and d*d<P(Y); its boundedness
implies bounded full S only with an explicit outside-middle bound.

If S(n)<=C at a huge endpoint, the prefix count through ANY positive
D obeys count<=C*D by pricing every such selected offset at least
1/D. Both low and deep are <=C, and all missed-rank paths obey the
two-stream and triangular restrictions above. A path of k links
also has k+1 distinct selected positive offsets through its end,
so k+1<=C*d. These necessary conditions do not contradict bounded C.

Actual negative-lane prefix construction, certified with exact
reciprocal weight:
    n_j=P(j)*(j+1), j>=1.
Then n_j>j and the charged prefix through j is exactly {1},
with weight 1. This is an explicit unbounded sequence of actual
endpoints, but NOT a bounded-full-weight sequence. The unexamined
tail cannot be thrown away. See separate AnalyticResidual.md for the
local-prefix obstruction and the remaining analytic obligation.

## Certification and reproducibility

New files EarliestHistory.lean and ExactQuestions.lean import and
rebuild the exact pinned parent modules. Run
    bash research/check-earliest-history.sh
Lean 4.36.0 warning-as-error; 12 + 30 named axiom reports, standard
axioms only. Source hashes and selected failed elaboration traces
retained. Independent gcd and factor-reservation replay, direct
peeling comparison, rank-path reconstruction, exact rational shift,
forced, joint, count and strict-square controls. Includes exact
primorial prefixes through Y=19 (P(19) clipped at D=1200; smaller
ones through their strict square-root cutoff), and 24 actual
prefix-killing endpoints. No density result is promoted to pointwise.
No full Lake build, real-valued Mathlib limit adapter, independent
mathematical referee review, novelty claim, merge or external
submission. Exact-head CI is a separate gate.
