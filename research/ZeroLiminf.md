# Zero liminf of the proper-only Erdős 460 sum

Written mathematical proof candidate, 2026-12-06. Not kernel-certified.
Uses classical unconditional rough-number and prime-product bounds, not
the sharp #1210 average-order theorem. Both conventions are covered.

## Quantitative theorem

Let A_n be any finite greedy realization in translated coordinates,
and P(n) its proper reciprocal weight. For y≥3 let
Q=∏_{q≤y, q prime}q. Put c=0 for the convention including offset zero,
and c=1 for the convention without it. Uniformly in y and convention,

    limsup_{X→∞} (Q/X) ∑_{n≤X, n≡−c (mod Q)} P(n)
      ≪ (1+log log y)/log y.

In particular liminf P(n)=0. For every ε>0 there is a progression
on which P(n)≤ε has positive lower natural density (as a subset
of all positive integers). Together with the factorial forcing theorem
in ElementaryProper.md this establishes the written oscillation
result liminf P=0 and limsup P=∞. The full truncated sum is not resolved.

## Proof

1. Small-prime suppression. Assume n>y. In the zero-included convention
   n≡0 mod Q, every selected translate m is coprime to n. In the other
   convention n≡−1 mod Q, each prime q≤y divides the translate n+1−q
   at offset q−1. If a prime r≤q−1 divided that translate, r would
   divide n+1 and hence q, impossible. So offset q−1 is rough and
   forced. No other selected translate is divisible by q, by pairwise
   coprimality. A proper translate cannot be that rough translate.
   In both conventions every proper translate m≥2 therefore has
   p=P^−(m)>y, with d=n−m≥p and gcd(d+c,Q)=1. In particular
   there are no proper offsets d≤y.

2. Far/near split. Far offsets d≥p(log p)^2 have total weight ≤
   ∑_{p>y}1/(p(log p)^2)≤∑_{k>y}1/(k(log k)^2)≤1/log y.
   The first inequality follows since each least prime p appears
   at most once among selected translates. This is pointwise.

   Bound near offsets by the nonnegative envelope B(n) counting ALL
   pairs (p,d) with p>y prime, p≤d<p(log p)^2, d<n, gcd(d+c,Q)=1,
   m=n−d≥2, and P^−(m)=p, weighted by 1/d. No greedy constraints
   are imposed on this envelope.

3. Conditional CRT density. For fixed admissible p,d, the natural
   density conditional on n≡−c mod Q of P^−(n−d)=p is exactly

       a_y(p)=(1/p) ∏_{y<q<p, q prime}(1−1/q).

   The restrictions for q≤y already follow from gcd(d+c,Q)=1;
   the remaining congruences are independent by CRT. Removing the
   finitely many n≤d+1 is immaterial. Mertens' product estimate
   V(t)=∏_{q≤t}(1−1/q)≍1/log t implies
       a_y(p)=V(p)/(p V(y)(1−1/p))≪log y/(p log p).

4. Harmonic rough-offset bound. Let Φ(x,y) count positive integers
   ≤x with no prime divisor ≤y (including 1). Use the classical
   uniform upper bound Φ(x,y)≪x/log y for 2≤y≤x.
   In a block [D,2D) with D≥p>y, the allowed d have d+c
   among at most Φ(2D+1,y)≪D/log y integers. Their reciprocal
   weight is O(1/log y). Covering the near range by dyadic blocks,

       H_y(p)=∑_{p≤d<p(log p)^2, gcd(d+c,Q)=1}1/d
           ≪(1+log log p)/log y.

   Hence the sum of conditional mean contributions is bounded by

       ∑_{p>y} a_y(p) H_y(p)
         ≪∑_{p>y}(1+log log p)/(p log p)
         ≪(1+log log y)/log y.

   For the last bound, Chebyshev π(t)≪t/log t bounds the
   contribution of primes in [2^j,2^(j+1)) by O((1+log j)/j²);
   summing j≥floor(log₂ y) gives the claim.

5. Tail justification. For fixed y truncate B to primes p≤T,
   obtaining B_T; its normalized progression mean tends to the
   finite CRT sum. We need uniform control on B−B_T, since pointwise
   convergence alone does not justify exchanging average and sum.
   Ignore the progression and the offset coprimality requirement.
   Sum first over m≤X, m≥2, with p=P^−(m)>T. The sum over all
   permitted near d for this m is ≤1+2 log log p by the harmonic
   integral bound. For p∈[exp(2^j),exp(2^(j+1))) this is O(j+1),
   and such m are exp(2^j)/2-rough. If the level intersects p≤X,
   the uniform rough-count bound gives O(X/2^j) such m. Thus

       X^(−1) ∑_{n≤X}(B(n)−B_T(n))
          ≪ ∑_{j≥J(T)} (j+1)2^(−j) →0

   uniformly in X, with J(T)→∞. Restricting to the progression
   and multiplying by Q increases the bound by at most the FIXED
   Q. Taking X→∞ first, then T→∞, proves the normalized
   progression mean of B is exactly ∑_{p>y} a_y(p) H_y(p).

   Alternative: use the prime-level split in ProperLimitingLaw.md
   with f(k)=ceil(sqrt(k)) instead of (log p)^2. Its proof of
   asymptotic L1 tightness applies also to the unselected near
   envelope for that split. The conditional CRT estimate in step
   4 is then even smaller. This avoids invoking the uniform
   rough-number bound a second time for the tail.

6. The progression has asymptotic density 1/Q, and its finite
   initial segment n≤y is negligible. Combining far and near
   proves the quantitative theorem. Choose y such that its upper
   bound is strictly below ε/2. Markov's inequality gives lower
   density at least 1/(2Q) for n in this progression with P(n)≤ε.
   Since P≥0 this establishes liminf P=0.

## Prior art and verification

* Original problem and discussion: https://www.erdosproblems.com/460
  and https://www.erdosproblems.com/forum/thread/460 . The full thread
  was not accessible in this search, so priority is not established.
* The uniform upper bound Φ(x,y)≪x/log y for 2≤y≤x is a standard
  consequence of Brun's sieve; see the lemma at
  https://publi.math.unideb.hu/paper/1792/download/10_5486_PMD_2013_5428.pdf .
  For related explicit bounds see https://arxiv.org/abs/2306.03347 .
* Mertens and Chebyshev estimates: https://terrytao.wordpress.com/2013/12/11/mertens-theorems/
  and https://openmaths.org/courses/NT-ZETA/NT-ZETA-02.html .
* Li's https://arxiv.org/abs/2606.17955 is relevant prior art for
  prime charging and the unconditional average-order comparison,
  but its sharp main theorem is not used.
* The Mathlib-only limsup proof is separately audited in PR #3
  (run 47707732110); the earlier finite-liminf result has a successful
  source-version audit in PR #1. This new proof needs formal
  small-prime suppression, finite CRT counting, and the classical
  analytic bounds. Do not introduce those bounds as axioms in an
  unconditional Palomar submission.

In conjunction with ProperLimitingLaw.md, the conditional mean theorem
also shows zero belongs to the support of each limiting distribution:
the positive lower density of P≤ε implies μ([0,ε])>0 by the
closed-set Portmanteau inequality. This is separate from whether
μ has an atom at zero, which remains unproved.
