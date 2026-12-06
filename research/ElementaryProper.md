# A sieve-free approach to the proper-only part of Erdős 460

Research note, 2026-12-06. Written proof; the full elementary mean argument
is not yet mechanized. The separate source-version proof using Li's theorem
passed Lean and its standard-axiom audit at
https://github.com/Svyable/erdos-460/actions/runs/47704325079.

## 1. Stronger uniform proper mean: at most 42 N

For every n choose an arbitrary pairwise coprime subset A_n of [1,n).
For a translate m∈A_n put d=n-m. It is proper exactly if m≥2 and
p=P^-(m)≤d. Write P(n,A_n) for the sum of 1/d over proper terms.
The claim is

    sum_{1≤n≤N} P(n,A_n) ≤ 42 N

for every N and every family (A_n), without any greedy or forced-rough
hypothesis.

For integer p≥2, define k(p) by 2^(2^k) ≤ p < 2^(2^(k+1)).
Split proper terms into far d≥4^k p and near p≤d<4^k p.

Far: for fixed n, each p occurs at most once, by pairwise coprimality.
The sum of 1/p over all integers p in the kth level is ≤2^k: partition
into the 2^k dyadic blocks [2^i,2^(i+1)), each with harmonic sum ≤1.
Thus the far total for fixed n is ≤ sum_{k≥0} 2^k/4^k = 2.

Near: fix m≤N and ignore selection. The offsets d in [p,4^k p) form
2k dyadic blocks, each of harmonic sum ≤1. Thus summing over n≤N
for this m contributes ≤2k(P^-(m)). It suffices to prove

    sum_{2≤m≤N} k(P^-(m)) ≤ 20 N.

Here is an entirely elementary periodic-sieve proof. Put K=k(N) for
N≥2. When K≤1 the bound is immediate. Otherwise let B=floor(K/2)≥1.
For 1≤j≤K set ell=min(2^j-1,B) and y=2^ell. If k(P^-(m))≥j,
then P^-(m)≥2^(2^j)>y. Let Q be the product of all primes ≤y.
Since Q≤y^y=2^(ell*2^ell)≤2^(B*2^B)≤2^(2^K)≤N
(using B≤2^B and 2B≤K), the number of positive m≤N coprime to Q is
at most (floor(N/Q)+1) phi(Q)≤2N phi(Q)/Q.

Euler's finite-prime geometric product gives
H_y=sum_{a≤y}1/a ≤ prod_{p≤y}(1-1/p)^(-1)=Q/phi(Q),
because each a≤y has all prime factors ≤y. Grouping [2^(i-1)+1,2^i]
gives H_y≥1+ell/2. Hence the number in the jth tail is ≤4N/ell.
Now 1/min(2^j-1,B) ≤ 1/(2^j-1)+1/B;
sum_{j≥1} 1/(2^j-1) ≤ sum_{j≥1} 2^(1-j)=2;
and K/B≤3 for K≥2. The tail-sum identity proves the claimed 20N.
For N=0,1 there are no proper terms. Combining the two bounds yields 42N.

Consequences: uniformly for every admissible family, the proper contribution
cannot tend to infinity; for every m≥1 there is n∈(m,2m] with
P(n,A_n)≤84 (otherwise the prefix through 2m exceeds 84m).
The proportion with P>T is at most 42/T. For every divergent positive
threshold g(n), P(n,A_n)≤g(n) for almost all n in the natural-density
sense (split off a fixed finite initial segment, then use Markov).
No PNT, Buchstab asymptotic, Mertens asymptotic, beta sieve or Li theorem
is needed. In particular the result is stronger than the sandwich proof
which assumed A_n contains every rough translate. Constants are not optimized.

## 2. Opposite direction: proper limsup is infinite in both conventions

For any y≥3 let Q be a positive common multiple of all integers through
y+2, with Q>y+2. Take Q=(y+3)! for definiteness. Let s=0 in the
no-zero convention, and s=2 when offset zero is included. Set n=Q+s.

For each odd prime p≤y, consider the offset d=p+s (translate m=Q-p).
It is proper because p divides m and p≤d. Any prime q≤y+2 dividing
m must equal p: q divides Q as well and so divides Q-m=p.

Any previously selected positive offset e<d could conflict with m only
through a prime dividing d-e≤p+s-1≤y+1; that prime must be p.
For s=0, d-e<p, impossible. For s=2, the only possible positive
multiple of p in [1,p+1] is p, so e=2. But e=2 cannot be selected in
the offset-zero convention since gcd(n,n-2)≥2. The candidate m is
itself coprime to n: any common prime divides d≤y+2, so must be p,
and p does not divide Q+2 for odd p. Thus minimality forces d in both
conventions. (For s=0 no coprimality with n is required.)

Therefore at these n,

    P(n) ≥ sum_{3≤p≤y, p prime} 1/(p+s)
         ≥ (1/2) sum_{3≤p≤y, p prime} 1/p → infinity.

Together with the 4.32 audited mean result or the elementary bound above,
this establishes bounded liminf and infinite limsup for both formulations.
The finite CRT-style construction and prime divergence have a Mathlib-only
Lean candidate in Oscillation.lean. Exact-head verification pending.

## 3. Prior art and scope

- [Erdős 460](https://www.erdosproblems.com/460), [discussion](https://www.erdosproblems.com/forum/thread/460):
  original sources Er77c p.64 and ErGr80 p.91, two conventions and truncation ambiguity.
- [January 2026 #460 note](https://www.ulam.ai/research/erdos-460-v2.pdf):
  untruncated divergence and forced-rough reduction. Do not use the forum's
  quoted fixed-power interval as a log-log lower bound: the sum of
  1/(a log a) between N^(1/3) and N^(1/2) is bounded, not log log N.
- [Eric Li, June 16 2026](https://arxiv.org/abs/2606.17955):
  unconditional exact average orders for M and L; bounded-dual prime
  charging is closely related in spirit to the far/near split here.
  The new elementary proof dispenses with those sharp analytic inputs.
  No assertion of independent priority for prime charging.
- [I. O. Bado, May 2026](https://doi.org/10.13140/RG.2.2.33043.03361):
  dyadic/Farey compression and composite-removal for #1210, not a solution.
- [Mathlib prime reciprocal divergence](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/SumPrimeReciprocals.lean):
  Michael Stoll's formalization of Erdős's elementary proof.
- [The logarithm of the least prime factor](https://www.researchgate.net/publication/321579286_The_logarithm_of_the_least_prime_factor):
  relevant prior art for least-prime-factor moments and densities; not used
  in the elementary argument. Need further primary-source review.
- [Erdős 1210](https://www.erdosproblems.com/1210) and [950](https://www.erdosproblems.com/950):
  connected shifted reciprocal extremal problems. Neither is solved here.

The accessible database snapshots still mark #460 open and the full thread
could not be retrieved; this is not evidence of novelty or absence of an
earlier proof of either proper-only conclusion. The original full truncated
and rough-only pointwise divergence questions remain open in this work.

## 4. Verification roadmap

Formalize dyadic level partition, elementary finite harmonic product bound,
complete-block coprime count, dyadic tail summation, least-prime-factor
injectivity and finite sum rearrangement. The elementary mean proof is not
claimed Lean-certified until all of these and the final exact theorem pass.
The standalone Mathlib-only branch initially targets the finite lower
construction and infinite limsup; the audited analytic-mean proof is
separate until this branch closes the elementary mean.
