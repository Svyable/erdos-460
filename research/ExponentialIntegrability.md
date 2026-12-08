# Uniform exponential integrability and sharper elementary suppression for Erdős 460

2026-12-06. Written mathematical extensions to PR #3, not Lean-certified, independently reviewed, or claimed novel. The two results below have different analytic dependencies. The first uses the classical uniform rough-number upper bound already cited in [ZeroLiminf.md](ZeroLiminf.md); the second stays within the elementary finite-product framework of [ElementaryZeroLiminf.md](ElementaryZeroLiminf.md).

## 1. Uniform finite-input exponential tails (classical sieve input)

Let A_n be any admissible family of pairwise coprime translates, not necessarily greedy. Let P(n) be its proper-only weight, with offset d=n-m>0 and translated integer m>=2 proper precisely when its least prime factor p satisfies p<=d. Each p occurs at most once among selected translates for fixed n. Use the double-exponential levels k(p) from [ProperLimitingLaw.md](ProperLimitingLaw.md):

    2^(2^k) <= p < 2^(2^(k+1)), k>=0.

The elementary bound sum_{p in level k} 1/p <= 2 is proved in that note.

**Claim.** There is an absolute C such that for every N>=1, t>=0 and every such admissible family,

    (1/N) #{1<=n<=N : P(n)>t} <= C (1+t) exp(-(log 2)t/2).

In particular, for each 0<a<log(2)/2 the averages of exp(a P(n)) are uniformly bounded, with a constant depending only on a. This is a finite empirical statement, stronger than the exponential upper tail for the limiting law in the parent note.

**Proof.** Use the classical uniform upper-bound sieve estimate

    Phi(x,y) := #{1<=m<=x : all prime divisors of m exceed y}
      <= C_s x/log y,  2<=y<=x.

This is the same standard input as step 4 of ZeroLiminf.md (including m=1 is harmless). For a reference see the rough-count lemma cited there: https://publi.math.unideb.hu/paper/1792/download/10_5486_PMD_2013_5428.pdf . No sharp constant or Mertens asymptotic is needed.

For j>=1 write

    D_j(N) = #{2<=m<=N : k(P^-(m))>=j}.

If 2^(2^j)>N, this set is empty; otherwise take y=2^(2^j)/2. Then D_j(N)<=Phi(N,y) and log y=(2^j-1)log 2>=2^(j-1)log 2. Thus D_j(N)<=C_2 N 2^(-j) uniformly in j,N.

Fix an integer L>=1. Split proper terms with k(p)>=L into far offsets d>=2^k p and near offsets p<=d<2^k p. The far weight for each n is at most

    sum_{k>=L} 2^(-k) sum_{p in level k} 1/p
      <= 4*2^(-L).

For near terms, discard the selection constraint and sum first over m<=N. For a fixed m of level k, all allowable n correspond to offsets in [p,2^k p); the sum of their reciprocals is at most k, by splitting into k dyadic blocks. Therefore the total near weight is bounded by

    sum_{m: k(P^-(m))>=L} k(P^-(m))
      = L D_L(N) + sum_{j>L} D_j(N)
      <= C_2 N (L+1) 2^(-L).

The equality is finite summation of indicators, since the levels of m<=N are bounded. Consequently, writing T_L(n) for the total proper weight in levels >=L,

    (1/N) sum_{n<=N} T_L(n) <= C_3 (L+1) 2^(-L).

The lower levels contribute at most 2L pointwise by least-prime injectivity. Hence P(n)>2L+1 implies T_L(n)>1, and Markov gives

    (1/N) #{n<=N : P(n)>2L+1} <= C_3 (L+1) 2^(-L).

For t>=3 choose L=floor((t-1)/2), so L>=1 and 2L+1<=t. We have L>(t-3)/2. Enlarge the absolute constant to cover 0<=t<3. This proves the claim. No exchange of an infinite series with a density limit is used.

For a nonnegative x, exp(a x)=1+integral_0^x a exp(a t) dt. Integrating the uniform tail (finite sums and nonnegative integrals) proves the uniform exponential-moment bound for a<log(2)/2.

## 2. Consequences for the greedy limiting law

For each greedy convention b, assuming the written weak convergence in ProperLimitingLaw.md, let mu_b be the limiting probability measure. For any a<log(2)/2 with a>=0, choose beta strictly between a and log(2)/2. The uniform beta-moment bound implies uniform integrability of exp(a P_b(n)): for x>R, exp(a x)<=exp(-(beta-a)R) exp(beta x). Weak convergence of bounded continuous truncations and monotone convergence give a finite beta-moment for mu_b as well.

It follows that empirical averages of every continuous h on [0,infinity) satisfying |h(x)|<=C_h exp(a x) converge to its mu_b integral (truncate continuously, then let R increase). In particular:

* all nonnegative integer moments converge, not only the first moment;
* empirical variances converge to the limiting variance;
* for real a<log(2)/2, empirical moment-generating functions converge pointwise to that of mu_b (negative a are bounded continuous tests).

This is conditional on the existing written weak-limit theorem, and on the classical rough-number bound above. It does not settle full truncated divergence.

## 3. Sharper elementary suppression: O(log(L+1)/L)

Keep y_L=2^(2^L), Q_L the product of primes <=y_L, and c=0 or 1 according to the convention, as in ElementaryZeroLiminf.md. That note establishes, at the written-proof level, the conditional mean identity for each fixed Q_L and the following ingredients (L>=2):

* every proper selected offset on X+c=0 mod Q_L has p>y_L and gcd(d+c,Q_L)=1;
* for each dyadic offset block [D,2D) with D>=p>y_L the reciprocal sum of allowed offsets is at most 6/B, B=floor(L/2);
* the conditional least-prime level K has tail Pr(K>=t)<=4*2^(-(t-T)) for t>=T=8(L+1).

Use the different splitting function

    f(k)=ceil(2 log_2(k+1)), k>=1.

For the far terms d>=2^f(k) p, least-prime injectivity gives the pointwise bound

    2 sum_{k>=L} 2^(-f(k))
      <= 2 sum_{k>=L} 1/(k+1)^2 <= 2/L.

For near terms p<=d<2^f(k) p, the conditional CRT mass a_L(p) of a least prime p is independent of the allowed offset d. Discarding selection and using Tonelli and the elementary block estimate bounds their conditional mean by (6/B) E[f(K)].

The function f is nondecreasing with increments at most 2: for k>=1, 2 log_2((k+2)/(k+1))<=2 and ceiling preserves an integer upper bound on the difference. For K>=L>=2, the elementary tail identity then gives

    E[f(K)] <= f(T) + 2 sum_{t>T} Pr(K>=t)
              <= f(T) + 8
              = O(log(L+1)).

Since B=floor(L/2)>=L/3 for L>=2, the combined estimate is

    E[V | X+c=0 mod Q_L] = O(log(L+1)/L).

For each fixed L, the conditional empirical mean converges to this expectation by the existing asymptotic L1 offset-tail theorem and periodic truncations, exactly as in step 1 of ElementaryZeroLiminf.md. No classical sieve input from sections 1-2 is used here. This replaces its O(1/sqrt(L)) bound by O(log(L+1)/L); it does not approach the sharper classical-sieve bound O((1+log log y)/log y) in ZeroLiminf.md when y=y_L.

## Formalization targets

1. Isolate the deterministic finite level-charge inequality with an abstract bound D_j(N)<=A N 2^(-j), before importing or proving a uniform rough-count theorem.
2. Prove the finite tail estimate and exponential-moment transfer separately; do not represent a sieve theorem by an unproved axiom in an unconditional submission.
3. The improved conditional split uses only finite dyadic charging and a convergent reciprocal-square series; retain the fixed-modulus order of limits.

No Lean files, Comparator targets, upstream statuses, or registration metadata are changed. This note does not certify the parent branch's written results.
