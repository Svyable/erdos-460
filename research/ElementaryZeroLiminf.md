# Elementary zero liminf via the conditional limiting law

2026-12-06. Written proof candidate, not Lean-certified. This replaces the analytic inputs in [ZeroLiminf.md](ZeroLiminf.md) with finite prime products and the asymptotic L1 tail estimate from [ProperLimitingLaw.md](ProperLimitingLaw.md). No Mertens asymptotic, Brun sieve bound, or Li average-order theorem is used.

## Statement

Write y_L=2^(2^L), Q_L=product of primes <=y_L, and c=0 when offset zero is included, c=1 otherwise. For L>=2, the conditional progression mean exists and satisfies

    lim_{N->infinity} (Q_L/N) sum_{n<=N, n+c = 0 mod Q_L} P_b(n)
      = E[V | X+c = 0 mod Q_L]
      = O(1/sqrt(L)).

Here V is the proper-weight random variable on Haar-uniform profinite integers X from ProperLimitingLaw.md. The implicit constant is absolute and works for both conventions. In particular, liminf P_b(n)=0; for every epsilon>0 the set of n with P_b(n)<=epsilon has positive lower natural density. The limiting law has zero in its support. This rate is weaker than the classical-sieve rate in ZeroLiminf.md but has much simpler analytic dependencies.

## Proof

1. **Conditioning is legitimate.** For any fixed modulus Q and residue a, the finite-offset weight through D is eventually periodic modulo lcm(Q,D!). Thus its progression mean equals the corresponding conditional expectation of V_D. The discrepancy between the full and truncated progression means is at most Q times the full empirical mean of the nonnegative tail. The asymptotic L1 estimate (★) in ProperLimitingLaw.md therefore gives convergence of the full progression mean to the conditional expectation of V, by monotone convergence. Q is fixed while N and then D tend to infinity. There is no assertion of uniformity in Q in this step.

2. **Suppression of small primes.** On X+c=0 mod Q_L, every selected proper offset d has least prime divisor p>y_L and gcd(d+c,Q_L)=1. This is the finite small-prime suppression lemma in ZeroLiminf.md. It applies on the profinite cylinder because all decisions and properness through any fixed d are finite residue conditions, and the cylinder can be represented by arbitrarily large positive n. Equivalently, the finite proof transfers directly to residue predicates.

3. **A cheap offset sieve.** Set B=floor(L/2), z=2^B, R=product of primes <=z. Then R<=z^z=2^(B*2^B)<=y_L. R divides Q_L. For any integer D>=p>y_L, the offsets d in [D,2D) satisfying gcd(d+c,Q_L)=1 form a subset of those with gcd(d+c,R)=1. The corresponding integers d+c are positive and <=2D. Counting complete periods plus one shows their number is at most (2D/R+1) phi(R)<=3D phi(R)/R. By the finite Euler product and harmonic lower bound,

    phi(R)/R <= 1/H_z <= 2/B.

Consequently their reciprocal sum is at most 6/B. This deliberately uses a much smaller sieve cutoff than y_L so the complete-period error is harmless. It avoids any uniform rough-number sieve theorem.

4. **Conditional prime law.** For allowed offsets gcd(d+c,Q_L)=1, the conditional probability that the least prime divisor of X-d is p>y_L is

    a_L(p) = (1/p) product_{y_L<q<p, q prime}(1-1/q).

This follows by finite CRT and does not depend on d. These masses sum to one: the probability of avoiding all primes beyond y_L is zero by the divergence of prime reciprocals (or the Euler-product harmonic upper bound). Write k(p)=k when 2^(2^k)<=p<2^(2^(k+1)), and let K be the level of a random prime with masses a_L(p). Then K>=L.

For t>=L+1, the unconditional probability of a least-prime level >=t is at most 2/(2^t-1), by the finite Euler product as in ProperLimitingLaw.md. Also the elementary dyadic-binomial prime estimate there gives sum_{p<=y_L}1/p<=2(L+1). Since -log(1-1/p)<=2/p for p>=2,

    V(y_L):=product_{p<=y_L}(1-1/p) >= exp(-4(L+1)).

(The inequality follows by integrating 1/(1-u)<=2 for 0<=u<=1/2.) Conditioning the ordinary least-prime distribution on p>y_L therefore yields

    Pr(K>=t) <= min(1, 2 exp(4(L+1))/(2^t-1)).

In particular, for t>=T=8(L+1), this is <=4*2^(-(t-T)), since 8 log 2>4. With f(k)=ceil(sqrt(k)), discrete tail summation and increments <=1 show

    E f(K) <= f(T) + sum_{t>T} Pr(K>=t) <= f(T)+4 = O(sqrt(L)).

This does not require a sharp lower estimate for the prime product.

5. **Near and far weight.** Use the same split as ProperLimitingLaw.md: far offsets have d>=2^f(k(p)) p, near offsets have p<=d<2^f(k(p)) p. Least-prime injectivity and the level reciprocal-prime bound <=2 give the pointwise far upper bound

    2 sum_{k>=L} 2^(-ceil(sqrt(k))) = O((sqrt(L)+1) 2^(-sqrt(L))).

For the near weight, discard selection and use Tonelli on nonnegative terms. The allowed offset harmonic sum for a fixed p is at most 6 f(k(p))/B, by step 3 applied to the f(k(p)) dyadic blocks. Conditional expectation of the near weight is therefore at most

    (6/B) sum_{p>y_L} a_L(p) f(k(p))
      = (6/B) E f(K)
      = O(1/sqrt(L)).

Combine with step 1. All estimates hold for both conventions.

6. **Consequences.** Choose L so the bound is <epsilon/2. Markov's inequality on the progression gives positive lower density >=1/(2Q_L) of inputs with P_b(n)<=epsilon. The same conditional estimate directly gives Pr(V<=epsilon)>=1/(2Q_L). Nonnegativity proves zero liminf. Combine with the already written positive-density high-value result to obtain oscillation from zero to arbitrarily large values.

## Formalization boundary

The new ingredient is the small-period offset sieve combined with a crude conditional prime-level tail estimate. It removes the uniform rough-count and Mertens dependencies, rather than assuming them in Lean. The formal work still requires the finite prime-product estimate, level bound, unconditional L1 tail estimate, and a passage from finite periodic averages to the conditional mean. No claimed priority, formal certification, or upstream acceptance.
