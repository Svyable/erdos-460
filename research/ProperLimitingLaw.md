# Limiting law for the proper-only Erdős 460 sum

Research note, 2026-12-06. Written proof, not yet Lean-verified; novelty not established. Extends [ElementaryProper.md](ElementaryProper.md), using its elementary periodic counting estimate and factorial forcing construction. No asymptotic prime number theorem or imported sieve theorem is required.

## Theorem

For each of the two finite greedy conventions b, let P_b(n) denote the proper-only reciprocal sum. There exists a probability measure mu_b on [0,infinity) such that the empirical laws of P_b(1),...,P_b(N) converge weakly to mu_b. Moreover:

1. The empirical means converge to the mean of mu_b, which is finite (at most 42 by the preceding note).
2. For every real C, mu_b((C,infinity)) > 0; in particular the support is unbounded.
3. There are absolute constants c,C_0>0 such that mu_b((t,infinity)) <= C_0 exp(-ct) for t>=0. This tail assertion concerns the limiting law, not a uniform exponential-moment bound on the finite empirical laws.

The positive-density high-value conclusion also holds directly for the original sequence: for every C, the set of n with P_b(n)>C has positive lower natural density. The same is true of a bounded-value set, by the earlier 42N bound. No assertion is made about full truncated divergence or rough-only pointwise divergence.

## 1. A prime harmonic bound on double-exponential levels

Define k(p)=k for 2^(2^k)<=p<2^(2^(k+1)), k>=0. For every k,

    sum_{p prime, k(p)=k} 1/p <= 2.

Indeed for i>=2 put t=2^i. All primes t<p<2t divide binom(2t,t), which is at most 4^t. There are therefore at most 2t/i of them, and their reciprocal sum is at most 2/i. The endpoints are composite. For i=1 the sum is 1/2+1/3<=2. The kth level consists of 2^k such dyadic blocks with i>=2^k, giving the claim.

## 2. Uniform asymptotic L1 tightness of the proper tail

This step holds for arbitrary families A_n of pairwise coprime translates, not just greedy ones. Write p=P^-(m), d=n-m for a proper term, so p<=d. Within each A_n every least prime factor occurs at most once. Let T_L(n) be the proper weight with k(p)>=L, L>=1. Put f(k)=ceil(sqrt(k)). Separate d>=2^f(k) p (far) from p<=d<2^f(k)p (near).

Far weight for each n is bounded by 2 sum_{k>=L} 2^(-f(k)), tending to zero (group by f(k)=r, with at most 2r-1 values of k for r>=1).

For the near weight, fix m<=N and ignore selection. Summing over all n with the indicated offsets contributes at most f(k(P^-(m))), by dyadic harmonic blocks. Set K=k(N), B=floor(K/2), and take N large enough that K>=max(2,L). The previous note proves, by counting complete periods of the product of primes up to 2^min(2^j-1,B), that

    D_j(N) := #{2<=m<=N : k(P^-(m))>=j}
             <= 4N [1/(2^j-1)+1/B], 1<=j<=K.

For clarity, the period Q is at most y^y<=N with y=2^min(2^j-1,B), and its coprime proportion is at most 1/H_y<=2/min(2^j-1,B). Counting at most N/Q+1 periods proves the displayed bound.

Discrete summation by parts gives exactly

    sum_{m: k(P^-(m))>=L} f(k(P^-(m)))
      = f(L) D_L(N) + sum_{j=L+1}^K (f(j)-f(j-1)) D_j(N).

After dividing by N, the error from 1/B is at most 4f(K)/B, which tends to zero. The remaining bound is

    4 f(L)/(2^L-1)
      + 4 sum_{j>L} (f(j)-f(j-1))/(2^j-1).

It tends to zero with L, since f(L)=O(sqrt(L)) and the increments are 0 or 1. Combining near and far proves

    lim_{L->infinity} limsup_{N->infinity} (1/N) sum_{n<=N} T_L(n) = 0.

Now let P_{b,D}(n) be the proper weight from offsets d<=D. For arbitrary A_n, the weight with d>D and k(p)<L is at most 2^(2^L)/D, by injectivity of p and the bound on the number of possible primes. Thus

    lim_{D->infinity} limsup_{N->infinity}
      (1/N) sum_{n<=N} [P_b(n)-P_{b,D}(n)] = 0.      (★)

First take L large, then D large. This order of limits is essential.

## 3. Periodic truncations and limiting law

The greedy rule is unique: scan offsets in increasing order, selecting exactly when compatible with all earlier selections and, for b=true, with offset zero. The reverse implication follows from admissibility, the forward implication from greedy maximality at each offset.

For n>D the decisions through D depend only on n modulo M_D=lcm(1,...,D). Indeed gcd(n-d,n-e)=gcd(n-d,d-e) for 0<=e<d, so the compatibility predicates depend on residues modulo divisors of M_D. Properness is equivalent to divisibility of n-d by some prime <=d, likewise determined by those residues.

The resulting periodic functions for different D are compatible under projection of residues. Let X be Haar-uniform in the profinite integers (equivalently use the consistent uniform residues modulo D!). Write V_D(X) for the finite proper sum computed from those residues. Then V_D>=0 and V_D increases in D. The average of P_{b,D}(n) converges to E V_D because it is eventually periodic. The 42N bound from the preceding note gives E V_D<=42. By monotone convergence V=lim_D V_D is finite almost surely and E V<=42.

Let mu_b be the law of V. For a bounded Lipschitz function h, its empirical average applied to P_b differs from that applied to P_{b,D} by at most Lip(h) times the empirical average of the nonnegative tail. The periodic average for P_{b,D} converges to E h(V_D), and E h(V_D) tends to E h(V). Equation (★) proves convergence for every bounded Lipschitz h, hence weak convergence. The same estimate for h(x)=x (Lipschitz, though unbounded) proves convergence of empirical means to E V.

## 4. Positive lower density and unbounded support

Fix C. Choose y>=3 so the sum of 1/(p+s) over odd primes p<=y exceeds C, where s=0 or 2 according to the convention. This is possible by divergence of prime reciprocals. Set M=(y+3)!.

The earlier forcing lemma applies to every sufficiently large Q divisible by M, not merely to Q=M: for n=Q+s, the offsets p+s are selected and proper. Thus the set P_b(n)>C contains all sufficiently large n congruent to s modulo M and has lower density >=1/M.

The same forcing takes place in the finite residue function V_{y+2}, because any residue X=s mod M is realized by arbitrarily large such n. Consequently mu_b((C,infinity))>=1/M>0. This uses the finite periodic witness, not an invalid inference about an open set from weak convergence.

## 5. Exponential upper tail of the limiting law

Work directly with Haar-uniform X. For each offset d, the probability that X-d has a least prime divisor p equals

    rho_p = (1/p) prod_{q<p, q prime}(1-1/q),

by finite CRT; the expression is independent of d. Divisibility by a prime and absence of smaller prime divisors are well-defined residue conditions. Every proper selected offset has such a least prime p<=d, and no p can be used twice: the compatibility condition excludes two offsets sharing a divisor p. (All these statements already hold for finite truncations.)

For k>=1 let theta_k=sum_{p in level k} rho_p. This is at most the probability that X avoids every prime <=2^(2^k-1); by the finite Euler product and harmonic lower bound used in the preceding note,

    theta_k <= 2/(2^k-1).

For k>=L>=1 split into far d>=2^k p and near p<=d<2^k p. The far contribution is pointwise at most 2 sum_{k>=L}2^(-k). For near contributions drop selection and take expectations, interchanging nonnegative sums by Tonelli. For each p the near offset harmonic sum is at most k; hence

    E[weight from levels >=L]
       <= 2 sum_{k>=L}2^(-k) + sum_{k>=L} k theta_k
       <= C_1 (L+1) 2^(-L)

for an absolute C_1 (for example 16). Levels k<L have total weight at most 2L pointwise by prime injectivity. Markov therefore gives

    Pr(V>2L+1) <= C_1 (L+1) 2^(-L).

For t>=3 take L=floor((t-1)/2)>=1. Absorbing the polynomial factor into a weaker exponential proves the asserted bound with suitable absolute constants; for instance one can take c=log(2)/4 and enlarge C_0 to cover t<3. In particular all polynomial moments of the limiting law exist, as do exponential moments of sufficiently small positive order.

## Verification / scope

The proof uses elementary prime harmonic estimates, finite congruences and standard probability convergence. The critical new mathematical step is (★), which cannot be inferred from the uniform 42N bound alone. A future formal proof should first establish the deterministic uniform-tail theorem and periodic truncation lemma; only then construct the limiting law. A second useful standalone formal target is the positive lower density of arbitrarily high proper sums, obtained from the existing finite forcing lemma.

The preceding note records related prior work and open questions. This note does not claim priority, Lean certification, Palomar registration, or acceptance by Google DeepMind.
