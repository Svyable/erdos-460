# Summable multiscale rough fluctuations in the CRT model

2026-12-07. Written proof candidate, not Lean-certified or independently reviewed. Extends the finite pair-correlation inequality in NoAtomAtZero.md, and is distinct from the known average-order and density-one results. No claim of priority.

## Theorem

Let X have independent uniform residues modulo every prime (Haar measure on the profinite integers suffices). Define I_a=1 if X is not congruent to a modulo any prime <=a, and 0 otherwise. Set R_D=sum_{1<=a<=D} I_a/a, and V(t)=prod_{p<=t}(1-1/p). Then there is a finite nonconstant random variable Z such that

    R_D - exp(-gamma) log log D -> Z

almost surely and in L2. In fact the sum of the L2 norms of the centered dyadic block increments is finite. This uses classical Mertens product with relative error O(1/log t) and the elementary Chebyshev bound theta(t)<=C t.

## 1. Fixed-cutoff weighted blocks

For D=2^j, z=D or 2D, define T(D,z)=sum_{D<=a<2D} 1/a times the indicator of avoiding X mod p for every p<=z. Write H=sum_{D<=a<2D}1/a. Its unconditional mean is V(z)H.

Take y=floor(log D/(4C)), for sufficiently large D, and Q=prod_{p<=y}p<=D^(1/4). Condition on all residues through y. The surviving residue classes modulo Q have exactly Q V(y) elements, regardless of the conditioned residues. Each such class has h consecutive points of spacing Q in the block, with h>=floor(D/Q). In one such class let S be the weighted survivor sum after the remaining primes y<p<=z, and alpha=V(z)/V(y). Its conditional mean m=alpha sum 1/a lies between alpha h/(2D) and alpha h/D.

For distinct indices i,k in this class the conditional joint survival probability is at most alpha^2 F(|i-k|), with

    F(t)=prod_{p>y,p|t}(1+1/(p-1)).

The divisor expansion and triangular pair count proved in NoAtomAtZero.md give

    sum_{i!=k} (F(|i-k|)-1) <= h(h-1)(exp(1/y)-1).

Using weights at most 1/D, and the individual variance at most alpha, gives

    Var(S | small residues)
      <= [alpha h + alpha^2 h(h-1)(exp(1/y)-1)]/D^2.

Consequently the conditional L2 norm of S-m is at most

    2m sqrt(1/(alpha h)+exp(1/y)-1).

No independence between different classes is asserted or needed. By the triangle inequality in conditional L2, sum this bound across all surviving classes.

As in NoAtomAtZero.md, alpha >= (2D+1)^(-1/2), by comparing with the product over all odd integers. Hence alpha h is bounded below by a positive constant times D^(1/4). The conditional mean of T(D,z) is alpha times the reciprocal weight of the surviving small-prime classes. By periodic counting the count in any initial part of the block differs from V(y) times its length by at most Q; summation by parts gives

    |E(T(D,z)|small residues)-V(z)H| <= 2 alpha Q/D.

Mertens gives V(z)=O(1/log D). Since y is of order log D, the conditional L2 bound is O((log D)^(-3/2)), uniformly in the conditioned residues. Taking unconditional L2 and adding the mean discrepancy proves

    ||T(D,z)-V(z)H||_2 = O((log D)^(-3/2)).

## 2. Moving threshold and summable error

Let B_j=sum_{2^j<=a<2^(j+1)} I_a/a. Pointwise,

    T(D,2D) <= B_j <= T(D,D).

The means V(D)H and V(2D)H both equal exp(-gamma)/j + O(j^(-2)), by the quantitative Mertens product and H=log 2+O(1/D). The sandwich and L2 triangle inequality imply

    ||B_j-exp(-gamma)/j||_2 = O(j^(-3/2)).

This is summable. It follows by Tonelli and L1<=L2 that the absolute sum of these centered increments is finite almost surely. Completeness of L2 and the triangle inequality also give convergence in L2 with norm of the tail from j>=J bounded by O(J^(-1/2)). The harmonic sum minus log J converges, proving the theorem at dyadic endpoints. For arbitrary D between dyadic endpoints, the additional rough weight is bounded by B_j, which tends to zero a.s. and in L2; the logarithmic centering changes by O(1/j). This proves the full cutoff limit.

## 3. Nonconstancy

Condition on X mod 2. For a>=2, E I_a conditional on the parity opposite to a is 2V(a), and it is zero for the same parity. Thus

    E(Z|X even)-E(Z|X odd)
      = 2 sum_{a>=2} (-1)^(a+1) V(a)/a < 0.

The equality follows from L2 convergence (hence L1) and finite conditional expectations. The strictly negative sign follows by grouping each even a with the next odd a: V(a)/a is strictly decreasing and positive. The alternating series converges. Therefore Z is nonconstant.

## 4. Quantitative density consequence for actual integers

Fix C0>=0. Choose integer K=floor(log_2(c log N)) with c>0 sufficiently small that Q(2^K)<=sqrt(N), by the Chebyshev bound. Choose J=floor(delta K), with fixed delta>0 sufficiently small in terms of C0 that exp(-gamma) log(1/delta)>C0+2. For large N, the mean reference sum exp(-gamma) sum_{J<=j<K}1/j exceeds C0+1. The L2 norm of the centered band sum is O(J^(-1/2)). Chebyshev implies

    Pr(sum_{J<=j<K} B_j <= C0) = O_C0(1/K).

The band is a function of residues modulo Q(2^K), so its empirical event frequency on 1<=n<=N differs from its model probability by at most Q(2^K)/N. For n>2^K all terms in the band are forced greedy terms, in either convention. Therefore

    #{n<=N : W_b(n)<=C0}/N = O_C0(1/log log N).

This is an elementary CRT-plus-Mertens route to a quantitative density-one divergence statement, not a claim of the strongest known exceptional-set estimate. It uses only logarithmic-sized cutoffs. In addition, taking D_N=floor(c log N), the empirical distributions of R_{D_N}(n)-exp(-gamma)log log D_N converge weakly to Z by the same periodic transfer and the model convergence, discarding n<=D_N if interpreting this as a genuine positive-translate prefix.

Combining with the previously derived finite almost-sure proper weight in ProperLimitingLaw.md also gives a centered full greedy prefix limit in the residue model (and in L2, using the exponential tail there). Its nonconstancy is not claimed here.

## 5. Fundamental limitation

The theorem is not a pointwise result about the full truncated integer sum. For instance the profinite point X=0 has I_a=0 for every a>=2, since a has a prime divisor <=a. Its rough sum is identically 1, even though the random model diverges almost surely. Arbitrarily long finite prefixes of this exceptional profile occur for multiples of the primorial through the cutoff, as proved in PrimorialRigidity.md. This blocks an argument based solely on fixed-prefix compactness or generic residue histories. The arithmetic constraint linking n to its residue profile at cutoffs growing much faster than log n remains unresolved.

References: https://www.erdosproblems.com/460 ; https://arxiv.org/abs/2606.17955 (Li, average order and almost-all results; no priority claim here); https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html (quantitative classical Mertens product); https://arxiv.org/abs/1908.08613 (Banks-Ford-Tao random residue sieve). Formal verification, independent review and a detailed comparison with Li's quantitative results remain open.
