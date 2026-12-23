# Obstruction to fixed affine-prime carriers for Erdős #460(iii)

**Label: written analytic theorem.** The finite residue mechanism is a Lean candidate in this draft; the Selberg estimate and limiting conclusion below are not claimed kernel-verified. This is an obstruction to a proof route, not a counterexample to the full rough-divergence conjecture.

Let (P(y)=\prod_{q\le y, q\text{ prime}}q), (n_y=P(y)+c), for a fixed integer (c\ge2). Write (a) rough at (n) if (0<a<n) and no prime (q\le a) divides (n-a). For fixed integers (m\ge1,s\ge0), define
$$
R_{m,s}(n)=\sum_{p\text{ prime},\ 0<mp+s<n,\ mp+s\text{ rough}}\frac{1}{mp+s}.
$$

**Theorem.** For each fixed (m,s,c), (R_{m,s}(n_y)) is bounded uniformly in (y). If (s\ne c), its contribution from (p>Z) tends to zero uniformly for all sufficiently large (y) as (Z\to\infty). In particular, for (c=2),
$$\lim_{y\to\infty} R_{1,0}(P(y)+2)=\frac13.$$
The centered ray (p+c) has only a bounded-sum result here, not a zero-tail result. A fixed finite union of affine-prime rays therefore cannot establish rough divergence, even on even endpoints.

## Proof

For large dyadic (X), look at (p\in[X,2X)) and set (R=\lfloor X^{1/10}\rfloor). A rough offset (mp+s) avoids, modulo each prime (q\le R), the residue zero in (p) (primality), and when (q\nmid m), the residue (p\equiv (n_y-s)m^{-1}\pmod q). These residues are distinct precisely when (q\nmid n_y-s). Ignore any fixed finite exceptional prime set, including the prime divisors of (m) and small primes up to a sufficiently large fixed cutoff (K_0).

Use the standard Selberg upper sieve for these residue classes: with (omega(q)\in\{1,2\}) forbidden classes, squarefree-supported multiplicative (h(q)=\omega(q)/(q-\omega(q))), and (D=R^2),
$$
N(X)\ll X/J + \sum_{d\le D}\tau_3(d)2^{\omega_0(d)},\qquad J=\sum_{d\le R}h(d).
$$
Here (omega_0) counts distinct prime factors, and only products of sieving primes contribute. This is [Tao, Notes 4, Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/), with interval residue discrepancy bounded by (2^{\omega_0(d)}). The elementary estimates (\tau_3(d)\le d^2) and (2^{\omega_0(d)}\le d) make the remainder (O(D^4)=O(X^{4/5})).

### The reusable denominator spine

Select squarefree coprime (d_1,d_2\le\sqrt R), both coprime to the fixed omitted primes. Require every prime factor of (d_2) to have two forbidden classes. Then (h(d_1d_2)\ge 2^{\#\{q\mid d_1d_2:\omega(q)=2\}}/(d_1d_2)). Each product has at most that many permitted allocations of its prime factors to (d_1,d_2). Thus
$$J\ge \sum_{d_1,d_2\text{ permitted}}1/(d_1d_2).$$
Under reciprocal-weight sampling independently on the two ranges, the probability of divisibility by (q^j) is at most (q^{-j}), since removing the factor maps into the same allowed multiplicative set at a smaller cutoff. This also holds for samples restricted to integers coprime to a fixed modulus or to (P(y)), provided (q) is not excluded. Squarefree and pairwise-coprime restrictions therefore lose at most (3\sum_{q>K_0}q^{-2}) of the product mass. Choose (K_0) so this is less than (1/4).

### Case 1: (s\ne c)

For (q\le y), the exceptional condition (q\mid n_y-s) reduces to (q\mid c-s), a fixed finite excluded set. For (q>y) dividing (n_y-s), the reciprocal budget is at most
$$\frac{\log(n_y-s)}{y\log y}=O(1/\log y),$$
using Chebyshev's elementary (log P(y)=O(y)). Hence discarding (d_2) divisible by any of these exceptional primes loses at most (O(1/\log y)) of its reciprocal mass. For sufficiently large (y) all losses together are less than (1/2). Each unrestricted (apart from fixed exclusions) reciprocal mass is (asymp\log R), by finite inclusion-exclusion. Thus (J\gg (\log R)^2), uniformly in (y). It follows that the harmonic contribution of the ray in this dyadic shell is (O(1/\log^2 X+X^{-1/5})). The dyadic sum from (Z) to infinity goes to zero uniformly as (Z\to\infty).

For fixed (p), the rough predicate stabilizes because (n_y\equiv c\pmod q) eventually for every (q\le mp+s). When (c=2,m=1,s=0), (p=2) is blocked, (p=3) is rough, and every fixed prime (p\ge5) is blocked by a prime divisor of (p-2). Uniform tail control proves the limit (1/3).

### Case 2: (s=c,m>1)

Every sufficiently late (P(y)) is divisible by a fixed prime divisor of (m). This prime divides (n_y-(mp+c)=P(y)-mp) and is at most the offset. Thus the ray contributes zero.

### Case 3: (s=c,m=1)

If (p\le y), then (p\mid P(y)-p), so only (p>y) can contribute. For every sieve prime (q>y) there are two forbidden classes, since (q\nmid P(y)); for (q\le y) there is one.

In the denominator spine restrict (d_2) to be (y)-rough (all prime factors exceed (y)). Its reciprocal mass up to (T=\sqrt R) satisfies
$$
\sum_{d\le T,\ (d,P(y))=1}\frac1d\ge
\frac{\sum_{d\le T}1/d}{\prod_{p\le y}(1-1/p)^{-1}}
\gg \frac{\log T}{\log y}.
$$
The inequality comes from uniquely factoring an integer into its (y)-smooth and (y)-rough parts; the product bound is Mertens' theorem. The mass is also at least one. As before the squarefree/coprime losses are uniformly bounded, now without any dynamic exceptional-prime loss. Hence
$$
J\gg \log X\max(1,\log X/\log y).
$$
The dyadic reciprocal contribution is at most
$$
O\left(\frac{1}{\log X\max(1,\log X/\log y)}+X^{-1/5}\right).
$$
Sum only over shells (X\ge y/2) since (p>y). The ranges (log X\asymp\log y) and (log X\ge\log y) each contribute (O(1)) (the latter from the summable inverse-square tail multiplied by (log y)). This proves uniform boundedness.

## Mathematical spine and boundary

The obstruction is not parity: it applies on the even sequence (P(y)+2). The exact two-residue count and the weighted coprime factor-pair denominator explain why even the favorable shifted-prime ray (p+2) cannot carry divergent reciprocal mass on this sequence. A proof must exploit a family with genuinely growing parameters, such as composite offsets whose large-prime cofactor grows; it need not yet have growing prime-factor count (semiprimes with both factors growing remain viable). This theorem says nothing about the full rough sum over all offsets.

Independent finite prime-only check at (P(y)+2) for (y=3,5,7,11,13,17,19) gives respectively approximately 0.476190, 0.442514, 0.539686, 0.544512, 0.523313, 0.514043, 0.528695. These slowly varying finite values are consistent with a weak logarithmic convergence theorem, not evidence for the limiting value by themselves. No priority claim.


## Stronger obstruction: every fixed factor depth of the shifted offset

For \(K\ge1\), write \(\Omega\) for the number of prime factors counted with multiplicity, and define
\[
R_{s,K}(n)=\sum_{\substack{s<a<n,\ a\ {\rm rough}\\\Omega(a-s)\le K}}\frac1a.
\]
**Theorem (written):** For each fixed \(s\ge0,K\ge1,c\ge2\), \(R_{s,K}(P(y)+c)\) is uniformly bounded in \(y\). If \(s\ne c\), its large-offset tail tends uniformly to zero for sufficiently large \(y\). This includes the unshifted semiprime and every fixed bounded-factor-depth family. Consequently, if (iii) is true, on the centered primorial sequence the additional divergent mass must escape every fixed depth \(\Omega(a-s)\le K\), for each fixed shift \(s\).

**Proof.** The term \(a-s=1\) is harmless. In a dyadic range \(X\le u=a-s<2X\), choose the largest prime divisor \(p\) of \(u\) and put \(m=u/p\). Then \(\Omega(m)\le K-1\), \(m\le 2X^{1-1/K}\), and \(X/m\le p<2X/m\). Put \(W=X/m\), so \(\log W\gg_K\log X\). For each fixed \(m\) apply the same two-residue sieve to \(p\) at scale \(W\), with \(R=W^{1/10}\). The additional exceptional primes dividing \(m\) have reciprocal sum at most \((K-1)/K_0\) outside the fixed omitted primes up to \(K_0\). Choosing \(K_0\) large depending only on \(K\) preserves a uniform constant fraction in the denominator spine. The error after summing all cofactors is
\[
\sum_{m\le 2X^{1-1/K}}(X/m)^{4/5}\ll_K X^{1-1/(5K)}.
\]
Divide the count by \(X\) for a harmonic upper bound.

*For \(s\ne c\).* The other exceptional primes still have reciprocal sum \(O(1/\log y)\) outside the fixed small-prime set, so \(J\gg_K\log^2 W\). Also
\[
\sum_{\substack{m\le2X\\\Omega(m)\le K-1}}\frac1m
\le \sum_{j=0}^{K-1}\left(\sum_{p\le2X}\frac1p\right)^j
\ll_K(1+\log\log X)^{K-1}.
\]
The dyadic harmonic upper bound is therefore
\[
O_K\left(\frac{(1+\log\log X)^{K-1}}{\log^2 X}+X^{-1/(5K)}\right).
\]
This is summable over dyadic shells with a uniformly vanishing tail.

*For \(s=c\).* Roughness implies \((u,P(y))=1\): if a prime \(q\le y\) divides \(u\), it divides \(P(y)-u=n-a\) and \(q\le u<a\). Thus every prime factor of \(m,p\) exceeds \(y\), and a nontrivial \(u\) is \(>y\). The extra bad primes dividing \(m\) now have mass at most \((K-1)/y\). Restrict \(d_2\) to be \(y\)-rough in the denominator spine and discard those bad primes. The same product-mass estimates give \(J\gg_K \log W\max(1,\log W/\log y)\), so \(J\gg_K\log X\max(1,\log X/\log y)\). By Mertens' theorem,
\[
\sum_{\substack{m\le2X,\ \Omega(m)\le K-1\\(m,P(y))=1}}\frac1m
\ll_K(1+\log^+(\log(2X)/\log y))^{K-1}.
\]
The main dyadic mass is bounded by a constant depending only on \(K\) times
\[
\frac{(1+\log^+(\log(2X)/\log y))^{K-1}}
{\log X\max(1,\log X/\log y)} .
\]
Starting at \(X\ge y/2\), the sum is bounded uniformly in \(y\) by the change of variables \(v=\log X/\log y\): the resulting tail integral is comparable to
\[
\int_1^\infty (1+\log v)^{K-1}v^{-2}\,dv<\infty.
\]
The error terms are also summable. This completes the written extension. It does not establish rough divergence, nor a bound uniform in \(K\). Its use is to rule out bounded-factor-depth offset supply, including the growing semiprime route, as the complete solution.

Independent SPF controls through \(n=9,699,692\) also classified rough mass by \(\Omega(a)\) and \(\Omega(a-2)\). At this endpoint the centered depth 0,1,2,3,4 contributions are approximately 0.333333, 0.784254, 0.226170, 0.022759, 0.000294, with no larger positive centered depth observed. The total rough sum (including small offsets outside that classification) is 2.366811. These are finite controls only; the constants in the fixed-depth estimates can grow rapidly with \(K\).
