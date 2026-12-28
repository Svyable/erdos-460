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


## Uniform layer bound (sharper quantitative spine)

**Theorem (written, stronger):** For each fixed \(c\ge2,s\ge0\) there is a constant \(C_{c,s}\) such that for every \(y\) and every \(k\ge0\),
\[
\sum_{\substack{s<a<P(y)+c,\ a\ {\rm rough}\\\Omega(a-s)=k}}\frac1a\le C_{c,s}.
\]
In particular, the cumulative mass in the first \(K+1\) shifted depth layers is \(O_{c,s}(K+1)\), with the constant independent of \(K,y\). If the total rough weight tends to infinity along \(P(y)+c\), its shifted-depth median grows at least linearly in that total weight (up to the finite contribution from \(a\le s\)).

**Proof spine: group by largest prime, not by offset size.** Ignore the single \(u=a-s=1\) term. Write \(u=mp\) with \(p\) its largest prime factor, and group \(p\in[P,2P)\), \(P=2^j\). The harmonic factor is at most \(1/(mP)\). Since \(m\le n=P(y)+c\) for every candidate counted, apply the same two-residue Selberg estimate uniformly to \(p\) for each such \(m\). The error is \(O(P^{4/5})\) before division by \(P\).

### Centered shift \(s=c\)

Every prime of \(m,p\) exceeds \(y\). The additional bad primes dividing \(m\) have reciprocal total at most \(\log n/(y\log y)=O(1/\log y)\), independently of its depth. Thus the earlier denominator bound holds with constants independent of \(m,k\), now with sieve scale \(P\):
\[
w_j=\frac{1}{j\max(1,j/j_0)}+2^{-j/5},\qquad
j_0=\lfloor\log_2 y\rfloor\ge1,
\]
up to a uniform constant, and only \(j\ge j_0-1\) contribute.

For depth \(k\ge1\), put \(d=k-1\). Dropping the cofactor size bound after applying the uniform sieve, its reciprocal mass is bounded by the coefficient of \(z^d\) in
\[
F_j(z)=\prod_{y<q\le2P,\ q\ {\rm prime}}(1-z/q)^{-1}.
\]
Write \(\preceq\) for coefficientwise inequality of nonnegative power series. For a fixed sufficiently large \(Y_0\), Mertens and Euler product expansion give, uniformly for \(y\ge Y_0\),
\[
F_j(z)\preceq e^{Cz}e^{t_jz}E(z),\quad t_j=\log^+(j/j_0),\quad
E(z)=\exp\Big(\sum_{q>Y_0}\sum_{\ell\ge2}\frac{z^\ell}{\ell q^\ell}\Big),\quad E(1)<\infty.
\]
The finitely many smaller \(y\) can be covered by enlarging the constant. Indeed the linear coefficient of \(\log F_j\) is bounded by \(C+t_j\); all remaining coefficients are bounded by those in \(\log E\).

The finite measure with atoms of mass \(w_j\) at \(t_j\) has tail
\[
\sum_{t_j\ge T}w_j\ll e^{-T}\quad(T\ge0),
\]
since for \(T>0\), \(j\ge j_0 e^T\), and the shell weights there are at most \(j_0/j^2+2^{-j/5}\). At \(T=0\) the entire sum is bounded. Consequently every coefficient of \(\sum_j w_je^{t_jz}\) is bounded by a common constant: for \(d\ge1\),
\[
\frac1{d!}\sum_j w_jt_j^d
=\frac1{(d-1)!}\int_0^\infty T^{d-1}\sum_{t_j>T}w_j\,dT\ll1.
\]
The same bound for \(d=0\) is the total mass estimate. Multiplying by the nonnegative-coefficient series \(e^{Cz}E(z)\), whose sum at 1 is finite, leaves every coefficient uniformly bounded. This proves the centered layer bound without a loss depending on \(k\).

### Off-center shift \(s\ne c\)

Here \(m\) may have small prime factors. Set \(B(m)=\prod_{q\mid m}(1-1/q)^{-1}\). For sufficiently large \(y\), \(B(n-s)\) is bounded in terms of \(c,s\): small prime divisors divide \(c-s\), and the reciprocal budget of larger ones is \(O(1/\log y)\). In the denominator spine omit a fixed small-prime set in both \(d_1,d_2\), and additionally require \(d_2\) coprime to \(m(n-s)\). By the same unique smooth/rough harmonic factorization (now with the finite bad-prime set), the \(d_2\) harmonic mass at cutoff \(\sqrt R\) is at least a constant times \(\log R/B(m)\). The squarefree and mutually coprime losses are uniformly bounded by the reciprocal-weight union bound after omitting the fixed small-prime set. Therefore \(J\gg_{c,s}\log^2P/B(m)\), and the sieve contribution after harmonic weighting is bounded by
\[
O_{c,s}\big((j^{-2}+2^{-j/5})B(m)/m\big).
\]

Cofactor generating function with this weight factors exactly as
\[
\prod_{q\le2P}\Big(1+B(q)\sum_{\ell\ge1}(z/q)^\ell\Big)
=\prod_{q\le2P}(1-z/q)^{-1}\prod_{q\le2P}\left(1+\frac{z}{q(q-1)}\right).
\]
The second product has uniformly bounded sum at 1. The first is coefficientwise dominated by \(e^{Cz}e^{(\log j)z}E_1(z)\), with \(E_1(1)<\infty\), from the prime reciprocal Mertens bound and the higher powers of \(q^{-1}\). The measure with weights \(j^{-2}+2^{-j/5}\) at \(\log j\) again has tail \(O(e^{-T})\), so the same factorial-moment argument bounds every coefficient. The constants are independent of the layer \(d=k-1\). Enlarge to cover finitely many small \(y\) and the finitely many initial \(P\). This proves the theorem for every fixed shift.

**Consequence.** For a centered endpoint with total rough mass \(F\), let \(F'=F-\sum_{a\le s,\,a\text{ rough}}1/a\ge F-H_s\). The first \(K+1\) depth layers contain at most \(C_{c,s}(K+1)\), so for \(K+1\le F'/(2C_{c,s})\), at least \(F'/2\) of rough mass sits beyond layer \(K\). This is a quantitative barrier to any proof that only produces a bounded number of factor layers. Neither sharpness of the numerical constant nor a matching lower bound on any layer is asserted.


## Raw-carrier concentration versus actual rough mass (written route-kill)

Take \(n=P(y)+c\) and consider positive centered raw offsets \(a=c+u<n\) with \((u,P(y))=1\), without asserting roughness of their translates. Put
\[
L=\sum_{y<p\le P(y)}\frac1p=\log y-\log\log y+O(1)
\]
by Mertens and Chebyshev's estimates for \(\log P(y)\). The total raw reciprocal mass is \(\gg_c e^L\): indeed \(\sum_{u<P(y),(u,P(y))=1}1/u\gg\log P(y)/\log y\) by the smooth/rough harmonic factorization, and \(1/(c+u)\ge(1+c)^{-1}/u\).

For \(z\) near 1, the entire generating sum of raw weights is bounded above by
\[
\sum_{\substack{u<P(y)\\(u,P(y))=1}}\frac{z^{\Omega(u)}}{c+u}
\le\prod_{y<p\le P(y)}(1-z/p)^{-1}
\ll e^{zL}.
\]
The bound is uniform for \(1/2\le z\le2\) and sufficiently large \(y\), since the higher-power logarithmic terms sum to \(O(1)\). Set \(z=e^{1/\sqrt L}\) for the upper-depth tail, and \(z=e^{-1/\sqrt L}\) for the lower-depth tail. For each fixed \(B>0\) the mass outside \(L-B\sqrt L\le\Omega(u)\le L+B\sqrt L\) is \(O(e^{L-B+O(1)})\), by multiplying by the appropriate threshold power of \(z^{-1}\). Choose \(B\) a sufficiently large constant depending on \(c\). At least a positive constant times \(e^L\) raw mass is in this window of \(O(\sqrt L)\) depth layers. In particular some depth \(k_y=L+O(\sqrt L)\) has raw reciprocal mass
\[
\gg_c\frac{e^L}{\sqrt L}\asymp \frac{y}{(\log y)^{3/2}}.
\]

The uniform layer theorem above, however, gives \(O_c(1)\) actual rough reciprocal mass in every centered depth layer, including \(k_y\). Thus the actual-to-raw mass ratio at that layer is \(O_c((\log y)^{3/2}/y)\), tending to zero. This explicitly rules out a uniform positive-fraction transfer from raw centered deep carriers, even at their typical growing factor depth. It does not rule out a lower bound on actual surviving mass spread over an unbounded range of depth layers, and does not prove or disprove #460(iii). Both the concentration and the uniform layer theorem here are written analytical results, not Lean endpoints.


## Center-lift renormalization and paid tail loss (written)

Write \(R(n)=\sum_{0<a<n,\,a\text{ rough}}1/a\). Let \(M\) be divisible by all primes \(\le y\), with \(M>1\), and \(2\le c<y\). Define the deep tail
\[
D_M(c)=\sum_{y<u<M\,:\,P^-(M-u)>u+c}\frac{1}{u+c},
\]
where \(P^-(1)=+\infty\). Then the **whole** rough sum splits exactly:
\[
R(M+c)=R(c)+\frac1{c+1}+D_M(c).
\]
For \(a<c\), every relevant prime divides \(M\), so the rough predicate is exactly that of \(c\). The mark \(a=c\) is blocked by 2. The unit carrier \(a=c+1\) survives since \(M-1\) has no prime factor \(\le y\). Every \(a=c+u\), \(2\le u\le y\), is blocked by a prime divisor of \(u\). The remaining terms have exactly the displayed deep-tail form.

On increasing \(c\) to \(d<y\), the translate \(M-u\) is unchanged, so the deep tail only decreases. For a surviving term, its weight decrease is at most \((d-c)/u^2\), and the sum of these bounds over \(u>y\) is \(\le(d-c)/y\). A disappearing term has a prime divisor \(p\) with \(u+c<p\le u+d\). Put \(s=p-u\); then \(c<s\le d\) and \(p\mid M+s\). The map from lost \(u\) to \((s,p)\) is injective, since \(u=p-s\). Also \(p/(u+c)\le2\), since \(s\le y<u\). Therefore
\[
0\le D_M(c)-D_M(d)
\le \frac{d-c}{y}+2\sum_{c<s\le d}\sum_{\substack{p\mid M+s\\p>y}}\frac1p
\le \frac{d-c}{y}+\frac{2(d-c)\log(M+d)}{y\log y}.
\]
The last estimate uses the product of distinct divisors \(p>y\) being at most \(M+s\). In particular for \(M=P(y)\), Chebyshev gives
\[
R(P(y)+d)-R(P(y)+c)=R(d)-R(c)+\frac1{d+1}-\frac1{c+1}+O((d-c)/\log y).
\]
This is uniform for \(2\le c\le d<y\). The normalized deep remainder becomes flat across a growing center window \(d-c=o(\log y)\), retaining all rough marks rather than truncating at a fixed offset. It does not supply a divergent lower bound for the base remainder \(D_{P(y)}(2)\).

Finite exact predicate/translation transport and prime-payment core are staged in AffineCarrierObstruction.lean. Reciprocal sum and analytic bound here are written; finite numeric controls for y=3,5,7,11,13,17 agree with the split and payment bounds. No closure of (i) or (iii).

### Joint center-drift budget (height-sensitive)

Let 2≤c≤d<y, K=d−c, and M be the primorial P(y). For each tail mark u>y lost when advancing the center, the previous payment lemma picks a prime p=u+s dividing M+s with c<s≤d. The same p cannot pay at two different centers: since p>y≥d−c, divisibility of (M+s)−(M+t) by p forces s=t. Then u=p−s is unique too. All payments therefore use one set F of distinct primes, whose product divides the product of the intervening endpoints. Their lost reciprocal mass is at most twice Σ_{p∈F}1/p. The surviving-tail aging cost remains ≤K/y.

For K≥1 set X=yK. The product budget gives Σ_{p∈F} log p≤K log(M+d). Hence the primes greater than X contribute at most K log(M+d)/(X log X), which is O(1/log X) by Chebyshev's bound log P(y)=O(y). The primes in (y,X] contribute at most log(log X/log y)+O(1/log y), by Mertens' prime reciprocal estimate. Thus uniformly for 1≤K<y,

D_M(c)−D_M(d) ≤ K/y + 2 log(1+log K/log y)+O(1/log y).

This is stronger than the earlier O(K/log y) drift: the common deep-tail remainder varies by o(1) for **K=y^{o(1)}**, and by only an absolute constant across the entire primorial-wheel center range. The bound does not force its base value to diverge. The finite prime inventory and payment are the formalization goal; the Mertens/Chebyshev upper bound is a written classical consequence.
