# Erdős #460(iii) — removing near-offset least blockers pointwise

Written proof using published exponential-sum bounds. No Lean or novelty claim. This estimate concerns actual excluded offsets at each individual endpoint.

Put $U=\log n$ and $V=\log U$. For each $1\le a<n$ with $n-a>1$, write $p(a)=P^-(n-a)$ for the least prime factor.

**Theorem.** For sufficiently large $n$, suppose $U^{2/3}V\le W_0\le U/2$ and $0\le B\le W_0/4$. Then
$$
\sum_{\substack{e^{W_0}\le a<n,\ n-a>1\\
a e^{-B}\le p(a)\le a}}\frac1a
\ll \frac{(1+B)U^2}{W_0^3}+\frac1U.
$$
The constant is absolute. In particular, with $W_0=U^{2/3}V$ and $B=V^2$ the cost is $O(1/V)=o(1)$. This removes a multiplicative factor larger than every fixed power of $\log n$ across a region of length $\tfrac13\log\log n-O(\log\log\log n)$ in the coordinate $\log\log a$. With $W_0=U^{2/3+\epsilon}$, $B=U^{2\epsilon}$ and fixed $0<\epsilon<1/3$, the cost is $O(U^{-\epsilon})$.

The argument uses an integer exponential-sum estimate from Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [*Singmaster's conjecture in the interior of Pascal's triangle*](https://doi.org/10.1093/qmath/haac006), [Lemma 4.1 of the authors' version](https://www.utupub.fi/server/api/core/bitstreams/48ecdd6a-232d-42a0-9d4f-d2b3348ec617/content#page=21). The passage to primes below retains an exponential saving, since the divisor level in the quotient sieve grows faster than powers of the logarithm.

## 1. Reciprocal phases over integers

Take
$$
e^{W_0/2}\le X\le 2n^{2/3},\qquad W=\log X,\qquad R=W^3/U^2.
$$
In particular $R\ge V^3/8$, so $\log U=o(R)$ uniformly, and $R\le W$. Let $X^{0.24}\le Y\le X$ and $X^{0.30}\le F=|A|/Y\le e^{2U}$. For any interval $I\subset[Y,2Y]$,
$$
\left|\sum_{m\in I} e(A/m)\right|\ll Y\exp(-2^{-28}R),
\qquad e(t)=\exp(2\pi i t).
$$

If $F\ge Y^4$, apply the cited Lemma 4.1 with derivative parameter $2$. For $f(t)=A/t$, $t^j|f^{(j)}(t)|/j!=|A|/t\in[F/2,F]$ for every $j\ge1$. Its further hypothesis $(\log 2)(\log F)^2/(\log Y)^3<10^{-3}$ holds uniformly for large $n$ since the left side is $O(1/R)$. Its exponent $2^{-18}(\log Y)^3/(\log F)^2$ is at least $2^{-28}R$.

If $F<Y^4$, let $J$ be the number of terms. The bound is trivial for $J<Y X^{-0.01}$. Otherwise $J\ge X^{0.23}$, and on a length $J$ interval representing the same integer sum one has $|f^{(6)}|\asymp\lambda=FY^{-6}$. Here $\lambda\le X^{-0.48}$ and $J^6\lambda\ge X^{0.24}$. [Heath-Brown's derivative estimate, Theorem 1](https://arxiv.org/abs/1601.04493) bounds the normalized sum by
$$
\ll J^{0.0001}\left(\lambda^{1/30}+J^{-1/30}+(J^6\lambda)^{-1/90}\right)
\ll X^{-0.002}.
$$
This suffices since $R\le W$.

## 2. Reciprocal phases with von Mangoldt weight

Put $Z=\exp(2^{-50}R)$. For integers $1\le d\le Z^2$, $1\le h\le Z^{16}$ let $T=hn/d$. Uniformly,
$$
\sum_{X\le m<2X}\Lambda(m)e(T/m)
\ll X\exp(-2^{-31}R).
$$
Note $X^{0.45}\le T/X\le e^{1.5U}$ for sufficiently large $n$ by the range of $X$.

For clarity, write $L=X^{1/4}$ and split sequences at $L$ by subscripts. Use the exact Vaughan identity
$$
\Lambda=\Lambda_{\le L}+\mu_{\le L}*\log
 -\mu_{\le L}*\Lambda_{\le L}*1
 +\mu_{>L}*(\Lambda_{>L}*1).
$$
Here $*$ denotes Dirichlet convolution and $1$ the constant sequence. The identity follows from $\Lambda*1=\log$ and $\mu*1$ being the convolution identity.

The first term is absent. In the next two terms fix the short factor $b\le X^{1/2}$, with coefficient bounded by $O(\log X)$ since $\sum_{t\mid b}\Lambda(t)=\log b$. Section 1 applies to the other factor with $Y=X/b$ and $F=T/X$; partial summation removes a logarithm where present. These terms cost $O(X(\log X)^3\exp(-2^{-28}R))$.

In the last term split both factors into dyadic intervals $b\asymp M$, $l\asymp N$, meaning $[M,2M)$ and $[N,2N)$. They satisfy $M,N\ge X^{0.24}$, $M,N\le X$ and $X/4\le MN\le2X$ whenever the block is nonempty. Both coefficients are $O(\log X)$. Apply Cauchy–Schwarz in $b$ and expand the square. For $|l-l'|<NX^{-0.1}$ there are $O(N^2 X^{-0.1})$ pairs including the diagonal, and the inner sum is $O(M)$. All other pairs have an interval of allowed $b$ in $[M,2M]$, with phase $T(1/l-1/l')/b$. Here
$$
F=\frac{T|1/l-1/l'|}{M}
\gg\frac TX X^{-0.1}\ge X^{0.35},
\qquad F\ll T/X.
$$
Thus Section 1 applies for sufficiently large $X$. The squared bound per block is
$$
\ll M^2N^2(\log X)^4\big(X^{-0.1}+\exp(-2^{-28}R)\big).
$$
Summing the square-root bounds over $O((\log X)^2)$ blocks proves the claim because $\log U=o(R)$.

## 3. Sieve the quotient

For any integer $k$, the divisibility $d\mid\lfloor n/m\rfloor-k$ is equivalent to $\{n/(dm)\}\in[r/d,(r+1)/d)$, where $r=k\bmod d$. Write $A_X=\sum_{X\le m<2X}\Lambda(m)\ll X$ by Chebyshev. The [Erdős–Turán inequality](https://mathworld.wolfram.com/Erdos-TuranDiscrepancyBound.html), with nonnegative weights $\Lambda(m)$ and cutoff $\lfloor Z^{16}\rfloor$, now gives
$$
\sum_{\substack{X\le m<2X\\d\mid\lfloor n/m\rfloor-k}}\Lambda(m)
=A_X/d+O(X Z^{-16})\qquad(d\le Z^2).
$$
Indeed the sum over frequencies is $O(X\exp(-2^{-31}R)\log(2Z))$. The weighted inequality follows from the unweighted one by repetition and approximation.

Here is a direct upper sieve. Put
$$
G=\sum_{t\le Z}\frac{\mu^2(t)}{\varphi(t)},\qquad
y_t=\frac{\mu(t)}{G\varphi(t)},\qquad
\lambda_b=b\sum_{t\le Z,\ b\mid t}\mu(t/b)y_t.
$$
Then $G\ge\sum_{m\le Z}1/m\ge\log Z$, by grouping the harmonic sum by the squarefree kernel $\prod_{p\mid m}p$. The full sum of reciprocals with a given kernel $t$ equals $1/\varphi(t)$. We have $\lambda_1=1$, $|\lambda_b|\le b$, and $\sum_{b\le Z,\ t\mid b}\lambda_b/b=y_t$ by Möbius inversion. Expanding the greatest common divisor as a sum of totients gives
$$
\sum_{b,b'\le Z}\frac{\lambda_b\lambda_{b'}}{\operatorname{lcm}(b,b')}
=\sum_{t\le Z}\varphi(t)y_t^2=1/G.
$$

For $q_m=\lfloor n/m\rfloor-k$, the square $(\sum_{b\le Z,\ b\mid q_m}\lambda_b)^2$ equals one whenever $q_m$ is positive and has no prime divisor at most $Z$. Sum this majorant against $\Lambda(m)$ and apply the divisibility estimate to $d=\operatorname{lcm}(b,b')$. The weighted count is at most
$$
A_X/G+O(X Z^{-16}Z^4)\ll X/R.
$$
Every prime $m\in[X,2X)$ contributes at least $W$ in weight. Hence at most $O(X U^2/W^4)$ primes $m$ in that range have such a quotient. The estimate is uniform in $k$.

## 4. Count the actual least blockers

Take a band $H\le a<2H$ with $e^{W_0}\le H\le n^{2/3}$. For a blocked offset with $p=p(a)\in[X,2X)$ and $\sqrt H\le X\le2H$, put $k=\lfloor a/p\rfloor$. Then
$$
1\le k\le 2H/X,\qquad n-a=p(\lfloor n/p\rfloor-k).
$$
The quotient avoids all prime factors at most $Z$, since its factors are at least $p\ge X>Z$. Each pair $(p,k)$ specifies at most one $a$. Summing Section 3 over $k$ bounds the number of these offsets by
$$
\ll H U^2/(\log H)^4.
$$

For $p\ge a e^{-B}$, the range $[He^{-B},2H)$ takes $O(1+B)$ such dyadic prime blocks, starting at $He^{-B}\ge\sqrt H$. Multiply by $1/H$, then sum over $H=e^{W_0}2^j$ up to $n^{2/3}$. The result is $O((1+B)U^2/W_0^3)$. For offsets above $n^{2/3}$, the bound $B\le U/8$ ensures $p>\sqrt n$, so $n-a=p$ is prime and $p\le a$ implies $a\ge n/2$. This last cost is $O(1/U)$ by Chebyshev.

The estimate eliminates the final portion of the blocking range. It gives no lower bound for offsets that survive the smaller primes, which is still required to prove divergence.

## 5. The other side of the cutoff

Suppose also $B\le 2^{-60}W_0^3/U^2$. Then the same bound holds with $a<p(a)\le a e^B$ in place of $a e^{-B}\le p(a)\le a$. Thus the estimate can capture both genuine surviving offsets and excluded offsets. The two choices of $B$ in the introduction satisfy the extra bound for sufficiently large $n$.

First consider $a\le\sqrt n$. In an offset band $[H,2H)$, take $p=p(a)>a$ in a dyadic prime interval $[X,2X)$ starting at $X\ge H$ with $X\le2He^B$. The range of Section 1 holds since $B\le U/8$. Now $a=n\bmod p$, so $k=0$ and $\{n/p\}<\Delta=\min(1,2H/X)$. Restrict the sieve in Section 3 to $\{n/m\}<\Delta$. This restriction together with $d\mid\lfloor n/m\rfloor$ is exactly $\{n/(dm)\}\in[0,\Delta/d)$. The discrepancy estimate is uniform in the endpoints. The weighted majorant now sums to at most
$$
\Delta A_X/G+O(X Z^{-12})\ll H/R.
$$
Indeed $X/H\le2e^B$, $R\ge W_0^3/U^2$ and $Z=\exp(2^{-50}R)$. Dividing by $W$ counts the primes, each of which specifies just one offset. Summation works as in Section 4.

If $a>\sqrt n$, then $p>a$ implies $p=n-a$. The condition $p\le ae^B$ implies $a\ge n/(1+e^B)$. There are only $O(1+B)$ dyadic offset bands from there to $n$, each with $\log H\gg U$. Each contributes $O(1/U)$ to the weight. Indeed every interval of length $H$ contains $O(H/\log H)$ primes by the same upper square of Section 3 with cutoff $H^{1/8}$ and ordinary interval divisor counts $H/d+O(1)$. Its error is $O(H^{1/2})$ and the primes at or below the cutoff can be added separately. This proves the assertion.

For example, on $a\ge\exp(U^{2/3}V)$ the three thresholds $a e^{-V^2}$, $a$ and $a e^{V^2}$ give reciprocal sums differing by $o(1)$ uniformly as $n\to\infty$. The omitted translate $n-a=1$ passes every finite threshold. This comparison does not give the absolute size of any of the three sums.

## 6. A uniform two-sided estimate for the full sum

Let $t_a=\log a/\log n$, let $0<\kappa\le2^{-70}$, and put $z_\pm(a)=a^{1\pm\kappa t_a^6}$. Include $n-a=1$ by the convention $P^-(1)=+\infty$. Write
$$
R(n)=\sum_{\substack{1\le a<n\\P^-(n-a)>a}}1/a,\qquad
R_+(n)=\sum_{\substack{1\le a<n\\P^-(n-a)>z_+(a)}}1/a,
$$
and let $R_-(n)$ use $P^-(n-a)>z_-(a)$ while also excluding offsets $a$ that are primes dividing $n$. Then uniformly for all sufficiently large $n$,
$$
0\le R(n)-R_+(n)\le R_-(n)-R_+(n)\ll \kappa+V^{-2}.
$$
In particular both modified sums have the same divergence verdict as the original. For $\kappa=V^{-1}$ once sufficiently small the error tends to zero. The estimate controls the width of the comparison, and does not force any of the three sums to diverge.

**Proof.** A prime offset dividing $n$ cannot survive the original screen. Apart from the diagonal $p(a)=a$, which this correction excludes, it suffices to charge every offset with
$$
0<|\log(p(a)/a)|\le\kappa (\log a)^7/U^6.
$$
Use dyadic offset bands $[H,2H)$, write $w=\log H$, and set $B_H=\kappa (\log(2H))^7/U^6$.

For $2\le H<\exp(U^{2/3}V)$ we have $B_H=o(1)$. Each such offset gives an integer $1\le j=|p(a)-a|\le 4H B_H$, and $p(a)\mid n+j$ or $p(a)\mid n-j$ according to the sign. For each $j$ and sign the product of the distinct primes divides the corresponding positive integer. As $p(a)\ge H/2$, there are $O(U/w)$ possibilities, each specifying $a$ uniquely. This also holds at $H=2$ by $p(a)\ge2$. Thus the reciprocal cost on the band is $O(B_H U/w)$. There is no rounding loss in counting positive $j\le4H B_H$. Summing over these bands costs
$$
\ll \kappa U^{-5}(U^{2/3}V)^7
=\kappa U^{-1/3}V^7=o(\kappa).
$$
Offset 1 does not change.

For $\exp(U^{2/3}V)\le H\le n^{2/3}$, use Section 4 for $p(a)<a$ and Section 5 for $p(a)>a$ with $a\le\sqrt n$. Their per-band arguments apply directly with $B_H\le2^{-60}w^3/U^2$, since $\log(2H)\le2w$, $w\le U$ and $\kappa\le2^{-70}$. The combined cost on the band is $O((1+B_H)U^2/w^4)$. Summing gives
$$
\ll U^2(U^{2/3}V)^{-3}
 +\kappa U^{-4}\sum_{w\le U,\ w\in(\log2)\mathbb N} w^3
\ll V^{-3}+\kappa .
$$
Finally the two large-offset arguments of Sections 4 and 5 apply with $B=\kappa U$ and give $O(1/U+\kappa)$ in total. This proves the bound.

The diagonal correction matters. At $n=\prod_{q\le D}q$ every prime $p\le D$ has $P^-(n-p)=p$, since no smaller prime divides $n-p$. If the lower cutoff admits these offsets, its excess grows at least as fast as $\sum_{p\le D}1/p$. The upper cutoff requires no correction.
