# A power saving for every fixed low level of the rough sum

Written proof for Erdős #460(iii). The finite, unweighted covariance estimate is developed in [LocalSieve.lean](LocalSieve.lean). The harmonic weights, sieve construction, asymptotics and consequences below are written mathematics. This gives an exceptional-set bound and leaves pointwise divergence open.

## Statement

Use natural logarithms and put $c_0=e^{-\gamma}$. Write $R(n)$ for the sum of $1/a$ over $1\le a<n$ with $P^-(n-a)>a$, taking $P^-(1)=\infty$. For every fixed $C\ge0$ there is $\delta(C)>0$ such that, uniformly for all integers $X\ge H\ge2$,

$$
\#\{X\le n<X+H:R(n)\le C\}\ll_C H^{1-\delta(C)}.
$$

One can take $\delta(C)=c\exp(-C/c_0)$ for some absolute $c>0$. The estimate also holds for either full greedy sum by inclusion. Thus the reciprocal sum of exceptional endpoints at each fixed level is finite, even with a small positive power of the endpoint inserted. This still allows an infinite sparse sequence.

The stronger estimate behind this result is local. Put $J=\lfloor(\log_2 H)/120\rfloor$. For $2\le m\le J$, let $A=2^m$ and let $R_{m,J}$ restrict $R$ to $A\le a<2^{J+1}$. For some absolute $C_1$,

$$
\frac1H\#\left\{X\le n<X+H:
\left|R_{m,J}(n)-c_0\log(J/m)\right|>C_1\right\}
\ll \frac{m^3}{2^m}. \tag{1}
$$

In particular the probability of a fixed low level drops by a power of the interval length. The constants are independent of its location. The same statement for $R(n)$ itself in (1) would require controlling the discarded parts. Only the lower deviation transfers directly to $R$.

### Relation to earlier work

Compare [Li's average-order theorem](https://arxiv.org/abs/2606.17955) and the [logarithmic shell argument](https://github.com/Svyable/erdos-460/pull/236). Estimating the second moment of the exact indicator by separately sieving one and two translates leaves a relative error in each shell. Here the lower and upper polynomials are constructed **before** taking a second moment. Their main terms can lose a bounded amount in aggregate. Their interval variances have no sieve approximation error. The arithmetic inputs outside the proof are standard [Mertens estimates](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/), in particular
$V(z)=\prod_{p\le z}(1-1/p)=c_0/\log z+O(1/\log^2 z)$.
For the error term see also [the quantitative form](https://trough.jackmccarthy.org/roadmap/pnt-plus/explicit-estimates/mertens-theorems/). No priority claim is made.

## 1. The signed covariance estimate

Fix $Y=2^j$ and $B=[Y,2Y)\cap\mathbb Z$. Put $w_a=1/a$ on $B$, $W=\sum w_a\le1$, and
$$
T_d(n)=\sum_{a\in B}w_a(1_{n\equiv a\bmod d}-1/d).
$$
Use the uniform expectation on the actual interval of $H$ endpoints. Put $g=(d,e)$ and $l=\operatorname{lcm}(d,e)$. The Chinese remainder theorem and a rounding error of at most one per residue class give
$$
\mathbb E(T_d T_e)=\frac1l\sum_{b\in B} w_b
\left(\sum_{a\in B,\ a\equiv b\bmod g}w_a-\frac Wg\right)+O(3W^2/H).
$$
Indeed a joint residue is possible precisely when the two targets agree modulo $g$. The joint count then has main term $H/l$. Subtract the two single-residue main terms with their coefficients and add back $H/(de)$. The signed rounding errors together cost at most $1+1/d+1/e$ per pair before normalization.

In every prefix of $B$ the discrepancy for one residue modulo $g$ is at most one. Summation by parts with decreasing $w_a$ bounds the absolute value of the parenthesis by $w_Y=1/Y$. For unit weights and an arbitrary starting offset, the same calculation gives the bound $Y(3Y+H/l)$ for the unnormalized sum in `row_covariance`.

Suppose $|\lambda_d|\le1$, supported on squarefree $d\le D$ composed of primes at most $2Y$. Therefore
$$
\mathbb E\left|\sum_d\lambda_d T_d\right|^2
\le \frac1Y\prod_{p\le2Y}(1+3/p)+\frac{3D^2}H
\ll \frac{j^3}{2^j}+\frac{D^2}H. \tag{2}
$$
The three nonempty choices of membership of a prime in the two support labels each contribute $1/p$ to the reciprocal least common multiple. Also $1+3/p\le(1-1/p)^{-3}$. This handles arbitrary signs.

## 2. Explicit polynomials with small total bias

For each $m\le j\le J$ take $k=1+\lfloor\log_2(J/j)\rfloor$. Sieve at $z=Y$ for the upper bound and $z=2Y$ for the lower. Partition primes up to $z$ into nonempty blocks
$$
z^{2^{-i-1}}<p\le z^{2^{-i}},\qquad i=0,1,\ldots .
$$
Each block has sum of reciprocals bounded by an absolute constant $B_0$ and product of $1-1/p$ bounded below by an absolute $v_0>0$, by Mertens. Let $x_p$ be zero or one, and let $E_{i,r}$ denote the elementary symmetric polynomial of degree $r$ in block $i$. Define
$$
t_i=2(k+i),\quad U_i=\sum_{r=0}^{t_i}(-1)^r E_{i,r},
\quad F_i=E_{i,t_i+1},\quad
U=\prod_i U_i,\qquad L=U-\sum_i F_i\prod_{h\ne i}U_h .
$$
Writing $I_i=\prod_{p\text{ in block }i}(1-x_p)$, Bonferroni gives $0\le I_i\le U_i$ and $U_i-I_i\le F_i$. Telescoping the product gives $L\le\prod I_i\le U$. All coefficients are $0,1,-1$ since each monomial in a correction has exactly one block exceeding its cap. In either expansion every divisor label satisfies
$$
d\le z^{\sum_{i\ge0}(2k+2i+1)2^{-i}}=z^{4k+6}\le H^{1/4}.
$$
Indeed $jk\le2J$ and $(j+1)(4k+6)\le28J$.

Evaluate on independent Bernoulli variables with means $1/p$ just to compute polynomial means $\sum_d\lambda_d/d$. Let $v_i=\mathbb E I_i$. Independence across blocks and
$$
\sum_i\frac{\mathbb E F_i}{v_i}\le
\frac1{v_0}\sum_{i\ge0}\frac{B_0^{2(k+i)+1}}{(2(k+i)+1)!}
\ll 2^{-k}
$$
show that $\mathbb E U\le V(z)\exp(O(2^{-k}))$ and
$\mathbb E(U-L)\ll V(z)2^{-k}$. Thus each polynomial has mean $V(z)(1+O(2^{-k}))$. The Bernoulli calculation is an identity for the coefficients. There is no independence assumption on the endpoints.

## 3. Sum the inequalities at the same endpoint

At offset $a$ substitute $x_p=1_{p\mid n-a}$. Since $Y\le a<2Y$, the lower polynomial at $2Y$ and the upper one at $Y$ bracket the exact indicator. After weighting and summing, the deterministic center for either polynomial on band $j$ is
$$
W \sum_d\lambda_d/d
=\frac{c_0}{j}+O(j^{-2}+2^{-k}/j),
$$
since $W=\log 2+O(1/Y)$. The last error sums to $O(1)$ since $2^{-k}\le j/J$. The sum of the centers is $c_0\log(J/m)+O(1)$.

For either sign, the difference from the polynomial center is exactly the sum of the corresponding $\sum_d\lambda_d T_d$. By (2), the triangle inequality in $L^2$ bounds its norm by
$$
\ll\sum_{j=m}^J(j^{3/2}2^{-j/2}+H^{-1/4})
\ll m^{3/2}2^{-m/2}.
$$
Chebyshev at threshold one for both polynomials proves (1). Now put $\theta=\exp(-(C+C_1+2)/c_0)$ and $m=\lfloor\theta J\rfloor$. For $H$ sufficiently large depending on $C$, the central value minus $C_1$ exceeds $C$. Since $R\ge R_{m,J}$, (1) gives the claimed bound, absorbing logarithms with $\delta(C)=\theta/240$. The finitely many smaller lengths are covered by the implied constant. Summing on dyadic intervals yields
$\sum_{n:R(n)\le C} n^{-1+\varepsilon}<\infty$ for $0\le\varepsilon<\delta(C)$.

**Remaining obstruction.** A set as sparse as the powers of two obeys an interval bound of this strength and is infinite. A proof of pointwise divergence must still use an additional property of the actual low endpoints.

