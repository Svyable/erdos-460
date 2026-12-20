# Erdős #460(iii) — a uniform screen beyond the square-root cutoff

This is a written unconditional argument using standard analytic theorems. It has not been checked in Lean. No novelty claim is made. The screen is weaker than the exact roughness condition.

**Claim.** There are absolute $c,c'>0$ such that for every fixed $0<\alpha\le1/2$, all sufficiently large integers $n$ and every integer $n^\alpha\le H\le\sqrt n$,
$$
\#\{H\le a<2H:P^-(n-a)>H^{1/2+c\alpha^2}\}
\ \ge\ c'\alpha^2\frac H{\log H}.
$$
Here $P^-$ is the least prime factor. This is an estimate at each endpoint, without averaging in $n$. For the exact problem an offset must pass every prime through $a$.

## Input theorems

* Use the lower linear sieve with well-factorable remainder as stated in [J. D. Lichtman, Definition 2.1 and Theorem 2.10, pp. 5 and 9](https://msp.org/ant/2025/19-1/ant-v19-n1-s.pdf#page=11), citing Friedlander and Iwaniec, *Opera de Cribro*, Theorem 12.20. At fixed accuracy $\epsilon>0$ the remainder is a sum of $O_\epsilon(1)$ sums over $d\mid P(z)=\prod_{p<z}p$ weighted by well-factorable sequences of level $D$. These are the modified weights $\widetilde\lambda^-$ in (2-4), so the factorization applies to the lower bound. Each summand is a Dirichlet convolution of two 1-bounded sequences supported up to $\sqrt D$, by taking the balanced factorization of the level. For local densities $g(d)=1/d$, the standard dimension-one product condition follows from Mertens' theorem.
* Use [Heath-Brown, Theorem 1](https://arxiv.org/abs/1601.04493). On a length $M$ interval where $|f^{(k)}|\asymp_k \lambda$, $k\ge3$, the exponential sum divided by $M$ is
$$
\ll_{k,\varepsilon}M^\varepsilon
\left(\lambda^{1/(k(k-1))}+M^{-1/(k(k-1))}
+(M^k\lambda)^{-2/(k^2(k-1))}\right).
$$
Translate the interval and conjugate if necessary.
* Use the [Erdős–Turán discrepancy inequality](https://mathworld.wolfram.com/Erdos-TuranDiscrepancyBound.html) with nonnegative weights. This follows from its unweighted version by repetition and approximation. Integrating the interval discrepancy bounds the weighted sum of $\{x\}-1/2$ with the same error.

## Bilinear cancellation

Write $K=\lceil6/\alpha+8\rceil$, $\eta=1/(100K^2)$ and $D=H^{1+\eta}$. Let $T$ be either $n-H$ or $n-2H$. For $1\le h\le H^{2\eta}$ and arbitrary coefficients $|u_m|,|v_l|\le1$ we prove
$$
\sum_{\substack{m,l\le\sqrt D\\(m,l)=1}}u_m v_l\,e(hT/(ml))
\ll_\alpha D H^{-3\eta},
\qquad e(t)=\exp(2\pi i t).
$$

Insert $1_{(m,l)=1}=\sum_{g\mid m,\ g\mid l}\mu(g)$. The portion $g>H^{0.01}$ costs $O(D H^{-0.01})$ by absolute values. For each smaller $g$ put $m=gb$, $l=gc_1$ and $W=\sqrt D/g$. Terms with either variable below $H^{0.39}$ cost $O(H^{0.39} W)$, at most $O(H^{-0.10}W^2)$. Divide the rest into dyadic rectangles of sides $M,N$ with $H^{0.38}\le M,N\le W$. Use full dyadic ranges $(M,2M]$, $(N,2N]$, absorbing truncations into the coefficients.

Cauchy–Schwarz in $b$ removes its coefficient. Expanding the square, the diagonal contributes $O(M^2N)$ to the squared bound. Each off-diagonal pair $c_1,c_2$ gives an unweighted sum over $M<b\le2M$ with phase
$$
f(b)=\frac{hT}{g^2 b}(1/c_1-1/c_2).
$$
Put $F=hT|1/c_1-1/c_2|/(g^2 M)$. As $T\ge H^2/2$ for large $H$, we have
$$
F\gg \frac{H^2}{g^2 M N^2}\ge\frac{H^2}{D^{3/2}},
\qquad F\le H^{1/\alpha+0.01}.
$$
In particular $F\ge H^{0.47}$ for sufficiently large $H$. Write $r=\log F/\log M$ and choose $k=\max(3,\lceil2r\rceil)$. Then $k\le K$ and $k/4\le r\le k/2$, using $M\le H^{0.51}$. We have $|f^{(k)}|\asymp_k F M^{-k}$. Heath-Brown's estimate with $\varepsilon=1/(6K^2)$ bounds the normalized sum by $O_\alpha(M^{-1/(3K^2)})$, hence by $O_\alpha(H^{-1/(8K^2)})$.

Cauchy–Schwarz now bounds each rectangle sum by
$$
\ll_\alpha MN\left(N^{-1/2}+H^{-1/(16K^2)}\right).
$$
Summing dyadic pieces and then using $\sum_g W^2\ll D$ proves the stated bound with room to spare.

## Distribution and the lower sieve

Take $\mathcal A=(n-2H,n-H]\cap\mathbb Z$. Its divisor-count remainder is exactly
$$
r_{\mathcal A}(d)=\{(n-2H)/d\}-\{(n-H)/d\}.
$$
For any well-factorable $\lambda$ of level $D$, open the balanced convolution $d=ml$. The condition $d\mid P(z)$ is $m\mid P(z)$, $l\mid P(z)$ and $(m,l)=1$. Absorb the first two conditions into the coefficients. Split each coefficient sequence into a bounded linear combination of nonnegative 1-bounded sequences by separating real and imaginary parts and signs. For each pair of nonnegative sequences apply Erdős–Turán to $T/(ml)$ with the product weights restricted to $(m,l)=1$, and with frequency cutoff $\lfloor H^{2\eta}\rfloor$. The total weight is at most $D$. Bilinear cancellation gives
$$
\left|\sum_{d\mid P(z)}\lambda(d) r_{\mathcal A}(d)\right|
\ll_\alpha D H^{-2\eta}+D H^{-3\eta}\log H
\ll_\alpha H^{1-\eta}.
$$

Set $z=H^{1/2+\eta/4}$. Then $s=\log D/\log z=2+\eta/(1+\eta/2)$, so the lower sieve function $f(s)=2e^\gamma\log(s-1)/s$ is $\gg\eta$. Fix the sieve accuracy sufficiently small in terms of $\eta$ that its main-term error costs at most $f(s)/2$. The sum of the fixed number of remainders is $O_\alpha(H^{1-\eta})$. Mertens' theorem now gives $\gg\eta H/\log H$ offsets with $P^-(n-a)\ge z$. Since $K\le11/\alpha$, any fixed $0<c<1/(400\cdot11^2)$ gives the strict inequality in the claim.

The theorem crosses the square-root sieve cutoff by using the common endpoint in the reciprocal phases. For the residual, [the upper estimate](BOTH-SIDES.md) in Section 4 bounds each dyadic prime band above $\sqrt H$ by $O(\alpha^{-2}H/\log^2 H)$ using $U/\log H\le1/\alpha$. Thus primes above $H^{1-c_1\alpha^4}$ cost at most half the lower bound for small absolute $c_1$ and sufficiently large $n$ depending on $\alpha$. At least half the guaranteed count therefore consists of genuine rough offsets or offsets with least prime strictly between $H^{1/2+c\alpha^2}$ and $H^{1-c_1\alpha^4}$. This middle range remains uncontrolled. The bound depends on $\alpha$, and its direct harmonic contributions do not prove divergence even for the screen with cutoff $\sqrt a$.
