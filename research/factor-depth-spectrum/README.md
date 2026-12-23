# Fixed factor-depth spectrum for rough mass in Erdős 460

**Written analytic theorem and numerical sanity checks.** Not Lean-certified;
no claim to solve (i)/(iii) or of priority. This refines the averaged picture,
not the all-endpoint target.

For \(m>1\), let \(P^-(m)\) be the least prime factor and \(\Omega(m)\) the number
of prime factors counted with multiplicity. For fixed \(k\ge1\), let
\[
R_k(n)=\sum_{\substack{1\le a<n\\\Omega(n-a)=k\\P^-(n-a)>a}}\frac1a.
\]
Exclude translate 1. Write \(E_1(u)=\int_u^\infty e^{-t}\,dt/t\).

## Theorem (written)

For every fixed \(k\ge1\),
\[
\lim_{X\to\infty}X^{-1}\sum_{2\le n\le X}R_k(n)=c_k,\qquad
c_k=\frac1{(k-1)!}\int_0^\infty e^{-u}E_1(u)^{k-1}\,du.
\]
Here \(c_1=1\), \(c_2=\log 2\), \(c_k\) decreases strictly to \(e^{-\gamma}\).
These are **iterated limits**, first \(X\to\infty\) for fixed \(k\).
No uniform-in-depth asymptotic is asserted. For every fixed \(K\),
\(\sum_{k\le K}R_k(n)\) cannot tend to infinity pointwise, since its mean
converges to the finite constant \(\sum_{k\le K}c_k\).

## 1. Exact finite reindex

With \(H_j=\sum_{1\le a\le j}1/a\), the bijection \(m=n-a\) gives
\[
\sum_{n=2}^X R_k(n)=\sum_{\substack{2\le m<X\\\Omega(m)=k}}
 H_{\min(P^-(m)-1,X-m)}.
\]
Replacing the harmonic term by \(\log P^-(m)\) costs \(o_k(X)\).
Indeed \(H_{p-1}=\log p+O(1)\) and the count of integers of fixed positive
depth is \(o(X)\) (also shown in §2). For \(k\ge2\), only boundary values
\(m>X-\sqrt X\) can have \(P^-(m)>X-m+1\), contributing loss
\(O(\sqrt X\log X)\). For \(k=1\), split at \(m=(1-\eta)X\):
loss on primes below the split is \(O_\eta(\pi(X))=o_\eta(X)\);
on the last \(\eta X\) integers, bounding even by all integers and summing
\(1+\log(X/(X-m))\) gives \(O(\eta X(1+\log(1/\eta))+\log X)\).
Let \(\eta\downarrow0\).

## 2. Uniform small-factor tail for fixed k

Chebyshev \(\sum_{p\le Y}\log p=O(Y)\) implies by partial summation
\(\sum_{p\le Y}(\log p)/p=O(\log Y)\) for \(Y\ge2\).

For \(k\ge2\), write \(m=p_1\cdots p_k\) with \(p_1\le\cdots\le p_k\).
If \(m>\sqrt X\), \(p_k>X^{1/(2k)}\). Given the first \(k-1\) factors
of product \(q\), the sum of the weights \(\log p_1\) over possible largest
primes is bounded by
\[
\frac{2k\log p_1}{\log X}\sum_{p\le X/q}\log p
  \ll_k\frac{X\log p_1}{q\log X}.
\]
Ignoring ordering of intermediate primes gives an upper bound. The
normalized weight of \(m\) with \(p_1\le X^\varepsilon\) is at most \(o(1)\)
(from \(m\le\sqrt X\)) plus
\[
\frac{O_k(1)}{\log X}\sum_{p\le X^\varepsilon}\frac{\log p}{p}
  \left(\sum_{p\le r\le X\atop r\ \mathrm{prime}}\frac1r\right)^{k-2}.
\]
Put \(B_j=(X^{2^{-j-1}},X^{2^{-j}}]\) for \(j\ge0\). Each nonempty
band has upper logarithm at least \(\log2\), and
\(\sum_{p\in B_j}(\log p)/p\ll 2^{-j}\log X\);
dividing by half the upper logarithm gives \(\sum_{p\in B_j}1/p\ll1\).
For \(p\in B_j\), the reciprocal tail is \(O(j+1)\).
The normalized small-factor weight is thus bounded by
\[
o(1)+O_k(1)\sum_{j\ge\max(0,\lfloor\log_2(1/\varepsilon)\rfloor-1)}
  2^{-j}(j+1)^{k-2},
\]
which tends to zero as first \(X\to\infty\) and then
\(\varepsilon\downarrow0\), with \(k\) fixed.
The same largest-prime argument for unweighted counts gives
\(O_k(X(\log\log X)^{k-1}/\log X)+O(\sqrt X)=o(X)\), using the
classical reciprocal-prime bound. This also justifies §1.

## 3. Limiting simplex integral

First restrict to all \(p_i\ge X^\varepsilon\). Repeated factors contribute
\(o_\varepsilon(X)\) by the bound
\(X\sum_{j\ge X^\varepsilon}j^{-2}=O(X^{1-\varepsilon})\) on the count
of integers divisible by such a square, and weight at most \(\log X\).
Thus count ordered tuples and divide by \(k!\).

Given the first \(k-1\) factors, put \(q=\prod_{i<k}p_i\),
\(t_i=\log p_i/\log X\), \(u=1-\sum_{i<k}t_i\). The final prime is
at most \(X/q=X^u\), and at least \(X^\varepsilon\).
For \(u\ge\varepsilon+\eta\) (fixed \(\eta>0\)), PNT uniformly gives
\[
\sum_{X^\varepsilon\le p_k\le X^u}\min_i\log p_i
 = \frac{X}{q}\frac{\min(t_1,\ldots,t_{k-1},u)}u+o(X/q).
\]
Indeed discard \(p_k<X^u e^{-\sqrt{\log X}}\) at cost at most
\(X^u e^{-\sqrt{\log X}}\log X=o(X/q)\). Above that cutoff the
replacement of \(\log p_k\) by \(u\log X\) costs
\(O(\sqrt{\log X}\,\pi(X^u))=o(X/q)\). The lower cutoff at \(X^\varepsilon\)
also costs \(o(X/q)\) uniformly away from \(u=\varepsilon\).

PNT partial summation gives weak convergence of
\(\sum_{X^\varepsilon\le p\le X}p^{-1}\delta_{\log p/\log X}\) on
\([\varepsilon,1]\) to \(dt/t\). The product measures have bounded mass
and converge on bounded continuous functions and domains with null
boundaries. The conditional-prime weight in the boundary strip
\(\varepsilon\le u<\varepsilon+\eta\) is \(O_\varepsilon(X/q)\)
by the PNT upper bound; the limiting product measure there is
\(O_{\varepsilon,k}(\eta)\) for \(k\ge2\). Let \(X\to\infty\), then
\(\eta\downarrow0\), then use §2 to send \(\varepsilon\downarrow0\).
The limit is
\[
c_k=\frac1{k!}\int_{\substack{t_i>0,\ i<k\\ t_k=1-\sum_{i<k}t_i>0}}
                   \frac{\min_i t_i}{\prod_{i=1}^k t_i}
                   \,dt_1\cdots dt_{k-1}.
\]
For \(k=1\), PNT directly gives \(c_1=1\).

## 4. The depth constants

Split the simplex into \(k\) equal regions according to its least coordinate
(ties are null). On minimum-\(t_1\) region, set \(y_i=t_i/t_1\) for
\(2\le i\le k\). Then \(y_i\ge1\), \(t_1=(1+\sum y_i)^{-1}\); the
Jacobian is \((1+\sum y_i)^{-k}\). Permuting the omitted simplex coordinate
has unit absolute Jacobian. Hence
\[
c_k=\frac1{(k-1)!}\int_{[1,\infty)^{k-1}}
\frac{dy_2\cdots dy_k}{(1+\sum y_i)\prod y_i}.
\]
Insert \((1+\sum y_i)^{-1}=\int_0^\infty e^{-u(1+\sum y_i)}du\).
Tonelli gives the stated \(E_1\) expression. For \(k=2\) the ratio integral
is \(\int_1^\infty dy/[y(1+y)]=\log2\).

Put \(s=E_1(u)\), a strictly decreasing bijection from \((0,\infty)\)
onto itself with inverse \(u(s)\). Since \(ds/du=-e^{-u}/u\),
\[
c_k=\frac1{(k-1)!}\int_0^\infty u(s)s^{k-1}ds
    =\mathbb E[g(G_k)],\quad g(s)=u(s)e^s,
\]
where \(G_k\) is the sum of \(k\) independent unit exponential variables.
Now \(g'(s)=e^s u(s)(1-e^{u(s)})<0\). The classical expansion
\(E_1(u)=-\gamma-\log u+O(u)\) as \(u\downarrow0\) gives
\(g(s)\downarrow e^{-\gamma}\) as \(s\to\infty\).
Couple \(G_k\uparrow\infty\) almost surely. Then \(g(G_k)\) decreases
strictly and is dominated by the integrable \(g(G_1)\), of expectation
\(c_1=1\). Dominated convergence proves the strict inequalities and limit.

## 5. Consequence for the same-endpoint supply search

Each fixed positive depth has a nonvanishing limiting *mean*, but no fixed
finite depth collection can supply pointwise divergence. A proof must reach
growing depth, or sum sufficiently many depths **at the same endpoint**.
The limiting depth constant does not permit interchanging the two limits
or assuming that low individual endpoints obey a mean law. The certified
Mangoldt mirror and global normalization preserve the exact mass; the
all-endpoint supply remains the decisive gap.

At \(X=2{,}000{,}000\) the first eight computed finite means are
\(0.993952,0.674250,0.436696,0.261717,0.146118,0.076778,0.038685,0.018950\).
Numerical quadrature of the limiting integral gives approximately
\(1,0.693147,0.614279,0.584977,0.572460,0.566743,0.564036,0.562728\).
The slow approach at higher depths is expected: fix depth before taking
the limit.

Classical inputs: PNT, Chebyshev, partial summation, Tonelli, dominated
convergence, exponential integral expansion
([NIST DLMF §6.6](https://dlmf.nist.gov/6.6)).
Prior #460 rough mean and density-one lower bound: [working paper](https://www.ulam.ai/research/erdos-460-v2.pdf).
No claim of priority or unrestricted closure.
