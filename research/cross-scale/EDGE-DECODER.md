# One short band determines the endpoint

Written argument for the rough-offset model of Erdős #460(iii). This does not settle pointwise divergence.

For an endpoint $n$ and offset $1\le a<n$, call $a$ blocked if $p=P^-(n-a)\le a$, with $P^-(1)=\infty$. Record the directed edge $(a,r)$ where $r=n\bmod p=a\bmod p$. Retain zero targets. Delete prime labels, all root marks and even the edges with $p>P$.

**Separation.** Fix $n\ne x$ above an interval $I$ of $H$ consecutive positive offsets. Put

$$d=|n-x|,\quad p=\min\{q\text{ prime}:q\nmid d\},\quad
r=n\bmod p,\quad M=d(x-r).$$

Suppose $P\ge p$ and $\min I\ge p$. Let $j(m)$ be the least length for which every interval of that many consecutive integers contains an integer coprime to $m$. If $H\ge p\,j(M)$, some retained edge $(a,r)$ satisfies

$$\gcd(x-a,x-r)=1.$$

Indeed, $p\nmid M$ since $x-r\equiv x-n\ne0\pmod p$. The offsets $a=r+kp$ in $I$ correspond to at least $\lfloor H/p\rfloor$ consecutive $k$. For $b\equiv(x-r)p^{-1}\pmod M$, the condition $\gcd(k-b,M)=1$ is equivalent to $\gcd(x-a,M)=1$. Choose such a $k$. If $M=1$, every $k$ works. Now $p\mid n-a$, and any smaller prime dividing $n-a$ divides $d$, hence $x-a$, a contradiction. Thus $p$ is the actual least blocker, and $x-r\mid M$ proves separation.

**Decoding.** Accept a candidate $x>\max I$ iff $\gcd(x-a,x-r)>1$ for every retained pair. The true endpoint passes since its blocker divides both arguments. Each false candidate fails on at least $\lfloor H/(p j(M))\rfloor$ edges by partition into disjoint subintervals. This test uses neither prime labels nor an assumption about the number of surviving offsets.

**Bounds.** For $n,x\le N$, we have $M\le N^2$. Chebyshev's bound on $\vartheta$ gives $p\ll\log(2N)$ because every smaller prime divides $d$. Iwaniec's [On the problem of Jacobsthal](https://doi.org/10.1515/dema-1978-0121) gives $j(M)\ll\log^2(2M)$. Thus $P=C\log(2N)$ and $H=C'\log^3(2N)$ suffice, with $\min I\ge P$ and sufficiently large absolute constants.

There is an elementary weaker bound. For $t=\omega(M)$, consider
$$F(k)=\prod_{q\mid M,\ q\ \mathrm{prime}}(1-\exp(2\pi i k/q)).$$
This is a sum of at most $2^t$ exponential sequences. After equal frequencies are combined, a run of $2^t$ zeros would force every coefficient to vanish by the Vandermonde determinant. But $F(1)\ne0$. Hence $j(M)\le2^t$, the classical Kanold bound, also implied by the covering theorem of Crittenden and Vanden Eynden. Applying the bound to $d$ starting at $2$ gives $p\le 1+2^{\omega(d)}$ by taking a prime factor of the resulting coprime integer. Since $(t+1)!\le M\le N^2$, these estimates suffice for windows of length $N^{o(1)}$ without an analytic sieve. See also [McMullen, §9, Theorems 9.1–9.4](https://people.math.harvard.edu/~ctm/home/text/class/harvard/101/22/html/www/papers/spin/spin.pdf).

**Consequence for the proposed contradiction.** On a common endpoint domain, each qualifying band determines the endpoint by itself. Every other band's record is therefore a function of this one. If the domain has $D>1$ members, any two bands each attain $D$ words, but exactly $D$ pairs occur out of $D^2$ possible pairs. The independent-input premise fails. The statement covers the parent edges, not the binary roughness word or a record restricted to edges internal to the band. The entire decoder uses only already blocked offsets, so it provides no positive lower bound on the reciprocal weight of rough offsets.
