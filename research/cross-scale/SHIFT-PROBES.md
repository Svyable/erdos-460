# A binary shift-decoding criterion for Erdős #460(iii)

Written argument. The criterion below is equivalent to pointwise divergence. The required lower bound on the decoding score remains open. No claim of priority or Lean verification is made here.

For $1\le b<n$, call $b$ rough at $n$ if no prime $p\le b$ divides $n-b$. Write $R(n)$ for the sum of $1/b$ over rough offsets. Use natural logarithms.

## What the decoder sees

Let $Y=2^j$ with $j\ge2$ and $2Y\le n$. Write $S$ for the rough offsets in $[Y,2Y)$ and $s=|S|$. The fixed endpoint and its bitmap $S$ are public. A fresh hidden shift $h\in\{0,\ldots,Y-1\}$ selects the row $S+h$. A probe at a column $a\in[Y,3Y)$ returns the single bit $1_{a-h\in S}$. Columns are chosen before seeing the answers and may use the public bitmap.

Let $C_Y(n)$ be the minimum number of columns whose binary row words take at least $Y/2$ distinct values, or infinity if impossible. Equivalently, a deterministic decoder can identify a uniform hidden shift with success probability at least $1/2$. Indeed, each word permits at most one successful guess and one can choose a representative for each word. When $S$ is nonempty, all $Y$ full rows are distinct by their least occupied column.

Define
$$
B_Y(n)=\frac{\log Y}{C_Y(n)\log\log Y},
\qquad
B(n)=\sum_{j\ge2,\ 2^{j+1}\le n}B_{2^j}(n),
$$
using $1/\infty=0$.

**Theorem.** Uniformly in the endpoint, $1+R(n)\asymp1+B(n)$. In particular, $R(n)\to\infty$ if and only if $B(n)\to\infty$. The probes concern translated copies of the fixed bitmap. They do not substitute the moving cutoff at endpoint $n+h$.

## 1. Few survivors limit decoding

For any $L$ probes producing $D$ words, and any positive integer $k$,
$$
Ls\ge k\big(D-(L+1)^{k-1}\big).
$$
Each column has at most $s$ ones, since $h\mapsto a-h$ is injective. Each word with fewer than $k$ ones can be encoded by listing their positions and padding with zeros to length $k-1$. Count one representative per distinct remaining word.

Put $u=\log Y$ and $v=\log u$. For sufficiently large $Y$, if $C_Y(n)\le u^3$, apply this inequality with $L=C_Y(n)$, $D\ge Y/2$, and $k=\lfloor u/(8v)\rfloor$. Then $(L+1)^{k-1}\le\sqrt Y\le Y/4$, and $k\ge u/(16v)$. This yields $B_Y(n)\le64s/Y$. If $C_Y(n)>u^3$, then $B_Y(n)\le1/u^2$. This direction uses no arithmetic.

## 2. Uniform overlap of distinct rows

We show that for every $1\le d<Y$,
$$
|S\cap(S+d)|\ll \frac{Y v^5}{u^2}.
$$

Here is an elementary truncated inclusion-exclusion proof. Let $K=2\lceil50v\rceil$ and $z=Y^{1/(4K)}$. For each prime $3\le p\le z$, every point of the intersection avoids the two classes $n,n+d\pmod p$, coincident when $p\mid d$. Let $\nu_p=2-1_{p\mid d}$ denote the number of forbidden classes. For any set $A$ of such primes, the number of integers in $[Y,2Y)$ lying in forbidden classes at every prime of $A$ equals
$$
Y\prod_{p\in A}\frac{\nu_p}{p}+O(2^{|A|})
$$
by the Chinese remainder theorem. Truncate inclusion-exclusion after the even term $K$ to obtain an upper bound. The rounding errors total at most $2^K Y^{1/4}$, since all products of at most $K$ distinct primes are distinct as the subsets vary and at most $z^K=Y^{1/4}$.

For completeness, for $t\ge 2$, putting $\sigma=1+1/\log t$ gives
$$
\sum_{p\le t}\frac1p\le e\sum_p p^{-\sigma}
\le e\log\zeta(\sigma)\le e\log(1+\log t)
$$
by the Euler product and integral comparison. Hence $\lambda=\sum_{3\le p\le z}\nu_p/p\le 6v$ for sufficiently large $Y$. The absolute tail of the product expansion after term $K$ is at most
$$
\sum_{l>K}\lambda^l/l!\le\sum_{l>K}(e\lambda/l)^l\le\sum_{l>K}5^{-l}\ll u^{-100}.
$$
The full product satisfies
$$
\prod_{3\le p\le z}(1-\nu_p/p)
\le \frac{4}{(\log z)^2}\prod_{p\mid d}(1-1/p)^{-1}.
$$
Indeed $1-2/p\le(1-1/p)^2$ and $\prod_{p\le z}(1-1/p)^{-1}\ge\sum_{m\le z}1/m\ge\log z$. For $p\mid d$ with $p\le u$, the log of the correction product is at most $\sum_{p\le u}1/p+O(1)$, hence that part is $O((1+v)^e)$. For $p>u$, the log is at most $2\omega(d)/u\le2/\log2$. Therefore the correction factor is $O(v^3)$. Using $\log z=u/(4K)$ and absorbing both errors proves the overlap bound.

## 3. Decoding where the mass can matter

Suppose $s\ge Y/u^{3/2}$. The fraction of any row shared by any other row is at most $O(v^5/\sqrt u)\le u^{-1/3}$ once $Y$ is large. Put
$$
k=\lceil9u/v\rceil,\qquad L=\lceil4kY/s\rceil.
$$
Sample $L$ columns independently and uniformly with replacement from $[Y,3Y)$. For a fixed row the number of ones is binomial with mean $\mu=Ls/(2Y)\ge2k$ and variance at most $\mu$. The probability of fewer than $k$ ones is at most $4/\mu\le2/k$.

Conditional on its hit positions, when there are at least $k$ hits, the first $k$ hit columns are independent and uniform on that row's support. Any other fixed row matches all those hits with probability at most $u^{-k/3}\le Y^{-3}$. The union bound over competitors gives at most $Y^{-2}$. Thus the expected number of uniquely identified rows is at least $Y(1-2/k-Y^{-2})\ge Y/2$. Some deterministic probe list works, and duplicate columns can be removed.

This proves $C_Y(n)\ll(Y/s)u/v$, or $s/Y\ll B_Y(n)$, for these bands. For the remaining bands $s/Y<u^{-3/2}$.

## 4. Sum at the same endpoint

On each complete band the rough mass lies between $s/(2Y)$ and $s/Y$. The errors $u^{-2}$ and $u^{-3/2}$ sum to absolute constants along the dyadic scales. The finitely many small scales and the final incomplete band have bounded total mass. Summing Sections 1 and 3 proves the theorem.

This gives a precise target for an impossible-algorithm approach. Each hidden shift is a freely chosen input. Every useful positive bit must be paid for by a surviving offset. The unresolved task is to rule out a sequence of arbitrarily large endpoints with bounded total score, or to exhibit one. Decoding the endpoint itself from a single band of small-prime blocker edges supplies no such score bound.
