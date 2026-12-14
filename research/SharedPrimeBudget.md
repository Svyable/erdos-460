# How often can a few greedy choices cost almost the maximum?

Strict anchored Erdős 460. All logarithms are natural. This note gives a written
large-deviation theorem for **compatible exchanges**. Its deterministic
inequalities are checked in [Lean](SharedPrimeBudget.lean). The counting
argument and asymptotic conclusions are written proofs. The pointwise
divergence of the original greedy sum remains open in this work.

## Statement

Let $G=G(n)$ be the positive offsets selected by the greedy scan at $n$.
The uncharged mark $n$ is present from the start. At each $0<d<n$ we keep
$n-d$ exactly when it is coprime to every previously kept mark. A competitor
$T$ is any subset of these positive candidate offsets whose marks are
pairwise coprime and coprime to $n$. Put

$$
 W(T)=\sum_{d\in T}1/d,\qquad F=T\setminus G,\quad L=G\setminus T,
 \qquad \Delta=W(T)-W(G)=W(F)-W(L).
$$

A **cut** is a subset $B\subseteq L$ such that for each $d\in F$ there is
a $b\in B$ with $b<d$ and $\gcd(n-d,n-b)>1$.
If $n$ is odd and $1\notin T$, require $1\in B$ as well. This convention
costs at most one extra blocker and lets us assign every even inserted
mark to the prime 2 at offset 1. The entire set $L$ is always a cut.
A small cut bounds the number of earlier choices needed to reject all
insertions. It places **no bound** on the number of other displaced choices.

Write $A(u)=\sum_{p\le u}1/(p+1)$ with $p$ always prime. Fix
$0<\alpha<1$. For large real $X$ put $Y=\log X$, $D=\lfloor Y^\alpha\rfloor$.
Let $1\le K=K(X)\le D^{1/2+o(1)}$ be integer. Let $N(X)$ count **endpoints**
$n\in(X/2,X]$ admitting some $T$ and a cut of size at most $K$ with
$\Delta\ge A(D)-1$.

**Theorem (written).**
$$
 \boxed{N(X)=X\exp\big(-(1+o(1))D\big).}
$$

The exponent has leading constant one even when the number of permitted
causes grows as fast as $\sqrt D$. A single cause suffices on the lower side.
For instance, take $\alpha=1/2$ and $K=\lfloor(\log X)^{1/4}\rfloor$.
The gain threshold grows like $\log\log\log X+O(1)$ and the fraction of
qualifying endpoints is $\exp(-(1+o(1))\sqrt{\log X})$.

## A positive exchange at 30,031

Here $n-1=2\cdot3\cdot5\cdot7\cdot11\cdot13$. The first choice blocks all
six offsets $3,4,6,8,12,14$. Their marks are pairwise coprime and coprime
to $n$. To insert them, the scan must give up offset 1 and six more offsets

$$
 20022,\quad 22524,\quad 25742,\quad 27302,\quad 27722,\quad 28830.
$$

The six insertions have weight $173/168$. The six later removals cost less
than $1/4000$ in total. This gives a net gain of about $0.02952133$.
The example illustrates why the number of blockers and the number of
removals are different. The companion script checks the entire scan
with exact arithmetic.

## One arithmetic object for all rows

Define $M_B=\prod_{b\in B}(n-b)$ and
$H=\gcd(M_B,\prod_{d\in F}(n-d))$. Thus $1\le H\le M_B\le n^{|B|}$.
At a prime $p$ the two columns of

$$
 \begin{pmatrix}1&1\\0&M_B\\0&n-d\end{pmatrix}
$$

coincide exactly when $p$ divides both $M_B$ and $n-d$. This is the rank-one case because the first column is nonzero.
The Lean definition `dropAt` uses equality of the residue triples.
This is an elementary modular calculation inspired by the local-versus-global
comparison in §2.5 of the [Dedekind zeta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf).
No arithmetic tensor theorem, RH or abc is an input.

Put $E_p=1$ precisely when $n$ is odd, $1\notin T$, $p\mid n-1$ and
$1+p\in T$, and put $E_p=0$ otherwise. Define
$$
 t_p=\begin{cases}1+p&E_p=1,\\1+2p&E_p=0.\end{cases}
$$

**Local witness.** Each $d\in F$ has a prime $p\mid H$ with $p\mid n-d$
and $d\ge t_p$. These witnesses are distinct across insertions because $T$
is compatible. Here is the parity argument.

* An even inserted mark forces $n$ odd and $1\notin T$. Use $p=2$ at 1.
  The offset is odd and at least 3. If it is not 3, it is at least 5.
* For an odd inserted mark, take a covering $b$. If $n-b$ is odd then
  $d-b$ is even and divisible by an odd common prime $p$, so $d-b\ge 2p$.
  An even greedy mark can only occur at 1 with $n$ odd, by the anchor
  and the forced first choice. In that case $d-1$ is a positive multiple
  of $p$. Equality $d-1=p$ forces $E_p=1$.

Hence the following global budget holds (`witness`, `column`, `gain`).
$$
 \Delta+W(L)=W(F)\le\sum_{p\mid H}\frac1{t_p}.
 \tag{1}
$$
In particular every prime is paid once across the entire cut. Without
compatibility this fails as a counting argument. Without the exceptional
price it fails already at $n=5$, $G=\{1,2,4\}$ and $T=\{3\}$.

For any $M>0$ let $c(M,z)$ count its distinct prime factors above $z$.
For integral $z\ge0$, $(z+1)^{c(M,z)}\le M$. In the Lean sums these primes are restricted
to $p<n$, which is automatic for all the marks used here. For $1\le y\le z$,
pay the extra price above $y$ from factors of $n-1$ alone. This yields
(`two_cutoffs`, `envelope`)
$$
 W(F)\le\sum_{p\le z}\frac{1}{1+2p}
 +\sum_{p\le y,E_p=1}\left(\frac1{1+p}-\frac1{1+2p}\right)
 +\frac{c(n-1,y)}{1+y}+\frac{c(H,z)}{1+2z}.
 \tag{2}
$$
For $p\ge2$, the lower rate saves at least $2/5$ of $1/(1+p)$, with
equality at 2. Thus whenever $H<(z+1)^{s+1}$, for $z<n$ we have
(`stability`)
$$
 W(F)+\frac25\sum_{p\le z,E_p=0}\frac1{p+1}
 \le A(z)+\frac{s}{1+z}.
 \tag{3}
$$

## A bound for the actual greedy prefix

Write $G_{3:z+1}=G\cap[3,z+1]$. For $1\le z<n$ and
$H<(z+1)^{s+1}$, the following single inequality is Lean-checked
as `gain_vs_prefix` using the real greedy history at the same endpoint.

$$
 \boxed{\Delta+W(L)+\frac{2}{15}\min\{1,W(G_{3:z+1})\}
 \le A(z)+\frac{s}{1+z}.}
 \tag{4}
$$

To see the transfer, denote the missing-prime sum in (3) by $E$.
Set $R=\sum_{1\le m\le z,\ (m,n-1)=1}1/m$. Offset 1 is always selected.
Thus a selected $1+m$ with $m\ge2$ has $(m,n-1)=1$. Every such $m$ has
a prime factor $p$ missing from $n-1$. Writing $m=pk$ and allowing all
possible factors only increases the positive sum. The quotient $k$ is
still coprime to $n-1$. Since $1/p\le(3/2)/(1+p)$ for primes,

$$
 1+W(G_{3:z+1})\le R\le1+\tfrac32 E R.
$$

If $E\le1/3$, we get $R\le2$, so $W(G_{3:z+1})\le 3E$. Otherwise
$1\le3E$. Substitute into (3). These are the theorems `free_bound`,
`early_rigidity` and `gain_vs_prefix`. The index $m$ of `extra` is the
shift $d-1$.

## Turning price into a prime count

Fix an integer $U\ge1$. Restrict $T$ and $B$ to offsets at most $U$.
This gives a valid cut for the restricted problem (`small_cut`). Write
$H_U$ for the common divisor on these restricted lists. Let $P$ contain
exactly the primes $p\le U$ dividing $H_U$. For this paragraph evaluate
$E_p$ on the restricted packing, and set
$$
 \lambda_p=(1+p)/t_p\in[0,1].
$$
For $D<n$ the inequality `inverse_bound` gives
$$
 W(F)+\frac{\pi(D)}{1+D}
 \le A(D)+\frac{1}{1+D}\sum_{p\in P}\lambda_p
 +\frac{c(H_U,U)+c(M_B,0)}{1+U}.
 \tag{5}
$$
Indeed an insertion above $U$ costs at most $1/(1+U)$ and consumes
a distinct prime of $M_B$. On the restricted problem, for $p\le U$
use the elementary inequality
$$
 \frac{v}{1+p}+\frac{\mathbf 1_{p\le D}}{1+D}
 \le\frac{\mathbf 1_{p\le D}}{1+p}+\frac{v}{1+D}
 \quad(0\le v\le1)
$$
with $v=\lambda_p\mathbf 1_{p\in P}$. The proof follows by considering
$p\le D$ and $p>D$. In fact $c(H_U,U)=0$ since any common factor
must divide a nonzero difference of offsets at most $U$. The weaker
formal bound already suffices.

## Upper bound for the number of endpoints

Take $U=\lceil Y^3\rceil$ and $m=\pi(D)\sim D/\log D$. All remainder
terms in (5) together cost at most $2KY/((1+U)\log 2)=o(1/\log D)$.
If $n$ is even or $1\in T$, (1) and the same truncation at $U$ give
$W(F)\le\tfrac12\log\log U+O(1)$. This cannot reach
$A(D)-1=\log\log D+O(1)$ since $\alpha$ is fixed. Thus $n$ is odd,
$1\in L$ and $W(F)\ge A(D)$. By (5),
$$
 \sum_{p\in P}\lambda_p\ge m-o(m).
$$
Let $h$ be the number of primes with $E_p=1$ in $P$, and $j$ the number
of others. For the latter $\lambda_p=1/2+1/(4p+2)$. Their total correction
is $O(\log U)=o(m)$ even on summing over all integers to $U$. Therefore
$h+j/2\ge m-o(m)$. Keep a subset until this threshold is first reached.
We can henceforth take $h+j\le2m+2$. Each retained first-class prime
forces $n\equiv1\pmod p$. Each other prime forces $n\equiv b\pmod p$
for one of at most $K$ offsets $b\le U$ in the restricted cut.

There are at most $(U+1)^K=\exp(o(D))$ lists to try, allowing padding.
For any retained primes their product is at most
$U^{2m+2}=\exp(O_\alpha(D))=o(X)$. The Chinese remainder theorem
therefore bounds the number of endpoints for a fixed choice of labels
and residues by $2X$ divided by that product. This step uses an actual
upper bound on the product. Large CRT moduli alone do not exclude
small representatives.

Put $R=\sum_{p\le U}1/p\le1+\log U$. Summing over disjoint unordered
prime sets and the permitted offsets gives at most
$$
 2X\frac{R^{h+j}K^j}{h!j!}
$$
for each restricted cut and pair $(h,j)$. The factorials follow by
ordering each set, then dropping the distinctness conditions in the
upper bound. Uniformly for $0\le r\le2m+2$, $\log(r!)\ge r\log D-o(D)$,
since $r\log(D/r)+r=O(m\log\log D)$ in this range, with $0!=1$.
Also $(h+j)\log R=o(D)$ and $j\log K\le(j/2)\log D+o(D)$. The log
of the displayed count divided by $X$ is thus at most
$$
 -(h+j/2)\log D+o(D)\le-D+o(D).
$$
Summing over $O(m^2)$ choices of counts and all the lists preserves this
bound. This is where the factor of two from parity enters the exponent.

## Matching lower bound

Fix $\varepsilon>0$, put $P_0=\lfloor(1+\varepsilon)D\rfloor$,
$R_0=P_0+1$ and $Q=\prod_{p\le R_0}p$. By the prime number theorem,
$\log Q=(1+\varepsilon+o(1))D=o(Y)$. Take every
$n=1+Qt$ in $(X/2,X]$. The consecutive interval of multipliers has
length $J\sim X/(2Q)$. Insert $F=\{1+p:p\le P_0\}$, remove 1, and
remove any other greedy choices whose marks conflict with $F$.

For $d=1+p$, the only prime at most $R_0$ dividing $n-d=Qt-p$ is $p$.
Each new mark is coprime to $n$ since any common prime divides $d$ and
$p\nmid n$. Distinct new marks are coprime by their small differences.
All are rejected by 1 in the actual scan. Each additional removal $a$
has a common prime $q>R_0$ with some $n-d$. Indeed a smaller one would
be $p$ already owned by 1. Thus $a>d$, $q\le a-d$, and the cost is
at most $1/q$. Distinct removals have distinct such primes by greedy
coprimality. The singleton $\{1\}$ is a cut regardless of these removals.

For every $q>R_0$, the condition $q\mid Qt-p$ occupies one residue
class of $t$ modulo $q$. Hence the mean extra removal cost is bounded by
$$
 \pi(P_0)\sum_{R_0<q\le X,\ q\text{ prime}}
       \left(\frac{1}{q^2}+\frac1{Jq}\right)
 =O\left(\frac1{\log^2 D}+\frac{D\log X}{J}\right)
 =o(1/\log D).
$$
Here the prime counting upper bound on doubling intervals gives
$\sum_{q>R_0}q^{-2}=O(1/(D\log D))$. The extra insertions pay
$A(P_0)-A(D)\gg_\varepsilon1/\log D$ by the prime number theorem.
Markov's inequality shows that a fraction $1-o(1)$ of these endpoints
reach the required net gain. This gives
$N(X)\ge X\exp(-(1+\varepsilon+o(1))D)$. Let $\varepsilon$ decrease
after taking the limit in $X$.

## Stability and the pointwise question

There is a second written consequence. Suppose as $n\to\infty$ that
$1\le K\le(\log n)^{o(1)}$, and that a competitor with a cut of size
at most $K$ attains $\Delta\ge A(\log n)-1-o(1)$. Then $n$ is eventually
odd and $1\in L$ by the parity argument. In (3) set
$z=\lceil K\log n\rceil$. The tail is $O(1/\log z)$ by $H\le n^K$.
The prime reciprocal estimate gives $A(z)-A(\log n)=o(1)$. Consequently
$W(L\setminus\{1\})=o(1)$, and the symmetric difference of $F$ and
$\{1+p:p\le\log n\}$ has weight $o(1)$. Indeed `premium_inserted`
puts every full-price shift into $F$, and the missing shifts have weight
$o(1)$ by (3). In particular every fixed prime eventually divides $n-1$
and has its shift inserted.

More strongly, (4) gives $W(G_{3:z+1})=o(1)$. At odd $n\ge3$,
offset 2 is forced by coprimality with $n$ and $n-1$ (`two_selected`).
Consequently the entire original greedy prefix has the limit

$$
 \boxed{W(G\cap[1,1+\lceil K\log n\rceil])=3/2+o(1).}
$$

This implication is nonvacuous. The lower construction also works on a
sequence with $D$ replaced by $\lfloor(1-2\eta)Y\rfloor$ and $P_0$ by
$\lfloor(1-\eta)Y\rfloor$ for any fixed $0<\eta<1/2$. The number of
multipliers is then $X^{\eta+o(1)}$ and the mean extra cost still tends
to zero. Since $A(P_0)-A(\log n)=o(1)$ there are actual singleton-cut
exchanges meeting the hypothesis.

A route to full divergence would be to construct, at **every** sufficiently
large $n$, a compatible packing whose weight exceeds the cost in (2) by
an amount tending to infinity for a valid cut. The estimates here bound
how often large *gains* occur. They do not supply that packing or exclude
a sparse sequence with bounded $W(G)$.

## Provenance and verification

The greedy model and packing identities are imported from
[AcquisitionFixedPoint.lean](AcquisitionFixedPoint.lean),
[DyadicToll.lean](DyadicToll.lean) and [PackedChallenge.lean](PackedChallenge.lean)
at base `fa227fee0555abe7d0d976a85a0a915f21807a75`. The one-blocker
construction is from [PR 257](https://github.com/Svyable/erdos-460/pull/257).
The weighted removal and averaging argument builds on
[PR 260 at cca0e4b](https://github.com/Svyable/erdos-460/blob/cca0e4bb27758aee2e04ec3a6d95d1afc89d3b32/research/WeightedPrimeCharge.md).
This note uses the classical prime number theorem, Mertens' estimate for
prime reciprocals, the Chinese remainder theorem and elementary inequalities.
The counting theorem and the stability consequence have not undergone
independent mathematical review. No priority claim is made.

Run `bash research/check-shared-prime.sh` with the pinned Lean 4.36.0
toolchain. Set `DEEP_REPLAY=1` for the additional checker runs.
