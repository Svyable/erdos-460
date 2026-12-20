# Two-sided translation of the complete rough weight

This is a written argument for Erdős #460(iii), separate from the Lean checks.
It controls the change in the full sum. It leaves the absolute height at the
center open.

For a positive integer $u$, write $P^-(u)$ for its least prime factor,
with $P^-(1)=+\infty$. Put
$$
 W(n)=\sum_{\substack{1\le a<n\\ P^-(n-a)>a}}\frac1a .
$$
Thus $W(1)=0$. Let $D\ge 4$ be an integer and $P=\prod_{p\le D}p$ over primes.
Assume $P\mid n$, $n>2D$, and $1\le h\le D/2$ with $h$ integral. Define
$$
 B_D(h)=\sum_{\substack{h<a\le D\\P^-(a)>a-h}}\frac1{a-h},
 \qquad
 E(n,D,h)=\frac{2h}D+
 2\sum_{D<p\le Dh}\frac1p+\frac{2\log(n+h)}{D\log(Dh)}.
$$
All sums indexed by $p$ run over primes. The following two inequalities
hold simultaneously.
$$
 0\le W(n)-1+W(h)+\mathbf1_{h=1}+\frac1{h+1}-W(n+h)\le E(n,D,h),
$$
$$
 0\le W(n-h)-\bigl(W(n)-1+B_D(h)\bigr)\le E(n,D,h).
$$

In particular take $n=P$, or any family of such multiples with
$\log n=O(D)$. The errors are $o(1)$ uniformly for $1\le h\le H(D)$ whenever
$H(D)\ge1$ and $\log H(D)=o(\log D)$. In this range
$$
 W(n+1)-W(n)=\tfrac12+o(1),\qquad
 \min_{1\le h\le H(D)}\bigl(W(n-h)-W(n)\bigr)\longrightarrow+\infty .
$$
Indeed $\pi(x)\ll x/\log x$ and partial summation bound the middle term
of $E$ by $O((1+\log h)/\log D)$. The prime number theorem gives
$\log P\sim D$. For the backward difference, $B_D(h)$ includes at least
$\sum_{H(D)<p\le D}1/p$, which tends to infinity by Mertens' theorem.
At unrestricted endpoints $n\ge2$ the upper bound $W(n+1)-W(n)\le1/2$
is immediate. The new offset 1 adds one and the previous offset 1 loses
at least half its weight, with no gain from any other old offset.
Thus the half-unit upper bound is sharp.

## Proof

At the center only offset 1 survives through $D$, because each
$2\le a\le D$ has a prime divisor dividing both $n$ and $a$.

For the right shift, offsets $1\le d<h$ at $n+h$ give exactly $W(h)$.
All primes through $d$ see the same residues on $n+h-d$ and $h-d$.
Offset $d=h$ survives exactly for $h=1$. The old offset 1 survives at
$h+1$ since no prime through $D$ divides $n-1$. For the left shift the
offsets $d=a-h$ with $h<a\le D$ give exactly $B_D(h)$, again by testing
all eligible primes modulo $P$.

It remains to compare the translates $n-a$ with $D<a<n$, whose offsets
become $a+h$ or $a-h$. Increasing the cutoff can only remove terms.
Decreasing it can only add terms. On the common surviving terms the
absolute change in weight is at most $2h/a^2$, totaling at most $2h/D$.

For a term present on just one side of a comparison, let $p=P^-(n-a)$.

* On the right $a<p\le a+h$. Thus $p>D$ and $p\mid n+j$ with $j=p-a$
  in $[1,h]$. The lost weight is $1/a\le 2/p$.
* On the left $a-h<p\le a$. If $p\le D$ then $p\mid a$, but
  $p>a-h\ge a/2$ and $p\le D<a$, impossible. Thus $p>D$ and
  $p\mid n-j$ with $j=a-p$ in $[0,h-1]$. The gained weight is
  $1/(a-h)\le 2/p$.

For each direction separately, a given $p>D$ determines at most one
$j$ in the indicated interval, since $h<p$. It therefore determines at
most one offset $a$. Charging $D<p\le Dh$ once each gives the middle
term of $E$. For each fixed $j$, the primes $p>Dh$ dividing $n\pm j$
have product at most $n+h$, hence number at most $\log(n+h)/\log(Dh)$.
Each contributes at most $2/(Dh)$. There are $h$ choices of $j$.
This proves both error bounds.

## Longer shifts for most multiples

There is also a uniform result up to $h=\lfloor D/2\rfloor$ when the
multiplier varies. Take $n=Pt$ with $t$ uniform on $\{1,\ldots,P\}$.
For all sufficiently large $D$ the expected **maximum** of the two
actual nonnegative errors over all these shifts is $O(1/\log D)$.
Consequently, outside a proportion $O(1/\sqrt{\log D})$ of these
multipliers, every such error is at most $1/\sqrt{\log D}$.

To see this, the common surviving terms with $D<a\le D^2$ necessarily
have $a$ prime, since any composite there has a prime factor through $D$.
Their total weight change is at most $D\sum_{p>D}p^{-2}=O(1/\log D)$
by partial summation. Beyond $D^2$ it is at most $D\sum_{a>D^2}a^{-2}\le1/D$.

For the changed terms split the primes at $D^2$ for every shift.
Those above $D^2$ cost at most $2D\log(P^2+D)/(D^2\log(D^2))=O(1/\log D)$
by the same product bound. For $D<p\le D^2$, any change in either
direction for any allowed shift requires $p\mid Pt+j$ for some integer
$|j|\le D/2$. Since $p\nmid P$, the probability of this event is at most
$(D+1)(1/p+1/P)$ by counting the possible residue classes of $t$.
The maximum error from this prime is at most $2/p$ if the event occurs,
and zero otherwise. Thus the expected total contribution to the maximum
is bounded by
$$
 2(D+1)\sum_{D<p\le D^2}\left(\frac1{p^2}+\frac1{pP}\right)
 =O(1/\log D).
$$
Markov's inequality now gives the stated exceptional proportion.
This averaging argument controls the translation errors only. It does
not give a uniform estimate for $W(Pt)$ itself.

