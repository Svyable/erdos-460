# Which residues can the least blockers recover?

This is a written argument for Erdős #460(iii). It is separate from the Lean checks.

For positive integers $K<n$, define $b_n(a)$, for $1\le a\le K$, as the least prime
$p\le a$ dividing $n-a$, or zero if there is none. The zero entries give the
rough offsets. We ask whether seeing these labels together on every scale up
to $K$ determines the endpoint or the prime residues. We use $\log$ for the natural logarithm.

## A four-way collision

Here are four endpoints with the same word through 39.

| Endpoint | mod 11 | mod 17 |
|---:|---:|---:|
| 5476266644940 | 3 | 5 |
| 5912780652870 | 3 | 7 |
| 3452428971810 | 5 | 5 |
| 3888942979740 | 5 | 7 |

All other primes through 39 divide every endpoint. For 11 the possible hits
are 14, 25, 36 or 16, 27, 38. For 17 they are 22, 39 or 24. Each is
already blocked by 2, 3 or 5. The rough offsets are exactly 1, 11 and 17.
Thus the ambiguity concerns the actual residues even with all least
labels and all rough indicators available together.

## A common word beyond logarithmic length

For all sufficiently large integers $K$, put
$$
 L=\log K,\quad U=\log L,\quad D=\lfloor8K/L\rfloor,\quad
 m=\lceil KU/L^2\rceil,\quad t=\lceil mU\rceil,\quad H=K^{t+310m}.
$$
For **every** set $Q$ of $t$ primes in $(D,K]$, there are residue sets
$A_q\subseteq\mathbb Z/q\mathbb Z$ of size at least $3q/4$ for $q\in Q$.
Every tuple in $\prod_{q\in Q} A_q$ occurs as the residues of an integer
$H\le n<2H$ satisfying all the following conditions.

* The primes at most $K$ dividing $n$ are exactly those at most $D$.
* For every composite $a\le K$, $b_n(a)$ is the least prime factor of $a$.
  Each prime $a\le D$ has label $a$. The other offsets, namely 1 and the
  primes in $(D,K]$, have label zero.
* The anchored greedy offsets through $K$ are exactly these zero entries.
  Their total reciprocal weight is at most $1+3U/L$.
* Even the words through $K-D$ for **all** integers $h$ with $|h|<D$, at endpoints $n+h$,
  are independent of the tuple when compared at the same shift $h$.

In particular, $K/\log n\sim L/U^2\to\infty$, while at least
$t\log_2(3D/4)=(1-o(1))\log_2 H$ bits of independent residue choices are
invisible. There are enough primes to take one in each complete dyadic band
inside $(D,K]$ and fill the remaining positions arbitrarily, by Bertrand's
postulate and the prime number theorem, since $\log L\ll t=o(K/L)$.

### Proof

For each prime $q\in(D,K]$, forbid the residues
$$
 F_q=\{a\bmod q: D<a\le K,\ a\text{ prime}\},\qquad
 \beta_q=|F_q|/q.
$$
In particular $0\in F_q$. Use $A_q$ equal to the complement.
The prime counting bound $\pi(x)\le2x/\log x$ for large $x$ gives
$\beta_q\le 2K/(Lq)\le1/4$. Partial summation gives
$$
 \sum_{\substack{D<q\le K\\q\text{ prime}}}\frac1q
 \le \frac2L+2\log\frac{L}{\log D}
 =(2+o(1))\frac UL\le3\frac UL.
$$
Thus $\sum_q\beta_q\le6m$.

Fix any allowed tuple on $Q$ and set all residues at primes through $D$
to zero. The Chinese remainder theorem gives a progression of modulus
$M=(\prod_{p\le D,\ p\text{ prime}}p)\prod_{q\in Q}q\le K^{t+m}$.
Indeed the first product has log at most $\pi(D)\log D\le2D\le mL$
for large $K$.

It remains to avoid the forbidden sets at primes in $R=((D,K]\cap\mathbb P)\setminus Q$.
For $S\subseteq R$, the number of integers of the progression in $[H,2H)$
hitting the forbidden sets at every $q\in S$ equals
$$
 \frac HM\prod_{q\in S}\beta_q+E_S,\qquad
 |E_S|\le\prod_{q\in S}|F_q|.
$$
This follows by counting each of the compatible residue classes separately.
Truncate inclusion-exclusion after the odd degree $r=100m+1$. Bonferroni
gives a lower bound. Applying the even upper bound at degree $r+1$ to
independent events of probabilities $\beta_q$ bounds the loss in the
main term by the elementary symmetric sum of degree $r+1$. The resulting
lower bound is
$$
 \frac HM\left(\prod_{q\in R}(1-\beta_q)
      -\frac{(6m)^{r+1}}{(r+1)!}\right)-(r+1)K^{2r}.
$$
Here there are at most $K^i$ subsets of size $i$, each with error at most
$K^i$. The product is at least $e^{-12m}$ since $\log(1-x)\ge-2x$
on $[0,1/4]$. The factorial term is at most
$(6em/(r+1))^{r+1}\le e^{-100m}$. Since $H/M\ge K^{309m}$ and
$2r=200m+2$, the lower bound is positive.

For a resulting endpoint all primes through $D$ divide $n$, so their
divisibility tests on $n-a$ agree with those on $a$. This settles the
composites because $\sqrt K<D$, and also the primes through $D$.
The forbidden sets protect every prime offset above $D$. Every nonzero
label divides $n$, hence the initial anchor rejects its offset. Each
rough offset must be accepted, since any shared prime with an earlier
translate divides a positive difference at most the offset. The weight
bound follows from partial summation above.

Finally, for $1\le d\le K-D$ and $|h|<D$, write $a=d-h$. At the
shifted endpoint the translate is $n-a$. If $d\le D$, all eligible
primes have fixed residues. If $d>D$, then $2\le a\le K$. When $a$
has a prime divisor through $D$, its least one gives the label. Otherwise
$a$ is prime above $D$, protected against every prime through $K$.
This proves the simultaneous shift claim.
