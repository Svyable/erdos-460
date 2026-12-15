# Erdős 460 negative attack: primorial data and an early-blocker obstruction

Labels: **COMPUTATION** = exact finite scan, reproducible below.
**WRITTEN** = proof modulo standard inputs named explicitly (Mertens,
linear-sieve fundamental lemma, Selberg upper bound as sketched).
**NOT CLAIMED**: no bounded subsequence is constructed, and primorial
divergence is not proved. The obstruction rules out one design class:
covering a middle shell with blockers owned *before* the middle
(seed + early owners). Intermediate owners are forced to do real work,
quantified in §3; whether they can do it at bounded total weight is
exactly the remaining gate.

Setup (anchored convention): $1\le a<n$, $a$ selected iff
$\gcd(n-a,n)=1$ and $\gcd(n-a,n-b)=1$ for all earlier selected $b$.
$W$ = sum of $1/a$ over selected $a$. $Q(Y)=\prod_{p\le Y}p\mid n$ kills
selected $2\le a\le Y$; tail $a\ge n^\theta$ is $O_\theta(1)$ (Escape.md).
Negative answer needs bounded selected weight on a middle band
$Y<a<n^\theta$ along an explicit sequence. We take $\theta=1/4$ shell
$A=n^{1/4}$, $(A,2A]$, and also compute $Y<a<\sqrt n$ for primorials.

## 1. Computation: primorial middle weight grows; primorial beats multiples

Exact greedy scan (segmented-sieve incidence of primes $p<A_{\max}$
dividing $n-a$; blocked marking by owned primes; forced-rough =
no prime factor $\le a$ of $n-a$, hence automatically selected).
Replay: `gcc -O3 -o /tmp/negative negative.c -lm && /tmp/negative`
in this directory (full run ~35 s; stderr progress suppressed).

Primorial $n=P(Y)$, middle $Y<a<\sqrt n$ (weight excludes $a=1$):

| Y | n | W_mid | forced-rough W_mid | selected count |
|---|---|---|---|---|
| 7 | 210 | 0.167832 | 0.167832 | 2 |
| 11 | 2310 | 0.394547 | 0.373270 | 10 |
| 13 | 30030 | 0.523294 | 0.386033 | 29 |
| 17 | 510510 | 0.646726 | 0.523257 | 93 |
| 19 | 9699690 | 0.746990 | 0.590809 | 328 |
| 23 | 223092870 | 0.870798 | 0.660265 | 1289 |
| 29 | 6469693230 | 0.965678 | 0.770642 | 5691 |
| 31 | 200560490130 | 1.047796 | 0.848182 | 26562 |
| 37 | 7420738134810 | 1.103642 | 0.847188 | 137029 |
| 41 | 304250263527210 | 1.173243 | 0.910690 | 756333 |

Full $W$ (all $a<n$) at $Y\le19$: 1.719174, 1.962582, 2.068504,
2.198951, 2.283146 for $Y=7,11,13,17,19$ — matching prior records.
Shell weights at $Y=41$ decay slowly: $(2^{23},2^{24}]$ selected
0.028401, forced 0.021768, i.e. $\approx 0.36/\log A$ forced per shell;
summed over shells to $\sqrt n$ this is the $\log\log n$ heuristic,
not saturation. No flattening is visible through $Y=41$.

Searches for a better (smaller) sequence — primorial is a local minimum
in every search run:
- Full-$W$ block minima: $[101,300]$ 1.719174 at 210; $[301,1000]$
  1.819301 at 330; $[1001,3000]$ 1.961335 at 1260; $[3001,10000]$
  1.988220 at 4620; $[10001,20000]$ 2.084416 at 11550. Minimizers are
  primorial multiples with small cofactor, minima increasing.
- Multiples: $n=210k$, $k\le20000$: min $W(a<\sqrt n)=1.394547$ at
  $k=11$ ($n=2310$, next primorial), mean 1.894986. $n=2310k$,
  $k\le2000$: min 1.523294 at $k=13$ ($n=30030$), mean 1.830863.
  $n=30030k$, $k\le500$, $k>1$: min 1.578754 at $k=2$ vs primorial
  itself 1.523294, mean 1.830759. $n=510510k$, $k\le100$, $k>1$:
  min 1.736628 at $k=3$ vs primorial 1.646726, mean 1.843101.
- Random CRT residues: 200 random multiples of 210 near $6\cdot10^9$
  (29# scale): min $W(a<\sqrt n)=2.100984$, mean 2.234214, vs
  primorial-29 value $1+0.965678=1.965678$.

Conclusion of computation: no candidate bounded sequence; every
deviation from primorial tested raises middle weight. Finite evidence
only — it does not prove primorial divergence.

## 2. Obstruction: early-owned blockers cannot cover a middle shell

**Theorem (WRITTEN, standard sieve inputs).** Fix $C\ge1$. Let
$Q(Y)\mid n$, $L=\log n$, $A=n^{1/4}$, $K=L^{1/2}/\log Y$. Assume
$Y$ large and $L\ge (\log Y)^{4}$ (so $K\ge\log Y$ and
$u:=\frac{\log A^{1/2}}{K\log Y}=\frac{L^{1/2}}8$ is large).
Then the number of $Y$-rough $a\in(A,2A]$ (i.e. $\gcd(a,Q(Y))=1$)
not covered by the seed classes $a\equiv0\pmod p$, $p\mid n$, $p>Y$,
nor by any blocker class $a\equiv b\pmod p$ with $b$ selected,
$b\le Y^C$, $p\mid n-b$, $p>Y$, is at least
$$c\,A\,\frac{\log Y}{L}$$
for an absolute $c>0$ (for $Y,L$ large in the regime above).
Every such $a$ satisfies $\gcd(a,n)=1$ and is not blocked by any
owner $b\le Y^C$; hence it is either selected in $(A,2A]$ or blocked
by an intermediate owner $Y^C<b<a$.

In particular a CRT design that pre-owns all its blockers at
$b\le Y^C$ (any fixed $C$) cannot cover the shell $(n^{1/4},2n^{1/4}]$,
for primorial $n$ ($L\sim Y$) and for any $n$ with $Q(Y)\mid n$,
$L\ge(\log Y)^4$. The covering-residue budget is not the issue:
density $\sum 1/p$ can be large; the issue is that primes
$p>Y^K$ owned early carry negligible reciprocal mass, while primes
$p\le Y^K$ leave a positive sieve density of uncovered rough points.

*Proof.* Split blocker primes at $Z=Y^K$ and $A/Y^5$.

*Tiny primes $p\le Z$.* Sift $(A,2A]$ by primes $q\le Y$ (residue 0)
and tiny blocker primes $p\in(Y,Z]$ (one residue class each: $0$ for
seed, $b$ for owner $b$; distinct primes, since owned primes are
distinct and disjoint from seed primes). By Mertens,
$\prod_{q\le Y}(1-1/q)\ge c_1/\log Y$ and
$\sum_{Y<p\le Z}1/p\le\log K+O(1)$, so
$\prod_{p\le Z\text{ sifted}}(1-1/p)\ge c_2/(\log Y\cdot K^2)$.
The linear-sieve fundamental lemma with sifting limit $Z$, level
$D=A^{1/2}$, $u=\log D/\log Z=L^{1/2}/8\to\infty$, gives
$\ge (1-o(1))A\cdot c_2/(\log Y K^2)=c_3 A\log Y/L$ integers in
$(A,2A]$ avoiding all tiny classes (remainder $O(D)=O(A^{1/2})$ is
negligible against $A\log Y/L$).

*Mid primes $Z<p\le A/Y^5$.* Lemma (Selberg, cf. Escape.md shell
proof): for $p>Y$, any residue $r$, $T=A/p\ge Y^5$,
$$\#\{a\in(A,2A]:a\equiv r\!\!\pmod p,\ \gcd(a,Q(Y))=1\}
\le C_1\frac{A}{p\log Y}.$$
(Selberg weights at level $z=Y$ over the $\approx T$ terms of the
progression; main term $T/G$, $G\ge c\log Y$; error $O(Y^4)\le T/\log Y$
since $T\ge Y^5$.) Each early owner $b\le Y^C$ (and the seed) owns
mid primes dividing one integer $\le n$, so its mid reciprocal mass is
$\le\omega(n-b)/Z\le L/(Z\log2)$. With $\le Y^C+1$ owners,
$\sum_{\text{mid }p}1/p\le (Y^C+1)L/Z$, and $Z=e^{L^{1/2}}$ makes the
total mid coverage $o(A\log Y/L)$.

*Large primes $p>A/Y^5$.* Each class meets $(A,2A]$ in $\le Y^5+1$
points. Each early owner/seed has $\le L/\log(A/Y^5)\le8$ such prime
divisors (for $L\ge40\log Y$), so total large coverage
$\le8(Y^C+1)(Y^5+1)=o(A\log Y/L)$ since $A=e^{L/4}$,
$L\ge(\log Y)^4$.

Subtracting mid and large coverage from the tiny-sieve count gives
the claim. An uncovered rough $a$ has $\gcd(a,n)=1$ (a common prime
$\le Y$ contradicts roughness; $>Y$ is a seed class) and no early
blocker (a blocker prime $p\mid\gcd(n-a,n-b)$ satisfies $Y<p<2A$ and
$a\equiv b\pmod p$, a covered class). ∎

## 3. What a bounded subsequence would still need (exact gate)

Apply §2 with tiny primes owned by *all* owners $b<A$ plus seed
(the tiny lower bound is unchanged: total tiny reciprocal mass is
$\le\log K+O(1)$ regardless of owners), with
$K=\max(K_0,(\log L)^2/\log Y)$, $K_0>C+2$ fixed, in the regime
$L\ge(\log Y)^4$, $Y\to\infty$ (then $K\log Y=o(L)$, so the
fundamental-lemma $u\to\infty$, and large-prime coverage below is
$o(A/(\log Y K^2))$). Uncovered-by-tiny rough points in $(A,2A]$ number
$\ge cA/(\log Y K^2)$; large-prime coverage is
$O(A\log Y/L)+\pi(2A)=o(A/(\log Y K^2))$ by Mertens
($\sum_{A/Y^5<p\le2A}1/p=O(\log Y/L)$). Hence, writing $w_A$ for
selected weight in the shell and $\Sigma_{\rm mid}$ for
$\sum 1/p$ over owned primes $Y^K<p\le A/Y^5$,
$$\frac{c}{K^2}\ \le\ C\,w_A\log Y\ +\ C_1\Sigma_{\rm mid}\ +\ o(1).$$
Early owners contribute $o(1/K^2)$ to $\Sigma_{\rm mid}$ by the choice
of $K$ (mass $\le(Y^C+1)L/Y^K$; if $K=K_0$ then
$L<e^{\sqrt{K_0\log Y}}\ll Y^2$, and if $K=(\log L)^2/\log Y$ then
$Y^K=e^{(\log L)^2}$). So on every shell with $w_A\log Y=o(1/K^2)$, intermediate
owners $Y^C<b<A$ must own mid-prime reciprocal mass $\ge c'/K^2$,
with $K\to\infty$ as $L/\log Y\to\infty$ (e.g. primorial:
$K=K_0$ any fixed constant $>C+2$, mass $\ge c'/K_0^2$ at shell
$n^{1/4}$). This is a necessary condition, not a contradiction:
one intermediate owner can own mass up to $L/(Y^K\log2)$, so
$\ge c'Y^K/(K^2L)$ intermediate owners are needed, but they may sit
at scale $\approx A$ at negligible weight each. Ruling this out
requires using the congruences $b\equiv n\pmod p$ for all owned $p$
simultaneously (global CRT compression), not owner counting alone.
That is the named flip lemma for the negative route; no construction
meeting it was found, and computation (§1) shows primorial — the
natural candidate — moving the wrong way through $Y=41$.

## 4. Scope

- No explicit bounded sequence + bound: **not found**; searches above
  are finite and primorial-optimal in range.
- Primorial impossibility (middle weight $\to\infty$): **not proved**;
  forced-rough weight alone would suffice and is open pointwise
  (Chojecki condition). Computation is consistent with
  $\sim c\log\log n$ growth.
- Proved here (WRITTEN, standard inputs): early/seed-owned blocker
  designs cannot cover the $n^{1/4}$ shell; intermediate owners must
  supply quantified mid-prime mass. Not Lean-certified.
