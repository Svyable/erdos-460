# Erdős 460 flip lemma — attack on the four named sublemmas

Date: 2026-12-11. Labels: **PROVED (WRITTEN)** = elementary proof below, not
Lean-checked. **KILLED** = explicit counterexample / construction.
**OPEN** = not proved. **COMPUTATIONAL** = exact finite replay
(`flip_check.py` in this directory, PASS under `python3` and `python3 -O`).
No resolution, no conditional dressed as resolution. Inputs:
`erdos460-resolve/{SYNTHESIS,positive,negative,literature}.md`.

## Verdict

The flip is unchanged and now sharper: **E2 (delayed acquisition) is the
whole gate.** E1/E3 target mass is an order smaller in every exact shell
computed, intermediate-owner mass supply is abundant (not scarce), CRT
compression already occurs at ratio $>200$ in actual greedy data, deficient
slabs are killed in the local relaxation and saturated in actual data, and
the clean root-fibre bound is false (smallest falsifier below). What remains
is exactly: on $\{W(n)\le C\}$, prove E2 mass $=o(\log\log n)$ from the
consecutive-cofactor structure (Lemma P2), or construct $n_j$ with bounded
middle weight. Heuristically E2 is *typical* (harmonic fraction $0.55$–$0.67$
at $C=5$ in primorial/random data), so no density argument can do it; the
proof must derive a contradiction between E2-typicality and $W\le C$.

Setup as in positive.md: anchored, $W(n)=\sum_{a\ \mathrm{sel},\,a<n}1/a$,
owner $a(p)$ unique, $r_p=n\bmod p\in[0,p)$, $\theta=0.38,\kappa=0.45$ in
computation (diagnostic fixed parameters; asymptotic
$C=J=(\log\log n)^{1/4}$, $\delta=(\log\log n)^{-1/4}$ are $\approx1$ at
reachable $n$, so finite class shares use fixed $C=J=3$, $\delta=0.1$ and
are labelled diagnostic, not asymptotic evidence).

## PROVED (WRITTEN) exact sublemmas

**P1 (prime descent = floor divisibility).** For every prime $p<n$:
either $r_p=0$ ($a(p)=0$, seed), or $r_p$ is selected ($a(p)=r_p<p$, root),
or $r_p$ is rejected and every witness prime $q$ for $r_p$ satisfies
$q\mid\lfloor n/p\rfloor$, $q\le r_p<p$, $a(q)<r_p$; moreover $q<r_p$ unless
$q=r_p$ is a seed prime ($q\mid n$). Conversely any prime
$q\mid\lfloor n/p\rfloor$ with $a(q)<r_p$, $q\ne p$, is a witness for $r_p$.
Hence iterating least witnesses gives a strictly decreasing prime chain
terminating at a root or seed prime.
*Proof.* $n-r_p=p\lfloor n/p\rfloor$. A witness $q\mid n-r_p$, $q\ne p$
($a(p)\ge r_p$ as hits are $r_p\bmod p$), so $q\mid\lfloor n/p\rfloor$;
$q\mid r_p-a(q)$ gives $q\le r_p-a(q)\le r_p$, equality only if $a(q)=0$.
Conversely $q\mid\lfloor n/p\rfloor$ and $a(q)\equiv n\equiv r_p\pmod q$
(since $r_p=n-p\lfloor n/p\rfloor\equiv n\pmod q$), so $q\mid n-r_p$ and
$q\mid n-a(q)$: $r_p$ is blocked by $q$'s owner. ∎
*Remark.* Child-of-$q$ is exactly $q\mid\lfloor n/p\rfloor$ plus
$a(q)<r_p$ — a condition on $\lfloor n/p\rfloor$, not on $n\bmod p$ alone.
For primorial $n$, first-hit rejection is generic: it holds iff
$\lfloor n/p\rfloor$ has a prime factor $\le Y$ owned before $r_p$
(data: $83$–$89\%$ of harmonic mass in dyadic $P$ descends to seed,
depth $\le2$ for $\ge95\%$; random $n$: root $2$ fibre alone is
$61\%$ at $P=16384$).

**P2 (E2 = consecutive cofactors).** Fix prime $p$, $r_p>0$,
$M=\lfloor n/p\rfloor$. For integer $C\ge1$:
$a(p)>r_p+(C-1)p$ iff the $C$ hits $r_p+jp$, $0\le j<C$, are all rejected,
iff each of the $C$ consecutive cofactors $M-j$ either shares a factor
with $n$ via its hit (seed block) or has a prime factor $q_j\ne p$ with
$a(q_j)<r_p+jp$ (then $q_j<r_p+jp$ unless seed). In particular E2 delay
$a(p)>Cp$ forces $\approx C$ consecutive integers near $n/p$ to each carry
an early-owned prime factor.
*Proof.* Hits are exactly offsets $\equiv r_p\pmod p$; $n-(r_p+jp)=p(M-j)$.
A rejected hit with $\gcd(\text{hit},n)=1$ and $a(p)>\text{hit}$ has a
witness $q\ne p$, $q\mid p(M-j)$, hence $q\mid M-j$. ∎
This is the usable form of E2: a statement about prime factors of
consecutive integers $M,M-1,\dots$ at height $n/p$, with ownership
deadlines $<r_p+jp$. Verified exactly for primorial $29\#$, all
$100\le p\le4000$ (525 primes, 0 mismatches after the seed/witness$=p$
boundary cases are stated correctly — the controls caught both).

**P3 (parent fibre bound, with the $\log n$ loss explicit).** For fixed
prime $q$ and dyadic $P$,
$$\sum_{\substack{P\le p<2P\\ q\ \mathrm{witness\ for}\ r_p}}\frac1p
\ \le\ \min\Bigl(\sum_{P\le p<2P}\frac1p,\ \frac{2\log n}{q\log P}\Bigr).$$
*Proof.* Children have $r_p\equiv a(q)\pmod q$, $r_p<2P$: at most $2P/q$
values of $r$; for fixed $r$, children $p\mid n-r$, $p\ge P$, number
$\le\log n/\log P$; divide by $P$. ∎
The $\log n/\log P$ factor is the whole difficulty: removing it is
equivalent to bounding prime factors in $[P,2P]$ of the $\approx2P/q$
numbers $n-r$, $r\equiv a(q)\pmod q$, in a short interval — a
short-interval rough-number upper bound, false at the heuristic constant
in general (prime clustering / Jacobsthal-type intervals), and exactly
where CRT compression would have to be excluded.

**P4 (E1 parametrisation + load bound, not $o$).** An E1 witness
$p>X^{1-\delta}$ for target $d\in[X,2X)$ with owner $a=a(p)$ satisfies
$d-a=tp$, $t<2X^\delta$, and $n-a=p(m+t)$ where $m=(n-d)/p$ is
$X^\theta$-rough. Summing the load lemma over dyadic bins
$P=X/2^j$, $j<\delta\log_2X$, gives E1 mass per shell
$O(\log(\delta\log X)/\log X)$ — **not** $o(1/\log X)$. Improving it needs
rough-cofactor counts in intervals of length $X/p$ at height $n/p$ better
than $O((X/p)/\log(X/p))$, i.e. the same short-interval input as P3.

## KILLED sublemmas (exact quantifiers + smallest falsifiers)

**K1 (clean root-fibre bound) KILLED.** Candidate: for all $n$, dyadic $P$,
root prime $s<P$, proper fibre (least-witness descent, $p\ne s$)
$\sum_{p\in[P,2P),\,\mathrm{root}(p)=s}1/p\le C/(s\log P)$.
False for $C=1$: smallest falsifier found $n=221$, $P=32$, $s=5$
($a(5)=1$), fibre $\{37,41,43\}$, mass $0.074673$, ratio
$\mathrm{mass}\cdot s\log P=1.294>1$. False for $C=2$: $n=573$, $P=32$,
$s=13$, fibre $\{41,43\}$, ratio $2.147>2$. (Including $p=s$ itself kills
any such bound trivially, ratio $=\log P$; proper fibre is the right
statement and still fails at these constants.) Whether some absolute $C$
works for all $n,P,s$ is OPEN; P3 is the proved bound, and data
($\mathrm{mass}\cdot s\log P\le0.81$ for $s=2$, $P=16384$, random $n$)
suggests small $s$ is not where it fails — failure is at $s\asymp P$,
where the fibre is a few primes and charging to $1/s$ is meaningless.
Root-fibre charging therefore cannot flip the outcome without an
$s$-range restriction plus P3's $\log n$ removal.

**K2 (CRT compression impossible / bounded ratio) KILLED.** For *every*
$n$ and $F=\{p:X^\kappa<p\le X\}$, $\log\prod_{p\in F}p\sim X$ while
residues $a(p)\bmod p$ simultaneously encode $n$: compression ratio
$\to\infty$ trivially. Even restricting to actual exceptional witnesses
with small owner weight: primorial $31\#$, shell $X=65536$, exceptional
primes (E1/E2/E3, diagnostic parameters) number $715$,
$\sum1/p=0.385$, $\log Q_k/\log n=227.9$, total owner weight $0.0913$.
So compression + bounded owner weight + saturation $\sum1/p\ge c$
already coexists in actual greedy data. The only live version is
saturation on a divergent-measure set of slabs *simultaneously with*
$W(n)\le C$ for the same $n$ — which is the flip itself, not a lemma
about compression. Any proof must use that the *same* $n$ has small
selected weight at all scales, not per-slab compression.

**K3 (deficient-slab measure, local form) KILLED; actual form OPEN =
flip.** In the local owner relaxation (unique labels + height +
activation + bounded cost), GlobalCRTObstruction §2–3 saturates
$E_k\ge c_*$ on essentially all slabs at cost $O(1/(\log T)^2)$: deficient
slabs need not exist. In actual data slabs are also saturated:
exceptional target mass $\times\log X$ is $0.28$–$0.32$ at every shell
$X=4096$–$65536$ for primorial $29\#/31\#$ (selected mass $\times\log X
\approx0.48$). A deficient-slab theorem must therefore assume $W\le C$
and derive deficiency — but SD (positive.md §2) forces exceptional mass
$\ge c/\log X$ per shell on average exactly when $W\le C$. Deficiency of
*capacity* vs saturation of *actual mass* is the only gap, and closing it
is equivalent to NL. No progress claimed here.

**K4 (intermediate-owner mass scarcity) KILLED as the bottleneck.**
Negative.md §3 forces intermediate owners to supply
$\Sigma_{\mathrm{mid}}\ge c'/K^2$ at shell $A=n^{1/4}$. Supply is not
scarce: each owner $b<A$ can own mid mass up to
$\log n/(Y^K\log2)$, so the required number of owners is
$\ge c'Y^K\log Y/(K\log n)$ and even placing them all at scale $\approx A$ their weight lower bound
is that divided by $A=e^{L/4}$ — negligible; counting/weight cannot
exclude it. Actual scaled diagnostic (literal $Y^K$–$A/Y^5$ band is empty
at reachable $Y$; using mid $(Y^2,X/Y]$, owners $<X$): $n=29\#\cdot10^{12}$,
$X=262144$: $\Sigma_{\mathrm{mid}}$ owned $=0.294$ of $0.298$ available,
intermediate ($b>Y^3$) part $0.1185$ from $506$ owners of total weight
$0.00868$, while shell selected weight $\times\log X=0.468$ persists.
Mass is supplied; it does not cover the rough targets. The gate is
coverage efficiency of residues $a\equiv b\pmod p$ against
$X^\theta$-rough targets, not owner mass. (Finite diagnostic only; the
asymptotic statement "intermediate mass $\ge c'/K^2$ is attainable at
bounded weight" is proved by the counting bound above, not by data.)

## COMPUTATIONAL exact shell decomposition (diagnostic parameters)

$\theta=0.38,\kappa=0.45,\delta=0.1,C=J=3$; target mass = harmonic mass of
rejected $X^\theta$-rough $d\in[X,2X)$ having a witness of the class
(union over witnesses; classes overlap). Owners censored at
$A_{\max}=\sqrt n$ (witnesses have $a(p)<2X\le A_{\max}$ in shown shells).

| $n$ | $X$ | sel$\cdot\log X$ | E1$\cdot\log X$ | E2$\cdot\log X$ | E3$\cdot\log X$ | unionE$\cdot\log X$ | $\log Q_k/\log n$ | owner $W$ |
|---|---|---|---|---|---|---|---|---|
| $29\#$ | 4096 | 0.494 | 0.008 | 0.222 | 0.046 | 0.265 | 17.3 | 0.064 |
| $29\#$ | 16384 | 0.494 | 0.008 | 0.260 | 0.026 | 0.283 | 65.5 | 0.077 |
| $31\#$ | 16384 | 0.487 | 0.007 | 0.284 | 0.025 | 0.306 | 61.7 | 0.065 |
| $31\#$ | 65536 | 0.483 | 0.008 | 0.311 | 0.009 | 0.323 | 227.9 | 0.091 |
| random $\sim6\cdot10^9$ | 16384 | 0.469 | 0.008 | 0.277 | 0.000 | 0.280 | 65.4 | 0.055 |
| $10^9+7$ | 4096 | 0.494 | 0.004 | 0.202 | 0.000 | 0.206 | 11.6 | 0.035 |

Owner-delay harmonic fractions, dyadic $P$ (primorial $31\#$):
root fraction $0.08$–$0.13$, E2 fraction $a(p)>5p$ is $0.55$–$0.67$
($P=256$–$16384$, uncensored part). E3 multiplicity (owners $>1000$,
$C=3$, censored at $\sqrt n$): max $3$, mean $0.21$.
Controls: positive (P1/P2 exact on $29\#$, $W(<\sqrt n)=1.965678$
reproduced), falsifier (K1 both constants, must-violate guards),
boundary ($n=10$ offset $5$ rejected; primorial prefix through $Y=7$).
Replay: `python3 flip_check.py` (also `-O`), PASS.

## OPEN — exact remaining flip, restated via P2

> **NL-E2.** For each fixed $C_0$,
> $\displaystyle\limsup_{\substack{n\to\infty\\ W(n)\le C_0}}
> \frac{E_2(n)}{\log\log n}=0$, where $E_2(n)$ is the harmonic mass of
> middle-shell $X^\theta$-rough targets, $(\log n)^A\le X\le n^\varepsilon$,
> having a witness $p>X^\kappa$ with $a(p)>Cp$,
> $C=(\log\log n)^{1/4}$; **or** the negative: explicit $n_j\to\infty$ with
> $\sum_{a\in B(n_j),\,Y_j<a<\sqrt{n_j}}1/a\le C_0$.

Status of the four routes: root fibre — P1/P3 proved, clean bound K1
killed, $\log n$ removal OPEN and equivalent to short-interval rough
upper bounds; deficient slab — K3 killed locally, actual form = NL;
global CRT compression — K2 killed standalone, live form = NL;
intermediate owner mass — K4 killed as bottleneck, coverage efficiency
OPEN. E1 (P4) and E3 are data-small but **not** proved $o(\log\log n)$;
claiming NL from E2 alone still requires those two bounds, which need
the same short-interval input. By P2, NL-E2 is a statement about
$C$ consecutive cofactors $M-j$ near $n/p$ each carrying an early-owned
prime factor, summed with load weights $1/[p\log(2+X/p)]$ over
$p>X^\kappa$, under $W(n)\le C_0$. That is the single lemma to attack
next; finer sieve constants, prime gaps $\ge21/40$, local charging,
compression ratios, and owner-mass counting provably will not flip it.
