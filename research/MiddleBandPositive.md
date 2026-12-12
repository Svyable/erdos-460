# Erdős 460, positive attack on the middle band

Written argument only. No resolution, no novelty claim, no Lean
certification. The classical linear sieve is quoted with its sharp
constants; everything else is proved or explicitly labelled a barrier.

## Verdict

No proof of $f(n)\to\infty$ pointwise, and no proof of selected-weight
divergence, follows from the known theorems below. What the positive
attack does prove is a sharp reduction:

> **Theorem (middle-band reduction).** Fix $1/3<\theta<\kappa<1/2$ and
> $0<\varepsilon<1/2$. Uniformly in $n$,
> $$W(n)+\sum_{\substack{X\ \mathrm{dyadic}\\(\log n)^A\le X\le n^\varepsilon}}
> C_X(\kappa)\ \ge\ c_{\theta,\kappa}\log\log n
> -O_{\theta,\kappa,A,\varepsilon}(\log\log\log n),$$
> where $W$ is the anchored selected weight and $C_X(\kappa)$ is the
> harmonic mass of rejected $X^\theta$-rough targets in $[X,2X)$ having
> a blocking prime $p>X^\kappa$. Moreover, on any sequence with
> $W(n)=O(1)$, all but $o(\log\log n)$ of that collision mass must come
> from three explicit exceptional witness classes E1/E2/E3 below.
> Hence a bounded-$W$ sequence exists only if exceptional collisions
> carry $\ge c\log\log n$ harmonic mass. That exceptional bound is the
> exact missing lemma, and it is **false in the local owner relaxation**
> (unique prime labels + height + activation support), so it must use
> the common-integer congruences $a(p)\equiv n\pmod p$ and greedy
> causality.

The obstruction is not slack in the sieve: at $\kappa=1/2$ the lower
supply and the medium-prime upper bound cancel at the leading constant
exactly. Direct rough counting in a shell is at sieve parameter $u=1$,
below the linear-sieve limit $2$.

## 1. Setup

Anchored convention: offset $0$ (mark $n$) is initially used; scan
$1\le a<n$, select $a$ iff $\gcd(n-a,n-b)=1$ for every earlier selected
$b$ (including $0$). $W(n)=\sum_{a\ \mathrm{selected}}1/a$.
Chojecki's $f(n)=\sum_{a<n,\,P^-(n-a)>a}1/a\le W(n)$, since a rough
offset shares no prime with any earlier mark (a shared prime divides
the offset difference, hence is $\le a$; for $b=0$ it divides $a$).
So $f\to\infty$ is sufficient, not necessary; we attack $W$ directly
via $\theta$-rough candidates, which are far more numerous.

Every prime $p<n$ has a unique owner $a(p)\ge0$: existence by scanning
$d=n-p$ (selected, or rejected by a witness dividing $p$, i.e. $p$
itself, owned earlier); uniqueness by pairwise coprimality. A blocking
witness for a rejected $d$ is a prime $p\mid n-d$ with $a(p)<d$, and
then $p\mid d-a(p)$, so
$$d\ge a(p)+p. \tag{gap}$$

Tail $a\ge n^\theta$ is $O_\theta(1)$ by the Selberg shell bound
(any pairwise coprime selection costs $O(1/\log X)$ per dyadic shell
$[X,2X)$; see `Escape.md`), and the primorial prefix kills only
$a=O(\log n)$. The middle $(\log n)^A\le a\le n^\varepsilon$ is decisive.

## 2. Sharp shell deficit

Fix dyadic $X$, $2X\le n$, $z=X^\theta$. Let $\mathcal R_X$ be offsets
$d\in[X,2X)$ with $n-d$ free of prime factors $\le z$ ($n-d=1$ allowed).
Partition the band $z<p\le X^\kappa$ by activity:
$$U_X=\{p:\ z<p\le X^\kappa,\ a(p)+p\ge 2X\},\qquad
B_X=\text{band}\setminus U_X.$$
By (gap), a prime in $U_X$ cannot block any $d\in[X,2X)$. Let
$N_X(p)=\#\{d\in\mathcal R_X:p\mid n-d\}$, $S_X$ the selected offsets
in $[X,2X)$, and $\mathcal K_X$ the rejected $d\in\mathcal R_X$ having
a witness $p>X^\kappa$. Every $d\in\mathcal R_X$ is selected, in
$\mathcal K_X$, or hit by an active band prime (its witness exceeds
$z$, and if $\le X^\kappa$ it is active by (gap)). Hence
$$|S_X|+|\mathcal K_X|\ge |\mathcal R_X|-\sum_{p\in B_X}N_X(p)
=|\mathcal R_X|-\sum_{z<p\le X^\kappa}N_X(p)+\sum_{p\in U_X}N_X(p).
\tag{1}$$

**Quoted input (linear sieve, sharp constants).** For an interval of
length $H$, sifting primes $\le z$, level $D=H/(\log H)^B$ ($B>3$
fixed), $s=\log D/\log z$ in a compact subset of $(1,\infty)$,
$V(z)=\prod_{p\le z}(1-1/p)$:
$$HV(z)\bigl(f(s)-o(1)\bigr)\le S\le HV(z)\bigl(F(s)+o(1)\bigr),$$
uniformly in interval location, where for dimension one
$f(s)=2e^\gamma\log(s-1)/s$ ($2\le s\le4$), $F(s)=2e^\gamma/s$
($1<s\le3$), and $f(s)=0$ for $s\le2$
(Friedlander–Iwaniec, *Opera de Cribro*, Thm 11.12; Tao's linear-sieve
notes). Also $V(z)=(e^{-\gamma}+o(1))/\log z$ (Mertens).

Apply with $H=X$, $s\to1/\theta\in(2,3)$:
$$|\mathcal R_X|\ge\bigl[2\log\tfrac{1-\theta}{\theta}-o_\theta(1)\bigr]
\frac{X}{\log X}. \tag{2}$$
For band $p$, cofactors $(n-d)/p$ lie in an interval of length
$H=X/p+O(1)\ge X^{1-\kappa}$, still $z$-rough. With
$u=\log p/\log X\in[\theta,\kappa]$, $s\to(1-u)/\theta\in(1,2)$
(using $\theta>1/3$, $\kappa<1-\theta$), the upper bound gives
$$N_X(p)\le\bigl[2+o_\theta(1)\bigr]\frac{X}{p\log(X/p)},
\qquad\text{uniformly in }n,p. \tag{3}$$
By Mertens' prime harmonic sum and partial summation,
$$\sum_{z<p\le X^\kappa}\frac1{p\log(X/p)}
=\frac1{\log X}\Bigl[\int_\theta^\kappa\frac{du}{u(1-u)}+o(1)\Bigr]
=\frac{\log\frac{\kappa}{1-\kappa}+\log\frac{1-\theta}{\theta}
+o(1)}{\log X}. \tag{4}$$
Insert (2)–(4) in (1), divide by $2X$ (each offset has weight
$\ge1/(2X)$), writing $W_X$, $C_X(\kappa)$ for the harmonic masses of
$S_X$, $\mathcal K_X$:
$$\boxed{\;W_X+C_X(\kappa)\ge
\frac{\log\frac{1-\kappa}{\kappa}
+\displaystyle\sum_{p\in U_X}\frac1{p\bigl(1-\frac{\log p}{\log X}\bigr)}
-o_{\theta,\kappa}(1)}{\log X}\;}\tag{SD}$$
The missing-prime term is $\ge0$; the baseline
$\log\frac{1-\kappa}{\kappa}>0$ iff $\kappa<1/2$. Summing dyadic
$X\in[(\log n)^A,n^\varepsilon]$ ($\sum 1/\log X$ over dyadic $X$ is
$\asymp\log\log n-O(\log\log\log n)$) gives the Theorem's inequality.
Note (SD) is a statement about $\theta$-rough targets, not rough ones:
at $\kappa\to1/2$ the baseline vanishes — this is the exact
cancellation, not an artefact of crude constants.

## 3. Charging: regular witnesses are $o(\log\log n)$

**Load lemma.** Fix $\delta>0$ small. A prime $p$ with
$X^\kappa<p\le X^{1-\delta}$ blocks $\theta$-rough targets in shell
$X$ of harmonic mass $\le C_\theta/[p\log(2+X/p)]$, and summed over
dyadic shells $\le C_\theta(1+\log(1/\delta))/p$.

*Proof sketch.* Cofactors form an interval of length $H\le X/p+1$,
$X^\theta$-rough, hence $w$-rough for $w=H^{1/5}\le X^\theta$
($p>X^\kappa$, $\theta>1/3$). Selberg upper bound (self-contained in
`Escape.md`): count $\le H/\log w+w^2=O(H/\log H)$ for $H$ large,
trivial otherwise; divide by $X$. Summing shells:
$t=\log(X/p)$ runs dyadically from $\ge\frac{\delta}{1-\delta}\log p$
to $\le(\kappa^{-1}-1)\log p$; $\sum 1/t=O(1+\log(1/\delta))$ when
$\delta\log p\to\infty$. $\square$

Classify each witness $(a=a(p),p)$ in a middle shell
($L=(\log n)^A\le X\le n^\varepsilon$, $A\kappa>2$), with
$C=J=(\log\log n)^{1/4}$, $\delta=(\log\log n)^{-1/4}$,
$Q=(\log n)^2$:

- **E1:** $p>X^{1-\delta}$ (short quotient interval, length $<X^\delta$);
- **zero:** $a=0$; **high-ratio:** $p>aQ$;
- **E2:** $a>Cp$ (delayed acquisition; after high-ratio removal,
  $a/Q\le p<a/C$);
- **E3:** owner $a$ has $>J$ prime factors $q>L^\theta$ with $a\le Cq$
  (growing multiplicity of comparable primes; then
  $(a/C)^{J+1}\le n$, so $a<Cn^{1/(J+1)}$, subpolynomial);
- **regular:** otherwise.

Regular mass: at a regular owner, witness primes satisfy $p>L^\kappa$,
$a\le Cp$, and are counted in the multiplicity, so
$\sum_{p\ \mathrm{reg.\ at}\ a}1/p\le CJ/a$; by the load lemma total
regular mass $\le C_\theta(1+\log(1/\delta))CJ\,W(n)
=O\bigl((\log\log n)^{1/2}\log\log\log n\cdot W(n)\bigr)$.
Zero-owner mass: $p\mid n$, $p>L^\kappa$, crude load $O(\log n/p)$,
$\sum_{p\mid n}1/p\le\omega(n)/L^\kappa$, total $o(1)$ for $A\kappa>2$.
High-ratio mass: per owner $\sum1/p\le(\log n/\log L^\kappa)/(aQ)$ by
height ($\prod_{p\mid n-a}p\le n$), total
$O\bigl((1+\log(1/\delta))\log n\,W/(Q\log L)\bigr)=o(1)$ if $W=O(1)$.

**Corollary.** If $W(n)=O(1)$ along a sequence, the union of targets
having an E1/E2/E3 witness carries $\ge c_{\theta,\kappa}\log\log n
-o(\log\log n)$ harmonic mass; some class carries $\ge(c/3)\log\log n$
infinitely often. Contrapositively, exceptional mass
$=o(\log\log n)$ uniformly on $\{W\le C\}$ for each fixed $C$ implies
$W(n)\to\infty$.

## 4. Exact obstructions / why known theorems don't close it

**(a) Rough shells are below the sifting limit.** A rough offset in
$(A,2A]$ needs $P^-(n-a)>a\asymp A$ in an interval of length $A$:
sieve parameter $u=\log A/\log A=1<2$, $f(u)=0$. Residue data alone
cannot force one: residues $n\equiv1\pmod2$, $n\equiv0\pmod p$ for odd
$p\le2A$ kill every $a\in(A,2A]$ except possibly a power of two
($a$ odd: $2\mid n-a$; $a$ even, not a power of two: an odd prime
$p\mid a$ also divides $n-a$). But this forces $n$ to be an odd
multiple of all odd primes $\le2A$, so $\log n\ge\theta(2A)-\log2
=(2+o(1))A$, i.e. $A\le(\tfrac12+o(1))\log n$: the covering mechanism
exists combinatorially and is killed in the middle only by CRT height.
Any middle-band covering of all shells simultaneously is a sparse CRT
representative: exceptional primes in a slab with reciprocal mass
$\gg1/k$ have $\log\prod p\gg(\log n)^{A\kappa}/k\gg\log n$, yet their
simultaneous residue is exactly the small integer $n$
(`research/GlobalCRTObstruction.md` in the 460 repo). No known theorem
excludes such compression for this greedy schedule.

**(b) Sharp cancellation at $\kappa=1/2$.** In (SD) the baseline is
$\log\frac{1-\kappa}{\kappa}$; if every medium prime is active
($U_X=\varnothing$) and $\kappa=1/2$, supply (2) and blocker capacity
(3)–(4) have identical leading constants. Improving sieve constants
cannot help; one must show medium primes are often inactive
(missing mass in (SD)) **or** control large-prime collisions
$C_X(\kappa)$, $\kappa\ge1/2$. These compensate each other exactly.

**(c) Prime/semiprime deadlines don't activate the middle.**
Exact deadline: if $n-d=pq$, $q>d$, then $a(p)\le d$ (else $d$ selected
acquires $p$, or is blocked by $q$ with $q\mid d-a(q)$, impossible).
Baker–Harman–Pintz (2001): a prime lies in $[x-x^{21/40},x]$ for large
$x$. Applied at $x=n/p$ this gives, for fixed $\eta>0$ and
$p\le n^{19/59-\eta}$, $a(p)\le2n^{21/40}p^{19/40}$ for large $n$.
Activation in shell $X$ needs $a(p)<2X$; for $X\le n^\varepsilon$,
$\varepsilon<21/40$, the BHP deadline is larger than the shell, so it
removes no inactive prime from $U_X$ in the decisive range. Prime
marks alone also cannot drive divergence via known lower bounds: BHP
gives one prime in $[n-n^{21/40},n]$, weight $\ge n^{-21/40}$,
negligible; the $\log\log n$ must come from rough composites
(semiprimes and beyond), i.e. exactly the $\theta$-rough supply above.

**(d) Local charging is provably insufficient.** There is an abstract
owner schedule — disjoint prime labels grouped $J_P\asymp\log N/\log P$
per owner at offset $a\asymp P$, product $\le\sqrt N$, total owner cost
$O(1/(\log\log\log N)^2)$ — saturating the exceptional capacity on
essentially all slabs (`GlobalCRTObstruction.md` §§1–3). So uniqueness,
height, and activation support together cannot prove the missing
lemma; the congruences $n\equiv a(p)\pmod p$ for one common $n$, plus
the causal covering of rejected targets, are essential and unused by
pure charging.

## 5. Next lemma (single flip point)

> **NL.** For the parameters of §3 and each fixed $C$,
> $\displaystyle\limsup_{\substack{n\to\infty\\W(n)\le C}}
> \frac{E(n)}{\log\log n}=0$, where $E(n)$ is the harmonic mass of
> middle-shell $\theta$-rough targets having an E1/E2/E3 witness.

By §2–§3, NL $\Rightarrow W(n)\to\infty$; by the Corollary, NL is also
necessary given those reductions, so NL must be proved from the
common-integer structure — e.g. a root-fibre bound in the prime-descent
forest (delayed $p$ has a parent $q<p$ blocking its first hit
$r_p=n\bmod p$; roots are early, $a(p)=r_p\le p$), or a deficient-slab
theorem: slabs with exceptional capacity $<c/k$ carry divergent
$1/(k\log k)$ measure. Either would flip the outcome; finer sieve
constants, prime gaps at exponent $\ge21/40$, and local owner budgets
provably will not.

## 6. Lean formalizability

- **Finite/exact (formalizable now, some already in repo):** rough
  forced, owner existence/uniqueness, (gap), semiprime deadline
  (`TauDeadline.lean`: `semiprime_large_cofactor_deadline`,
  `owner_cover_dual`), shell cover identity (1), primorial shell
  covering in §4(a) (height via Chebyshev $\theta$ bounds), charging
  algebra of §3 given the load lemma as hypothesis.
- **Analytic inputs (not in Mathlib):** sharp linear sieve $f/F$
  constants, Mertens product and prime harmonic asymptotics in the
  uniformity used, BHP prime gaps. Selberg upper shell is partially
  available (TauCeti port in repo) but without sharp constants.
- **Honest Lean target:** a conditional reduction theorem —
  assume (SD)-supply and load bounds as named hypotheses, prove
  $W(n)+E(n)\ge c\log\log n-O(\log\log\log n)$ and
  NL $\Rightarrow$ `Tendsto W atTop atTop` — zero sorry, standard
  axioms, explicitly labelled conditional. An unconditional Lean proof
  of divergence would require formalizing the linear sieve with sharp
  constants **and** proving NL, which is the open mathematics.

## Sources

Erdős Problems #460 thread (statement, Chojecki $f(n)$, average
$\gg\log\log N$, pointwise open): https://www.erdosproblems.com/forum/thread/460 ·
Baker–Harman–Pintz, *The difference between consecutive primes II*,
Proc. LMS 83 (2001), https://doi.org/10.1112/plms/83.3.532 ·
Friedlander–Iwaniec, *Opera de Cribro*, Thm 11.12 (linear sieve $f,F$) ·
Repo notes: `Escape.md` (Selberg shell, primorial prefix),
`erdos-cook/erdos-460/research/HalfScaleAcquisitionDeficit.md` (SD),
`LongRangeCollisionBudget.md` (E1/E2/E3), `GlobalCRTObstruction.md`
(relaxation barrier, CRT height), `SemiprimeDeadlines.md` (BHP deadline).
