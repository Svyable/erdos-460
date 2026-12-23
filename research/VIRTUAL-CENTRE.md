# The virtual-centre carrier

**Scope.** The finite translation and greedy transfer below are formalized
against the original finite greedy definition. The analytic carrier and
upper-bound obstructions are written proofs using classical sieve estimates;
they are not yet Lean endpoints. Neither original pointwise divergence
question is resolved.

Let (K=\log n), (Z=K^{1/4}), and (M) be the primorial of the primes
through (Z). Put (c=n\bmod M). For an odd prime (p>Z), take
(a=c+p<n). The actual translate is
$$
n-a=M\lfloor n/M\rfloor-p.
$$
Every prime dividing the wheel divides this translate if and only if it
divides (p). Hence none of the primes through (Z) can block the probe,
no matter which earlier offset owns them. This is a virtual centre, not
an assertion that (c) belongs to the greedy set.

## Written analytic lemma: every fixed polylogarithmic owner prefix can be avoided

Fix (C>0), (R=K^C), (Y=K^{C+3}). Round cutoffs to integers.
On dyadic intervals (X<p\le 2X) with
(\exp(\sqrt K)\le X\le n/8), we have (c\le\exp(O(Z))=o(X)).
Sift the source primes by excluding the nonzero residue (n-c\bmod q)
for every prime (Z<q\le Y). A zero residue excludes no prime in the
interval. The fundamental lemma applied to the primes, with level
(D=X^{1/3}), sifting probabilities (g(q)=1/(q-1)) on the excluded
classes and zero elsewhere, gives a uniform lower bound. Indeed
(\log D/\log Y\to\infty); the sieve weights have absolute value at
most one, and for each squarefree supported modulus there is exactly
one reduced residue by CRT. Bombieri–Vinogradov bounds the total error
by (O_A(X/(\log X)^A)). Mertens estimates give
$$
V\gg\frac{\log Z}{\log Y}\asymp \frac1{C+3}.
$$
All retained translates have least prime factor greater than (Y).

An early selected owner at offset (b\le R), including the anchor, has
at most (K/\log Y) prime divisors greater than (Y). Across the at most
(R+1) such owners their reciprocal mass is
(\ll (R+1)K/(Y\log Y)). For (Y<q\le\sqrt X), Brun–Titchmarsh
bounds the count of source primes blocked by such a label by
(O(X/(q\log X))) (if the residue is zero, none are blocked except possible
(p=q), which cannot occur here). For (q>\sqrt X), use the elementary
count \(O(\sqrt X+1)\) per label, with at most
((R+1)K/\log 2) labels. Both losses are negligible compared with
(XV/\log X). Thus uniformly for sufficiently large actual (n), the
sources surviving all early owners have reciprocal offset mass
(\gg_C\log\log n). Summing dyadic (1/\log X) from the stated lower
to upper endpoint supplies the last factor.

The same proof allows (C=C(n)=o(\log K)), (C\ge1), giving
(\gg\log K/(C+3)\to\infty). It avoids all earlier selected owners up
to any fixed power of \(\log n\), and even these larger cutoffs. The
constants in the sieve are absolute since the dimension bound is uniform.

Inputs: Kevin Ford, [Sieve Methods lecture notes](https://ford126.web.illinois.edu/sieve2023.pdf),
Theorems 2.7, 3.4, 3.6, and Mertens/PNT. No conjectural prime-pair
estimate is used. The above analytic inputs and their specialization
are not claimed to be imported theorems in this formalization.

## Exact greedy transfer

For every finite source set the weight of its accepted probes is at most
the original selected reciprocal weight, by injectivity of the translated
probe map. A rejected probe that avoids the early owners must possess a
later owner at an offset in \((R,a)\), with a common prime >Y. Therefore,
if the full original sum has a bounded subsequence, the rejected part
of the new carrier on it has divergent mass in this late-owner regime.
This is the remaining transfer problem, not a proof that the divergent
carrier is selected.

## Why this is not a proof of rough divergence

The rough sum has a real additional obstruction. For a fixed nonnegative
shift (c<n), a claimed rough offset (a=c+p) must both have (p) prime
and (n-c-p) free of all primes through (a). On a dyadic interval sieve
the two linear forms to (X^{1/4}), skipping the prime 2. They have two
forbidden classes except for primes dividing (n-c). The upper sieve
and Mertens bound the count by
$$
\ll \frac{X}{(\log X)^2}\frac{n-c}{\varphi(n-c)} + X^{1/4}\log X.
$$
The classical bound (m/\varphi(m)\ll\log\log(n+3)) for (1\le m\le n)
then gives (o(1)) total rough mass from any one such nonnegative shift
per dyadic band with (p\ge\exp(\sqrt{\log n})), uniformly in the
choice of the shift. It cannot establish pointwise rough divergence.
The exact original rough target remains a separate wall.


## Whole-integer carrier (stronger mass; written analytic proof)

Discard the source-prime condition entirely. Fix \(K=\log n\), \(R=\lfloor K^C\rfloor\) for fixed \(C>0\), \(Y=K^{C+3}\). Use dyadic bands \(X\le a<2X\) inside
\([\exp(K^{1/3}),\exp(K^{1/2})]\), so every probe is at the same actual endpoint, well below \(n^\varepsilon\) for every fixed positive \(\varepsilon\).

First sieve out **all** primes \(q\le Y\) from \(n-a\). The fundamental lemma of the one-dimensional sieve (Ford, *Sieve methods lecture notes*, §3) applies to the interval directly: for squarefree \(d\), the divisible count is \(X/d+O(1)\); sieve level \(D=X^{1/2}\) makes the total remainder \(O(D)\). Since \(\log D/\log Y\to\infty\), the lower bound is \(\gg X/\log Y\), uniformly in \(n\) and the displayed bands. No prime distribution in arithmetic progressions or BV is required.

There are at most \((R+1)K/\log Y\) distinct primes \(q>Y\) dividing actual earlier owners \(n-b\) with \(b\le R\), including the anchor. Their reciprocal sum is at most \((R+1)K/(Y\log Y)\). Removing their residue classes eliminates at most
\[
X\frac{(R+1)K}{Y\log Y}+\frac{(R+1)K}{\log Y}=o(X/\log Y)
\]
offsets. The surviving candidate mass per band is therefore \(\gg 1/\log Y\). Summing all such bands proves a lower bound \(\gg_C \sqrt{\log n}/\log\log n\) entirely at subpower offsets. Using bands from \(\exp(\sqrt K)\) to \(n/8\) instead gives \(\gg_C K/\log K\), stronger than the restricted prime-source carrier. This is a classical sieve consequence, not a priority claim.

**Label-wallet necessary condition.** Let \(T=\exp(\sqrt K)\). If the full greedy mass stays bounded by a fixed \(B>0\), the rejected portion of this subpower carrier still has mass \(\gg_C\log T/\log Y\). Every rejected probe has an actual earlier owner \(b>R\) and a common prime \(q>Y\), by the finite endpoint `late_blocker_cutoff`. Since \(q\mid a-b\), write \(a=b+jq\), \(j\ge1\); since \(q\mid n-b\), put \(m=(n-b)/q\). The candidate cutoff condition forces \(m-j\) free of primes through \(Y\), and \(1/a\le1/(qj)\). A uniform elementary upper sieve on integer intervals in \(j\), with cutoff \(\min(Y,J^{1/8})\) on dyadic \(J\le j<2J\), bounds the sum per label by
\[
\frac{O(1)}q\left(1+\log\log Y+\frac{\log T}{\log Y}\right)
\ll \frac{\log T}{q\log Y}.
\]
Indeed the smaller dyadic intervals contribute \(O(1/\log(2J))\) each and larger ones \(O(1/\log Y)\); summable remainder terms can be absorbed. Distinct selected translates are coprime, so each label belongs to at most one owner. Summing this bound over the distinct labels of *actual* owners with \(R<b<T\) and \(Y<q<T\), even with overlaps, proves that their reciprocal-label mass is bounded below by an absolute positive constant for sufficiently large bounded-mass endpoints. In particular they contain \(\gg Y\) distinct labels and \(\gg Y\log Y/K\) distinct actual late owners. This is a necessary condition, not a lower bound on their reciprocal *owner* mass. It does not prove (i) or (iii). The latter still requires roughness relative to \(a\), rather than to \(Y\).

The two new finite endpoints dispense with all prime-source assumptions; the analytic estimates above are written only. Source: [Ford's sieve notes](https://ford126.web.illinois.edu/sieve2023.pdf). Exact-head CI is required for the additional Lean declarations.


## Moving shell cut and two-budget pincer (written)

Fix real parameters \(0<\delta<1/2\), \(0<u<v<1\). For each dyadic shell
\(X\le a<2X\) inside \([\exp(K^u),\exp(K^v)]\), use
\(Y=X^\delta\) and \(R=\lfloor Y/K^2\rfloor\).
The lower linear sieve at \(D=X/(\log X)^4\) has
\(s=\log D/\log Y\to1/\delta>2\); its uniform lower bound is
\(\gg_\delta X/\log X\) with remainder \(O(D)\).
As above, remove the at most \((R+1)K/\log Y\) labels of actual
owners at \(b\le R\); their deletion costs at most
\[
 (X/Y+1)(R+1)K/\log Y=o(X/\log X).
\]
Thus the carrier avoids every owner through \(a^{\delta'}\) for any
fixed \(\delta'<\delta\), eventually uniformly in the shells.
Its total reciprocal mass grows as \(\gg_\delta(v-u)\log K\).
The transfer again holds at the original endpoint, not a CRT lift.

If the actual greedy mass is \(\le B\), write \(c_\delta>0\) for a
uniform carrier count constant. Shells accepting at least
\(c_\delta X/(2\log X)\) candidates have total shell weight
\(\sum 1/\log X\le4B/c_\delta\). In all other shells at least that
many candidates are rejected. A label \(Y<q<2X\) blocks at most
\(X/q+1\le3X/q\) offsets; hence the real late labels on each such
shell have reciprocal sum \(\gg_\delta1/\log X\), cardinality
\(\gg_\delta X^\delta/\log X\), and belong to
\(\gg_\delta X^\delta/K\) distinct earlier actual owners.

There is a sharper medium versus near-shell label cut. Fix
\(0<\varepsilon<1-\delta\). For \(q\le X^{1-\varepsilon}\), the
progression \(a=b+jq\) has \(j\)-interval length \(L=X/q\ge X^\varepsilon\).
Since \(q\mid n-b\), its candidate quotient \((n-b)/q-j\) has no
prime divisor through \(Y\). The upper sieve in the quotient interval
with cutoff \(z=\min(Y,L^{1/8})\) bounds this label's count by
\(O_{\delta,\varepsilon}(X/(q\log X))\): indeed
\(\log z\ge\min(\delta,\varepsilon/8)\log X\), and the usual
\(O(L^{1/2})\) remainder is absorbed. Larger labels have the crude
count \(3X/q\). Consequently each shell with sufficiently many
rejected candidates forces at least one of
\[
 \sum_{Y<q\le X^{1-\varepsilon}}\frac1q
   \gg_{\delta,\varepsilon}1,\qquad
 \sum_{X^{1-\varepsilon}<q<2X}\frac1q
   \gg_\delta\frac1{\log X},
\]
where both sums range only over distinct actual late blocker labels
for that shell. This strengthens the raw label-count bound without
requiring disjoint owner sets across shells. It is not an owner-cost
bound: an actual selected offset can exceed its label. Proving a
cross-shell charge to \(\sum_b1/b\), or producing a genuine bounded
subsequence, remains the exact mathematical wall.

Classical sieve input: [Tao's linear sieve notes](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)
and the Ford notes cited above. Only the finite greedy transfer is
a Lean statement; the shell estimates and the pincer are written.


## Backward reflection of a late wallet (finite interface and written sieve cut)

Let \(Q\) be any finite set of primes all of whose actual selected
owners occur at offsets at least \(L\). If \(a<L\) and some \(q\in Q\)
divides \(n-a\), then \(a\) cannot be selected: this would consume a
prime that belongs to a strictly later selected translate. If this
candidate also avoids early owners and primes through \(Y\),
the earlier blocking label supplied by the exact greedy rule is
**outside all of \(Q\)**, by pairwise coprimality of selected
translates. The Lean endpoint is \(\texttt{late_pool_reflection}\)
and uses the original greedy predicate. An anchor condition is
essential: at \(n=40,a=2\), the translate 38 shares 19 with the
future owner at 21, but its rejection is entirely paid by the anchor
prime 2, not a positive earlier selected offset.

Here is a written analytic application that does not multiply-count
probes shared by delayed labels. Fix \(0<\kappa<\theta<1/2\),
\(0<\zeta<\min(\kappa,(1-\theta)/2)\). Let
\(Q\subseteq[X^\kappa,X^\theta]\) with all its owners at offsets at
least \(L>2X\), and put \(S=\sum_{q\in Q}1/q\), \(Y=X^\zeta\).
For each \(q\in Q\), count hits in \(X\le a<2X\) with \(q\mid n-a\)
and \(n-a\) free of primes through \(Y\).
By the lower linear sieve on the quotient interval of length \(X/q\),
the count is \(\gg X/(q\log X)\). Indeed \(q>Y\) and
\(\log(X/q)/\log Y\ge(1-\theta)/\zeta>2\).
For two distinct labels their paired quotient interval has length
\(X/(qq')\ge X^{1-2\theta}\). The upper sieve at
\(\min(Y,(X/(qq'))^{1/8})\) bounds their common hits by
\(O_{\theta,\zeta}(X/(qq'\log X))\).
Therefore, if \(d(a)\) counts incident late labels among these hits,
\[
 \sum_a d(a)\gg X S/\log X,\qquad
 \sum_a d(a)^2\ll X(S+S^2)/\log X.
\]
Cauchy–Schwarz gives at least
\(\gg X S/((1+S)\log X)\) **distinct** backward hits.

In the earlier subpower shell range, delete owners through
\(R=\lfloor Y/K^2\rfloor\) as above. The cost is
\(O(X/(K\log X))\) (with the exponentially small rounding term).
Thus if \(S/(1+S)\gg 1/K\), in the sense that the ratio tends
to infinity, the surviving reflected mass per shell is
\(\gg S/((1+S)\log X)\). Every one of these hits is rejected
without using any label from \(Q\); each has a real earlier
positive owner at \(b>R\).

A second, cross-wallet sieve strengthens the charge. Fix
\(0<\varepsilon<1-\theta-\zeta\) and \(0<\varepsilon'<\theta+\varepsilon\).
Divide the new blocker labels \(r\notin Q\) into three classes:
\[
 Y<r\le X^{1-\theta-\varepsilon},\quad
 X^{1-\theta-\varepsilon}<r\le X^{1-\varepsilon'},\quad
 X^{1-\varepsilon'}<r<2X.
\]
If the first class covers at least one third of the reflected hits,
use \(qr\le X^{1-\varepsilon}\) and the same quotient upper sieve on
the two distinct labels. Its capacity is
\[
 O(X S T_1/\log X), \qquad T_i=\sum_{r\text{ in class }i}1/r .
\]
In the second class discard the condition of meeting \(Q\) and
upper-sieve the single label progression, giving capacity
\(O(XT_2/\log X)\). In the third class use the elementary
count \(3X/r\), giving capacity \(O(XT_3)\).
At least one class must cover at least a third of the reflected hits.
Consequently at least one of
\[
 T_1\gg\frac1{1+S},\qquad
 T_2\gg\frac{S}{1+S},\qquad
 T_3\gg\frac{S}{(1+S)\log X}
\]
holds. The constants depend only on the fixed exponents. In
particular a tiny delayed wallet with \(1/K=o(S)\) can require
a much larger **disjoint** earlier wallet if it is blocked in the
first class. This applies at the same endpoint and every earlier
shell satisfying the scale and ownership premises; it is not a
statement that all late labels satisfy those premises.

This is the backward analogue of the forward carrier, with the
earlier owner pool separated exactly. It neither proves that the
first branch must occur nor excludes reuse of one earlier wallet
for many later ones. Charging the actual earlier owner offsets
across scales remains the wall. The sieve and Cauchy–Schwarz
argument above are written, not new Lean analytic prerequisites;
the finite reflection is the certified target. Classical input
and cutoff choices are as in the Ford/Tao references above.
