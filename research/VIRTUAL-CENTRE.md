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
