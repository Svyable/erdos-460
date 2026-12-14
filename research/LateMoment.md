# Late greedy weight inside rare exchange families

**Erdős 460 · strict anchored scan · written proof with a Lean finite comparison**

At the same endpoint $n$, offset 0 is selected for free. Visit $1\le d<n$
in order and accept $d$ if $n-d$ is coprime to every previously accepted
mark. Write $W_n[A,B]$ for the sum of $1/d$ over accepted offsets in
$[A,B]$. No restart is allowed at $A$. All logarithms are natural.
Write $c_0=e^{-\gamma}$ where $\gamma$ is Euler's constant.

## 1. Result for the original scan

Take $M$ successive terms $n_i=r+qi$, $0\le i<M$, of any positive
integer progression. Put $Y=\log M$, $T=\log Y$, and assume
$\log q\le Y^2$. Fix $0<\eta<1$. Uniformly for large $M$, take

$$
 y=Y^4,\qquad A=\lceil Y^8\rceil,\qquad
 9T\le Z\le Y^{1-\eta},\qquad B=\lfloor e^Z\rfloor<r.
$$

There are absolute $c,C>0$ such that outside a proportion at most

$$
 \boxed{\exp\left(-c\frac{Y}{Z}\log(2+T/\log Z)\right)}
 \tag{1}
$$

of these terms one has

$$
 \boxed{\left|W_n[A,B]-c_0\log\frac{Z}{8T}\right|\le C.}
 \tag{2}
$$

The start $r$ has no upper bound. The exceptional set may depend on the
progression and the window. Section 4 gives a more accurate prediction
using the small-prime residues of the individual endpoint.

**Bounded endpoints.** For any fixed $D>0$, take $Z=b_D T$ with $b_D$
a sufficiently large constant. The late window by itself contributes
more than $D$ except for a proportion at most
$\exp(-c_D Y\log T/T)$. In particular this bounds the proportion with
*total* cost at most $D$ on $(X/2,X]$, with $Y=\log X+O(1)$.
The bound allows infinitely many exceptional endpoints.

**Rare families.** For any fixed $0<\alpha<1$ and $K>0$, take any subset
of the progression of relative size at least $\exp(-K Y^\alpha)$.
Put $Z=\lambda Y^{1-\alpha}$ with a sufficiently small fixed
$\lambda>0$ depending on $K$. Apply (1) with $\eta=\alpha/2$.
Even *inside that subset*, all but a proportion $\le e^{-Y^\alpha}$
satisfy

$$
 W_n[A,B]=c_0\big((1-\alpha)\log Y-\log\log Y\big)+O_K(1).
 \tag{3}
$$

This holds for adversarial selection after seeing the scan. Divide the
absolute exception count by the family size and use $c\log 2/\lambda>K+1$.

## 2. What this says about large exchanges

In [SharedPrimeBudget.md](SharedPrimeBudget.md), the threshold is
$\sum_{p\le D}1/(p+1)-1$ for $D=\lfloor(\log X)^\alpha\rfloor$.
The lower construction there supplies at least
$X\exp(-(1+o(1))D)$ endpoints in $(X/2,X]$ in the logarithmic sense.
Only that lower estimate is needed. The whole family has relative size
at least $\exp(-2Y^\alpha)$ for large $X$, taking $M$ to be the number
of integers in this interval. Formula (3) applies even if we allow
unlimited additional blockers. No independence between gains and late
weight is assumed. For $\alpha=1/2$ the leading coefficient is
$e^{-\gamma}/2$ on $\log\log X$.

There is also a statement at the actual near-maximum scale, where that
counting argument alone runs out. Let $0<\delta<1$ be fixed,
$P=\lfloor(1-\delta)\log X\rfloor$, and $q=\prod_{p\le P+1}p$.
Use **only** the progression $n=1+qi$ in $(X/2,X]$, so that
$M=X^{\delta+o(1)}$ by the prime number theorem. On every such endpoint
the only selected offsets up to $P+1$ are 1 and 2. Indeed every
$3\le d\le P+1$ has a prime factor of $d-1$ dividing $n-1$.

The singleton construction inserts $1+p$ for $p\le P$. Each inserted
mark has just $p$ among primes through $P+1$. A common prime with $n$
would divide $1+p$, and a common prime between two inserted marks would
divide their difference. Both are impossible. Each extra lost greedy
offset costs at most $1/\ell$ for some prime $\ell>P+1$ dividing an
inserted mark, since its distance from that insertion is at least $\ell$
and the insertion is smaller than $\ell$. Different losses use distinct
primes. Averaging over the $M$ consecutive multipliers costs at most
$$
 \pi(P)\sum_{P+1<\ell\le X,\ \ell\ \mathrm{prime}}
 (\ell^{-2}+1/(M\ell))=O(1/\log^2 P)+o(1).
$$
Thus on a proportion tending to one the net gain is
$\sum_{p\le\log n}1/(p+1)-1+o(1)$. At these same endpoints, outside a
further vanishing proportion, the late weight has leading coefficient
arbitrarily close to $c_0$ on $\log\log X$ by taking $Z=Y^{1-\eta}$.
For each fixed $a$, the window may be started beyond $(\log X)^a$ by
increasing 8 to any fixed $a'>\max(a,8)$ and adjusting the center.
The proof below works unchanged once $Z>(a'+1)T$.

This last result is relative to the specified progression. It does not
describe all near-maximum exchanges at scale $\log X$.

## 3. A predictor that moves with the endpoint

Use either of two cutoffs $z_d=d$ or $z_d=d/(\log d)^2$ on $[A,B]$.
Both exceed $y$ here. Write $I_d(n)$ for avoidance of $n\equiv d\pmod p$
at every prime $p\le z_d$. Put
$$
 F_d=\{p\le z_d:p\le y\ \text{or}\ p\mid q\},\quad
 U_d(n)=\prod_{p\in F_d}{\bf1}_{p\nmid n-d}
         \prod_{p\le z_d,\ p\notin F_d}(1-1/p).
$$
Primes in products are always distinct. Define
$R=\sum_{d=A}^B(U_d-I_d)/d$ and $H=\sum_{d=A}^B 1/d\le 2Z$.
The comparison distribution chooses a uniform independent residue at
every prime through $B$ outside $q$ and fixes those dividing $q$ at $r$.
It is an auxiliary probability space. The progression is never assumed
uniform on this enormous period.

Condition on all small residues through $y$ in this model. The conditional
mean of $R$ is exactly zero. Changing a single remaining prime $p$ affects
at most two residue classes of offsets $d\ge p$. Each has reciprocal
sum at most $(1+\log B)/p$ by ordering its members. The sum of squared
changes is $O(Z^2/y)$. The bounded differences inequality and integration
of its two-sided Gaussian tail give for every even $k\ge2$
$$
 (\mathbb E_* |R|^k)^{1/k}\le C_1\sqrt{k}\, Z/Y^2. \tag{4}
$$
The estimate is uniform in the conditioning, so it holds after averaging.
A fixed deterministic center in this step would leave a bias whose
$k$th power can be too large.

## 4. The deterministic part of the prediction

Write $V(u)=\prod_{p\le u}(1-1/p)$ and
$m_d=\prod_{p\le y}{\bf1}_{p\nmid n-d}$. Uniformly in $n$,
$$
 \sum U_d(n)/d=\sum m_d V(z_d)/(d V(y))+O(Z/Y^2).
$$
Indeed the extra pinned primes have reciprocal sum at most
$\log q/(y\log y)$. Deleting their probability factors incurs at most
a constant times this sum per row. Their forbidden rows have total
weight at most $(1+Z)$ times that same sum, since $p\le z_d\le d$.

Here are details of the classical input to this written step. On any
prefix of a dyadic block $[D,2D)$ the deterministic count of $m_d=1$
is $O(D/\log y)$, by the interval upper-bound sieve (or apply it with
cutoff $y^{1/K}$ for a large fixed $K$). For $D\ge y^K$, the dimension-one
fundamental lemma with level $\lfloor\sqrt D\rfloor$ gives on a prefix
of length $J$ the count
$$
 J V(y)(1+O(e^{-c'\log D/\log y}))+O(\sqrt D).
$$
One residue is excluded at each prime. Every squarefree modulus has
remainder at most one by CRT, and the dimension bound follows from
Mertens. These are the same sieve inputs as in
[UniformPrimorialBias.md](UniformPrimorialBias.md). Abel summation against
$V(z_d)/d$ gives error per block
$O(e^{-c'\log D/\log y}/\log D+\log y/(\sqrt D\log D))$
after normalization. Their sum is bounded, as is the total mass in
$y^2\le D\le y^K$ by the upper bound. Quantitative Mertens now gives
$\sum U_d/d=c_0\log(Z/(8T))+O(1)$ with an absolute constant.
For the two cutoffs the predictions differ by
$O(\log\log A/\log A+Z/Y^2)$, since
$|V(d)-V(d/(\log d)^2)|\ll\log\log d/\log^2 d$ and we can use the
upper bound on each dyadic block.

Every $d$ surviving the strict test is selected. A common prime with an
earlier mark would divide a nonzero difference at most $d$. Conversely
each selected offset failing the relaxed test has a prime
$p\le d/(\log d)^2$ dividing its mark. These primes are distinct by
coprimality. Those at most $\sqrt A$ cost at most $1/\sqrt A$ together.
Larger ones cost at most $\sum_{j>\sqrt A}1/(j\log^2 j)=O(1/\log A)$.
Consequently if both residuals have size $\le Y^{-1/4}$ then
$$
 \left|W_n[A,B]-\sum_{d=A}^B U_d^{\rm strict}(n)/d\right|
 \ll \log\log A/\log A+Y^{-1/4}.
 \tag{5}
$$
This is an absolute error tending to zero. It retains the endpoint's
individual masked prediction.

## 5. Transfer at growing order

Put $L=\lfloor Y/(8Z)\rfloor$, $J=\log(2+T/\log Z)$, and take $k$ the
largest even integer at most $\epsilon LJ/T$, for a sufficiently small
absolute $\epsilon>0$. It tends to infinity uniformly for fixed $\eta$.
The following argument avoids a sieve lemma of growing dimension.

For any ordered product of $k$ factors $U_d$ or $I_d$, repetitions allowed,
strip off constants in $[0,1]$ and test the fixed primes first. A pinned
failure gives zero in both populations. Each remaining prime $p\le B$
forbids $h_p\le k$ residues of the progression index, with duplicates
merged because $q$ is invertible. Set
$S=\sum h_p/p\le C_2 k\log Z$ by Mertens. Bracket the probability of
no hits between consecutive Bonferroni truncations of degrees $L-1,L$.
In the independent model the gap is at most $S^L/L!$.
For either truncation the discrepancy between actual and model terms
is at most
$$
 M^{-1}\sum_{j=0}^L\sum_{|D|=j}\prod_{p\in D}h_p
 \le (L+1)(kB)^L/M\le e^{-Y/2}.
$$
Each specified CRT class has count error at most one and
$\log k\le T\le Z/9$. This argument also handles a fully excluded prime.

Thus every mixed word has discrepancy at most
$E=(eS/L)^L+e^{-Y/2}$ with $S$ replaced by its common upper bound.
Writing $u=T/\log Z\ge1$ gives $eS/L\le eC_2\epsilon\log(2+u)/u$.
Choose $\epsilon$ so that this is at most $(2+u)^{-1/2}$ for all
$u\ge1$, possible by boundedness of $\sqrt{2+u}\log(2+u)/u$.
Also $LJ=o(Y)$. Hence $E\le 2e^{-LJ/2}$. Expansion and (4) give
$$
 \mathbb E_{\rm actual}|R|^k
 \le (C_1\sqrt{k}Z/Y^2)^k + (2H)^k E.
$$
The sign expansion here is exactly the finite comparison in the Lean
file. At threshold $Y^{-1/4}$ the first term after Markov is
$\le e^{-kT/5}$ since $k,Z\le Y$. The error multiplier has logarithm
$k\log(2H Y^{1/4})\le2\epsilon LJ$. Shrink $\epsilon$ once more.
Since $kT\ge\epsilon LJ/2$ eventually, the failure probability is
$\le e^{-c''LJ}$. Applying this to both cutoffs proves (1), (2), and (5).

## 6. Verification and limits

[LateMoment.lean](LateMoment.lean) proves the strict forcing and prefix
inequality, signed comparison at any order, mixed-product conversion,
and the finite exception certificate for a moving predictor. The law
weights need only be nonnegative. For the application use normalized
uniform measures, the actual and model masks in Section 3, and zero
coefficients below $A$. Outside the window the observations can be
extended using the strict cutoffs and predictions set to zero.
The Lean even order is written $2k$ there. The instance with relaxed
cutoff uses the generic comparison, not the strict forcing lemma.

The asymptotic proof uses classical Mertens estimates, the interval
sieve and bounded differences inequality. The Bonferroni and analytic
bounds and the asymptotic conclusions are written, pending independent
review. No novelty claim. The comparison uses neither RH nor abc.
Earlier work includes the repository's FullVarianceLogShells and
UniformPrimorialBias notes, the growing primorial analysis in PR 133,
the far tail in PR 261 and the local square method in PR 262.
The focus here is arbitrary progressions, moving centers and a
growing-order estimate small enough for rare families.

**Exact wall.** The Lean theorem `all_good` turns an exception estimate
strictly below one atom into a pointwise conclusion. In the uniform case
the atom has weight $1/M=e^{-Y}$. The exponent in (1) is $o(Y)$.
Thus the present estimate can leave many atoms. Even the strict
window alone cannot cover every endpoint by this argument. The result
leaves the full pointwise question open.

Run `bash research/check-late-moment.sh` with Lean 4.36.0 and Python 3.
The optional `DEEP_REPLAY=1` also checks the exported proof.
