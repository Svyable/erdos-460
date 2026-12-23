# Erdős 460 — Mangoldt mirror, summable pruning, weighted-hole escape

**Research checkpoint, 23 December 2026. WRITTEN / finite computational controls.**
Neither pointwise divergence (i) nor (iii) is resolved here. No new Lean, hosted
proof-replay, priority, or registry claim. Existing `ProblemSpec`, Challenge,
Solution, and Comparator are unchanged. The minFac reindex in merged #299 is
not rebuilt.

## 1. Exact mirror, without owner multiplicity

For n ≥ 2 let a be a positive integer less than n and call it rough if every
prime divisor of m=n-a exceeds a. R(n) is the sum of 1/a over these offsets.
Write Λ for the von Mangoldt function (Λ(p^k)=log p, zero otherwise).
For 2 ≤ d < n put r_d=n mod d, q_d=floor(n/d), and declare d eligible if
r_d>0 and every prime divisor of d q_d exceeds r_d. Write E(n) for that set.

For every rough translate m>1, each divisor d>1 of m exceeds a=n-m:
a prime divisor of d divides m and is larger than a. Thus n=m+a implies
r_d=a and q_d=m/d. Conversely each eligible d gives a rough translate
m=d q_d=n-r_d. These maps give the exact incidence bijection (m,d)↔d.
The divisor identity Σ_(d|m) Λ(d)=log m gives

```
R(n) = 1/(n-1) + Σ_(d∈E(n)) Λ(d)/(r_d log(d q_d)),
C(n) = Σ_(d∈E(n)) Λ(d)/r_d
     = Σ_(a rough, n-a>1) log(n-a)/a.
```

The unit translate accounts for the first term, including n=2.
This is all-divisor normalization, not selection of one prime owner.
For n≥4:

```
C(n)/log n ≤ R(n) ≤ 1 + 2 C(n)/log n.
```

Indeed terms a≤n/2 have log(n-a)≥log(n/2)≥(log n)/2. Terms
a>n/2 contribute at most 1 in total, including the unit. Thus divergence
of C(n)/log n is equivalent to (iii).

### Hyperbola fold

For an eligible d with q_d>1, q_d is also a divisor of the same rough
translate, so q_d>r_d, n mod q_d=r_d and floor(n/q_d)=d. This is an
involution preserving the offset and translate. Group its orbits:

```
C(n) = Σ_(d eligible, q_d=1) Λ(d)/r_d
     + Σ_(d eligible, 2≤d≤q_d)
           (Λ(d) + [d<q_d] Λ(q_d))/r_d.
```

Fixed points are counted once; the nonunit orbit representatives lie at
d≤√n. This does not by itself give a lower bound. The full formula allows
both prime and composite translates; no prime-only reduction is asserted.
If A≤a≤H≤√(n/2), the proper prime-power translates m=p^k, k≥2, contribute
at most floor(log₂ n)/A: for each k there is at most one kth power in
[n-H,n-A], since consecutive kth powers x^k,(x+1)^k in this range are
separated by at least k x^(k-1)≥2√(n-H)>H. The possible exponents are at
most floor(log₂ n).

## 2. Common denominator and summable deletion

Restrict to a≤n/2, dropping ≤1 mass. Replacing 1/a by
log(n-a)/(a log n) loses at most 1/log n in total, because
log(n/(n-a))≤2a/n for a≤n/2. After reindexing the contribution is
Λ(d)/(r_d log n) and each eligible d appears at most once.

Let A_j=2^j, j≥0. For each shell A_j≤r_d<2A_j discard labels
d≤δ A_j log n/(j+1)^2, where δ>0 is fixed. Let H_δ(n) be the
remaining common-denominator sum in the prefix. The Chebyshev ψ upper bound
ψ(x)≤(log 4+4)x and nonnegativity bound the discarded shell by
(log 4+4)δ/(j+1)^2, using the actual injectivity in d. Summing
the inverse-square bounds (≤2) proves, for n≥4,

```
0 ≤ R(n)-H_δ(n) ≤ 1 + 1/log n + 2(log 4+4)δ.
```

Thus (iii) is equivalent to divergence of the trimmed mirror for any fixed δ.
For early shells j≤(log n)^(1/3), surviving d/r_d >
δ log n/(2(j+1)^2), which tends uniformly to infinity. This cuts off small-label
mass with bounded error at each actual endpoint. It gives no lower bound on
the survivors. Mathlib APIs to inspect at the lock: ArithmeticFunction.vonMangoldt_sum,
vonMangoldt_nonneg, and Chebyshev.psi_le_const_mul_self.

## 3. Weighted-hole escape at a fixed rejected centre

Let s≥1 be fixed and rejected by the actual greedy scan. For D<n write
E_s(n,D)={q≤D prime: q does not divide n-s}. For each fixed s,B,C≥0
(with s integral positive), some D has the following property: every n>D
with s rejected and Σ_(q∈E_s(n,D))1/q≤B has selected proper mass >C
in (s,D]. This is a strengthening of bounded **number** of holes to
bounded reciprocal weight. It is a written theorem using classical
Mertens and Brun–Titchmarsh, not a Lean verification.

**Finite band proof.** Fix ε=1/100. At any starting cutoff L≥2 put
K=∏_(q≤L prime)q. Select k equal to the product of exceptional primes
≤L at this endpoint, so 1≤k≤K. Consider source primes p>max(s,K,L)
with p≤(D-s)/(K+1); exclude those not dividing n-s. The total source
reciprocal weight before exclusion is log log D−O_(L,s)(1) by Mertens,
and exclusion costs at most B.

Probe a=s+kp≤D. Since p divides n-s, p divides n-a. If a different
prime q≤a divides n-a and also divides n-s, then q divides kp, hence
q divides k, contradicting that the primes dividing k are exceptional.
So an unwanted q must be exceptional; if it divided k it would divide
n-s, also a contradiction. Therefore q>L and gcd(q,k)=1. It requires
kp≡n-s (mod q), a nonzero residue for p, and p≥q/(K+1) since p>s.

For fixed q>L, the range q/(K+1)≤p≤2q contributes at most 3(K+1)/q
in that residue class. On 2^j q≤p<2^(j+1)q, j≥1, use
π(x;q,b)≤2x/((q-1)log(x/q)) (Montgomery–Vaughan) at x=2^(j+1)q.
The reciprocal mass is bounded by 8/(q(j+1)log 2).
Hence all unwanted p due to q have mass at most

```
[3(K+1) + (8/log 2)(1+log(log_2 D+1))]/q.
```

If the exceptional reciprocal sum on (L,D] is ≤ε, the union loss is
at most ε times this bracket. Its coefficient of log log D is
8ε/log 2<1, so the surviving source reciprocal weight tends to infinity
uniformly in the allowed residues and multipliers for fixed L,s,B.

For a surviving source, p is the only prime ≤a dividing n-a.
Either a itself is selected, or an earlier selected offset b shares p.
The anchor 0 cannot share p, because p>s and p divides n-s. The earlier
owner satisfies b≡s (mod p); as s is rejected and 0<s<p, one has
s<b≤s+kp and b≥s+p>p. Thus b is proper. Distinct surviving primes
cannot share an owner: p,p'>k and pp'|b-s≤kp is impossible.
Each owner pays 1/b≥1/((K+1)p). Choose D=D(L)>L large enough that
the total passed charge exceeds C whenever the band has exceptional
mass ≤ε and total exceptional mass ≤B.

Finally iterate L_(i+1)=D(L_i) for J>B/ε bands. The bands are disjoint;
under global exceptional weight ≤B through the final D, at least one
band has weight ≤ε, yielding the desired charge. This is a finite
cutoff proof, not a diagonal limit. In particular, on any unbounded
full-mass-bounded sequence with a fixed positive rejected s, the
exceptional reciprocal budget cannot remain bounded through all cutoffs.

Analytic sources: [Montgomery–Vaughan, The large sieve, Mathematika 20
(1973), Theorem 2](https://doi.org/10.1112/S0025579300004708);
Mertens' estimate for the sum of reciprocal primes. Explicit finite
union and source-owner charging extend the existing CumulativeEscape
mechanism; do not rebuild the already certified count-only theorem.

## 4. Load-bearing checks and actual remaining wall

The finite integer product form of the Mangoldt identity was independently
audited through n=5000 (845,574 prime-power incidences, 820,176 rough
nonunit marks; no mismatches). For the weighted-hole cover, exact rational
controls over n=20..6000, D=min(n-1,200), rejected s=2..8, L=2,3,5,7,11
checked 40,227 nonempty source packets and 23,154 distinct-owner checks;
all passed. The companion checker in this directory replays the mirror
identity separately using integer products instead of floating logarithms.
The finite experiments do not certify the analytic inputs.

Falsifiers: without roughness, the same d=2 occurs at offsets 1 and 3
at n=15, so the single-label injection is false for arbitrary translates.
The n=2 unit term cannot be omitted. Do not infer a bounded full
subsequence from CRT prefixes, or from a small tail at a single scale.

The direct analytical target is sufficient joint weighted supply on the
same endpoint. For fixed 0<θ<φ<1 and A<n^θ/2, count prime p in
[n^θ,n^φ] with A≤n mod p<2A and floor(n/p) having no prime≤2A,
weighted by log p. A lower bound ≫A log n/log A on enough shells
(e.g. exp(√log n)≤A≤n^{θ/2}) gives ≫1/log A shell mass and hence divergence.
Ordinary square-root discrepancy cannot control these narrow remainder
windows. No such uniform lower bound has been established. The weighted-hole
result concerns proper mass and is not a proof of (iii).

**Next:** formalize the finite Mangoldt bijection, mirror fold and summable
pruning on the pinned Mathlib; certify finite weighted cover and owner
injection without assuming the missing uniform supply. Audit exact-head
kernel and standard axioms before calling any endpoint Lean-verified.
