# Erdős #460(iii), proof direction: forcing rough terms to survive

2026-12-16 (America/Chicago). Base: main 134a1b4. Author: Sven Benson.
Model-assisted research note: not a proof of (iii), not machine-checked, not refereed.
Nothing here says #460(iii) is solved, and nothing claims novelty.

Labels: **PROVED** = written and self-checked here. **PROVED mod [X]** = proved
assuming a cited standard input X. **CONDITIONAL** = the hypothesis is named in the
statement. **CITED** = a verified source; the exact location is given. **COMPUTED** =
an exact finite computation in this folder. **HEURISTIC/CONJECTURAL** = not proved.

## 0. Setup and exact reformulation

R(n) = Σ_{a<n, a rough} 1/a. Here a is rough iff no prime p ≤ a divides n−a, so

    a rough  ⇔  P⁻(n−a) > a        (with P⁻(1) = ∞).                    [PROVED, definition]

This is Eric Li's self-rough sum 𝓛(n) (CITED: E. Li, *An Average-Order Theorem for a
Shifted Pairwise-Coprime Extremal Problem*, arXiv:2606.17955v2, eq. (1.5)).
Band k means a ∈ [A,2A) with A = 2^k. Put I_k = (n−2A, n−A]. The rough a in band k are
exactly the m ∈ I_k with P⁻(m) > n−m. Every m ∈ I_k with P⁻(m) > 2A qualifies, and every
qualifying m has P⁻(m) > A.

**0.1 Top bands.** [PROVED] If A ≥ √n, then a ∈ [A,2A) is rough iff n−a is 1 or a prime > a.
(n−a < n ≤ A² < a², so a composite n−a has a prime factor < a.) This matches Li's
Prop. 4.11 (CITED, arXiv:2606.17955v2, eqs. (4.36)–(4.37)). In particular, no a with
A ≥ √n can have its least killing prime in (A, a]. COMPUTED: class C3 = 0 exactly
for those bands (RESULTS §1).

**0.2 Single kills.** [PROVED] Let p be a prime in (A,2A). Then p kills at most one a
in [A,2A), namely a = p + (n mod p), and only if that is < 2A. In that case
n − a = p(⌊n/p⌋ − 1). So for δ < 1, this a survives every prime ≤ A^δ iff
P⁻(⌊n/p⌋ − 1) > A^δ.
More generally, take any prime p ∈ (A^δ, a]. Then a is killed by p and survives the primes ≤ A^δ iff
n−a = p·t with t ∈ [(n−2A)/p, (n−A)/p) and P⁻(t) > A^δ. So the large primes' kills of
small-prime survivors are A^δ-rough integers in short intervals of length A/p at height n/p.

## 1. H1 (CRT budget). Verdict: CONFIRMED as a heuristic, SHARPENED, NOT a proof

* Correct counting fact [PROVED]: making n ≡ r_p (mod p) for every p ≤ y needs n ≥ P(y)
  in the worst case (r_p = 0 needs P(y) | n). Since log P(y) = θ(y) ~ y, residues are fully free only for
  y ≲ log n.
* Correct sieve fact [PROVED mod fundamental lemma, as quoted in Li Lemma 4.3, κ = 1]:
  for any residues mod the primes ≤ A^δ, a band of length A keeps
  A·V(A^δ)(1+O(e^{−c/δ})) + O(A^{1/2}) survivors, where V(t) = Π_{p≤t}(1−1/p).
  So the small primes, the CRT-free ones in particular, cannot thin long bands.
* Sharpened heuristic [HEURISTIC]. In the independent-residue model the mean is
  Σ V(a)/a = e^{−γ} log log n + O(1). For n with P(y) | n and y ≈ log n, the rough weight
  below y is exactly 1 (only a = 1). Above y the model gives ∫_1^{log n/log y} ω(u) du/u
  = e^{−γ}(log log n − log log log n) + O(1). Conjecture: R(n) ≥ e^{−γ}(log log n − log log log n) − O(1)
  for all n, with near-equality on primorial multiples.
* Evidence [COMPUTED]:
  (a) Budget model (residues free mod p ≤ y, larger primes independent). An exhaustive
      search over all 210 / 2310 / 30030 residue vectors (y = 7, 11, 13) found the all-zero
      (primorial) vector optimal every time (P6 confirmed).
  (b) Exact adversary over all n ∈ (N,2N]. All 12 minimisers are divisible by 30,
      for N = 10⁶ and for N = 10⁷ (P5a confirmed). For the N = 10⁶ minimiser, the bands above
      y carry normal weight (0.05–0.09 per band, matching e^{−γ}ln2/ln(1.5A)). The
      adversary wins only on bands in the CRT-free range.
  (c) Random n ∈ [10⁹,10¹⁰]: per-band rough counts match Σ V(a) within 2% for
      A ≤ n^{0.4}. Above that they follow the Buchstab correction ω(u)e^{γ} to within 1%
      (RESULTS §1). Primorial families match the primorial model within 3% (P4 confirmed).
* Why it is not a proof: nothing controls n mod p for p ∈ (log n, 2A], and those
  primes decide every band A ≫ log n (§3). "A disproof needs structure beyond CRT
  freedom" is correct. "So (iii) holds" is heuristic.

## 2. H2 (sieve-level barrier). Verdict: CONFIRMED and SHARPENED

Band k is an interval of length h = A sifted by primes up to z ∈ [A, 2A): sifting
exponent log z/log h = 1.

* Type-I barrier. With only one-residue-per-prime information, the remainders satisfy |r_d| ≤ 1, so the
  usable level is D ≈ h, s = log D/log z ≈ 1. The linear lower-bound sieve is positive
  only for s > 2 (f(s) = 0 for s ≤ 2). CITED: H. Iwaniec, *Rosser's sieve*, Acta Arith.
  36 (1980) 171–202 (bibliographic record verified on EuDML; the f(s) statement is the
  standard linear-sieve theorem and was not re-read from the paper). Li also notes the
  linear-sieve barrier at the constant 2 (arXiv:2606.17955v2, abstract and §5).
  Exponent gap: provable positivity needs z ≤ h^{1/2}. Rough bands need z ≈ h¹.
* Truth barrier for arbitrary residues [PROVED, trivial]: r_p = 0 for all p ≤ 2A kills every
  a ∈ [2, 2A). Even with sifting only up to z, the worst-case count is 0 exactly when
  h < j(P(z)) (Jacobsthal). CITED (Ford–Green–Konyagin–Maynard–Tao, *Long gaps between
  primes*, JAMS 31 (2018); arXiv:1412.5029v3, eqs. (1.2)–(1.3) and the text after them):
  Y(x) = j(P(x)) − 1 ≫ x log x log₃x / log₂x; the best upper bound is Y(x) ≪ x², from Iwaniec's
  work on Jacobsthal's function. Maier–Pomerance conjecture Y(x) ≪ x(log x)^{2+o(1)}.
  So a residue-blind argument cannot reach z = h^{1−o(1)} even in principle, and z = h is
  false for worst-case residues. **Any proof must use the size of n**, i.e. that the
  residue vector is realised by one integer n ≤ e^{A^{1/C}}.
* COMPUTED (sieve_lp.py, lens 2 below): for z ≤ 17 the best Type-I certificate first
  becomes positive at h ≈ 0.18–0.29 z². The true worst case becomes positive at
  h = j(P(z)) = 10, 14, 22, 26 for z = 7, 11, 13, 17. That matches the known Jacobsthal values.

## 3. H3 (where the attacks meet). Verdict: PARTLY REFUTED as stated, SHARPENED

* As stated: "primes in (A,2A] kill ≈ A/log A, the same order as survivors." COMPUTED: the
  total single kills T3 match Σ_{A<p<2A}(2A−p)/p ≈ (2ln2−1)A/ln A within 1%.
  T3/rough ≈ 0.68–0.76 (P3 confirmed). **But** as least killers, the p ∈ (A,a] are
  negligible: class C3 is ≈ survivors × O(1/log A), and it is exactly 0 for A ≥ √n (§0.1).
  The real depletion of small-prime survivors comes from p ∈ (A^δ, A]. Their kill mass is
  ≈ log(1/δ)·|S_δ| ≥ |S_δ|, so **count is not the obstruction; overlap is**. A random
  placement leaves ≈ V(2A)/V(A^δ) ≈ δ of S_δ. The question is whether n's residues
  cover S_δ much more efficiently than random.
* Equidistribution of {n/p} alone does not suffice. It controls how many kills there are (T3),
  not whether they land on survivors. By §0.2, landing on S_δ is about
  (⌊n/p⌋ mod q, {n/p}) jointly for q ≤ A^δ, i.e. {n/(pq)}: Type-I information at
  moduli d = pq beyond the interval length.
* This is exactly the H2 level gap. Remainders r_d(I_k) for d > A are
  1[∃ m ∈ I_k, d | m] − A/d, which depends on {(n−A)/d}. Level A^{2+η} needs cancellation
  in Σ_{A<d≤A^{2+η}} λ_d r_d with n ≥ A^{1/ε}.
* Literature [searched, nothing verified reaches this]: I did not find a verified result
  giving equidistribution of {n/d} (or {n/p}) for d up to A^{2+η} with A = n^{o(1)}. The
  Karatsuba papers found (Izv. Math. 59 (1995) 721; Dokl. 1998, reviewed on MaRDI) are about
  fractional parts of modular-inverse functions {(a x* + b x)/m}, not {n/p}, so they are
  not used. My assessment (UNCITED) is that exponential-sum methods for Σ_{d∼Δ} e(hn/d) with
  n = Δ^K lose all power as K → ∞, which is the regime here.
* Aggregation over bands helps only by a constant. We need the level hypothesis on a positive
  log-proportion of the ~log log n bands, not on all of them (Theorem C).

## 4. Lens 1: gravity well (assume R(n_j) ≤ K)

All PROVED under the assumption, unless labelled otherwise.

G1. Write W_k for band k's weight. Fix c > 0 and the range 𝒦_j = {k : (log n_j)^C ≤ 2^k ≤ n_j^ε}.
    Then Σ_{k∈𝒦_j, W_k ≥ c/k} 1/k ≤ K/c, while Σ_{k∈𝒦_j} 1/k ~ log log n_j. So **depleted
    bands (W_k < c/k) have logarithmic density → 1 in 𝒦_j** for every c.
G2. Primes ≤ A^δ cannot deplete (§1, fundamental lemma). |S_δ| ≍ A/(δ log A), and depletion
    means fewer than 2cA/k survivors. So in a depleted band the primes in (A^δ, 2A] must
    cover all but an O(cδ) fraction of S_δ, where random placement leaves ≈ δ. Covering
    efficiency must beat random by a factor ≫ 1/c, with c → 0 along the subsequence.
G3. By §0.2, the interval I_k must contain almost no 2A-rough integers. It must be an
    almost-Jacobsthal interval for the actual integer n, at log-almost-every scale
    A ∈ [(log n)^C, n^ε].
G4. CRT budget. Producing G3 by prescribing residues needs residues mod the primes up to 2A
    for scales up to n^ε. The CRT price e^{(2+o(1))A} is far above n once A ≫ log n. So
    **no CRT construction realises the shape**. Bounded R needs an integer n whose
    short left neighbourhoods are almost rough-free at almost every logarithmic scale
    "by accident". COMPUTED: up to 2·10⁷ the minimisers show no such accident.
    Their bands above y are normal.
Verdict: **consistent shape, no contradiction**. A contradiction is equivalent to excluding G3
on a positive log-proportion of scales, which is Hypothesis LEV in Theorem C. For the
construction side, the blueprint is G3 + G4. Primorial/CRT structure is provably confined to
bands below (log n)^{O(1)} (§5, PR3). A bounded subsequence would need a new mechanism above that.

## 5. Lens 2: adversary LP and its dual

* Residue-free covering. With one class r_p per prime chosen freely, r_p = 0 kills every
  a ≥ 2. So the integer optimum is exactly 1 (a = 1) on any finite range [PROVED]. The
  fractional covering LP has value 0 on every interval tested [COMPUTED, FRAC column], so
  **its dual certificate is identically 0**. The plain covering LP has unbounded
  integrality gap relative to any size-aware version and certifies nothing.
* The right dual is the sieve. A lower-bound inequality 1_{(m,P)=1} ≥ Σ_{d|(m,P)} λ_d, valid
  for every m, is exactly a dual-feasible weight system. Its value Σλ_d h/d + (worst-case
  remainders) is a lower bound for **every** residue choice. I computed the best such
  certificate exactly by LP (sieve_lp.py). It is ≤ 0 whenever h ≤ 2z (P7 confirmed), first
  positive at h ≈ 0.2z², and tends to ≈ h·V(z) for large h. That is the Rosser/Selberg picture.
* Conclusion. A growing dual (a lower-bound certificate) for rough bands must use
  remainder information r_d for d > h, i.e. information about n beyond its residues.
  The certificate shape is Theorem C's: lower-bound linear-sieve weights of level
  A^{2+η}, plus cancellation of their remainders at the actual n.

## 6. Results by type

**PR1 [PROVED]** §0.1 and §0.2.

**PR2 [PROVED mod upper-bound sieve as quoted in Li Lemma 4.3, κ = 1]. Short bands cannot
diverge pointwise.** If P(y) | n, then for every C ≥ 1

    Σ_{a ≤ y^C, a rough} 1/a ≤ 1 + O(C).

Proof: for y < a, primes p ≤ y divide n, so p | n−a ⇔ p | a. Hence a rough ⇒ P⁻(a) > y.
Let Φ(t,y) = #{a ≤ t : P⁻(a) > y}. Then Φ(t,y) ≤ Φ(t, min(y, t^{1/s₀})) ≪ t/log y for
t ≥ y. Partial summation gives Σ_{y<a≤y^C, P⁻(a)>y} 1/a ≪ ∫_y^{y^C} dt/(t log y) + O(1) = O(C).
For n = P(y), y = (1+o(1)) log n, so **the bands below (log n)^C contribute O(C) along
n = P(y)**. Any divergence of R must come from a ∈ [(log n)^{C(n)}, n^ε] with C(n) → ∞.
This answers (b) in the negative.

**PR3 [CITED, not new]. Almost all n.** Li proves 𝓛(n) = (e^{−γ}+o(1)) log log n for almost
all n. The exceptional set is O_η(N log log log N/log log N) (arXiv:2606.17955v2, Theorem 1.4 and
eq. (1.11), via the truncated second moment Theorem 4.8). Hence R(n) → ∞ along a set of density
one, and lim sup R(n) = ∞. The repo already records this (research/ChojeckiAlmostAll.md,
research/FullVarianceLogShells.md). An independent weaker route (variance of reduced residues
in short intervals mod P(2A), only for A ≤ c log N, rate log log log N) is possible but was
not written up: Li's result is stronger, and I did not verify the Montgomery–Vaughan /
Hausman–Shapiro statement it would need.

**Theorem C: see §6C below for the precise statement** (CONDITIONAL; replaces the sketch in the first commit).

## 6C. Theorem C (precise statement, CONDITIONAL)

*Notation.* For k ≥ 1 put A = 2^k, z = 2A, P_k = Π_{p<2A} p, V(t) = Π_{p<t}(1−1/p), and
I_k(n) = (n−2A, n−A] ∩ ℤ. Fix η ∈ (0,1] and put D_k = A^{2+η}. The **Rosser–Iwaniec lower
linear-sieve weights** (β = 2) are λ⁻_d = μ(d) if d | P_k and d = p₁ > p₂ > … > p_r satisfies
p₁⋯p_{m−1}·p_m³ < D_k for every even m ≤ r, and λ⁻_d = 0 otherwise (λ⁻_1 = 1). The remainder is

    ℛ_k(n) = Σ_{d | P_k} λ⁻_d · ( #{m ∈ I_k(n) : d | m} − A/d ).

*Sieve input (S), CITED.* There are k₀(η) and c₁(η) > 0 such that for k ≥ k₀:
 (S1) Σ_{d | (m, P_k)} λ⁻_d ≤ 1_{(m,P_k)=1} for every integer m. This is the combinatorial property of
      Rosser's lower weights. COMPUTED check: it held in all 720 + 450 + 285 runs of §8.
 (S2) Σ_{d|P_k} λ⁻_d/d ≥ c₁(η)·V(2A). This is the linear-sieve lower bound, with main factor
      f(s) − o(1), s = log D_k/log z = (2+η)k/(k+1) → 2+η, and f(2+η) > 0. Sources: Iwaniec, *Rosser's sieve*,
      Acta Arith. 36 (1980) 171–202, and Iwaniec–Kowalski, *Analytic Number Theory* (2004), Thm 11.13, as
      cited by Li in his Lemma 2.2 for the upper form. Neither statement was re-read in the primary
      source. COMPUTED: Σλ⁻_d/d ÷ V(2A) = 0.61 (η = 1/2) and 0.41–0.42 (η = 1/4) for A = 10³…2·10⁴.

*Hypothesis LEV(η, C₀, ρ, ψ)* with C₀ ≥ 1, 0 < ρ ≤ 1, and ψ : ℕ → (0,∞) with ψ(k) → 0. For every
sufficiently large n let 𝒦(n) = {k : (log n)^{C₀} ≤ 2^k ≤ n^{1/4}} and
𝒢(n) = {k ∈ 𝒦(n) : |ℛ_k(n)| ≤ ψ(k)·2^k/k}. Then Σ_{k∈𝒢(n)} 1/k ≥ ρ·Σ_{k∈𝒦(n)} 1/k.

*Conclusion.* Assume (S) and LEV(η, C₀, ρ, ψ). Then there is c = c(η) > 0 such that for all large n

    R(n) ≥ c·ρ·(log log n − log log log n) − O_{η,C₀,ρ,ψ}(1).

In particular R(n) → ∞, i.e. (iii) holds.

*Proof.* Let k ∈ 𝒢(n) with k ≥ k₀. Summing (S1) over m ∈ I_k(n) gives
#{m ∈ I_k : (m,P_k) = 1} ≥ Σ_d λ⁻_d #{m ∈ I_k : d|m} = A·Σ_d λ⁻_d/d + ℛ_k(n). By (S2) and Mertens'
bound V(2A) ≥ c₂/k, this is ≥ (c₁c₂ − ψ(k))·A/k ≥ (c₁c₂/2)·A/k once ψ(k) ≤ c₁c₂/2, which excludes
only finitely many k. Every such m satisfies m ≥ n−2A+1 ≥ 1 (because 2A ≤ 2n^{1/4} < n) and P⁻(m) ≥ 2A > a := n−m,
where a ∈ [A, 2A). So a is rough, and band k carries weight ≥ (c₁c₂/4)/k. Bands are disjoint, so
R(n) ≥ (c₁c₂/4)·ρ·Σ_{k∈𝒦(n)} 1/k − O(1). Also Σ_{k∈𝒦(n)} 1/k = log log n − log log log n + O_{C₀}(1). ∎

*Remarks.* (1) For d ≤ A, |r_d| < 1 trivially. The content of LEV is in d ∈ (A, A^{2+η}], where
#{m ∈ I_k : d|m} ∈ {0,1} is decided by the fractional part {(n−A)/d}. (2) LEV is a **proportion**
statement: isolated bad scales are allowed. (3) LEV with C₀ < 1 is false for n = P(y) (every
m ∈ I_k is divisible by a prime < 2A when 2A ≤ y). COMPUTED (RESULTS_LEV.md) shows ℛ_k ≤ −main at
A ≈ 4–7·log n for greedy-CRT n with 60–100 digits. So the lower cut-off (log n)^{C₀} with C₀ > 1 is
needed, consistent with H1. (4) The theorem is not known to us in the literature (§9).

## 7. Single most promising next lemma (first commit; see §8 for the numerical test)

**Lemma LEV (Type-I level beyond the interval length, at height n).** There are η > 0 and
C₀ such that for all large n, on a positive logarithmic proportion of scales
A ∈ [(log n)^{C₀}, n^{o(1)}], the well-factorable linear-sieve remainder
Σ_{A<d≤A^{2+η}} λ⁻_d (1[⌊(n−A)/d⌋ > ⌊(n−2A)/d⌋] − A/d) is o(A/log A).
It is the exact missing input of Theorem C. It is a statement about {n/d} for one integer n.
It cannot hold for CRT-adversarial n at scales A ≲ log n, which is why the range starts at
(log n)^{C₀}. It is where the proof and construction attacks meet: the construction side must
violate it on log-almost-all scales (G1–G4).
A cheaper first step is to test LEV numerically for the remainders of a well-factorable
weight family at A ~ 10³–10⁴ and n ~ 10¹², comparing random against adversarial n.


## 8. Numerical test of Lemma LEV (second commit; predictions in PREDICTIONS_LEV.md, tables in RESULTS_LEV.md)

COMPUTED. Exact Rosser lower weights (β = 2, level A^{2+η}, z = 2A), exact remainders ℛ_k(n). In Part A,
n ∈ [10¹², 2·10¹²]: 30 random, 5 primorial multiples k·31#, and 10 greedy-CRT adversarial (primes ≤ 31), with
A from 10³ to 2·10⁴ and η ∈ {1/4, 1/2}. In Part B, n has 30, 60 or 100 digits, with CRT over all primes ≤ y,
P(y) ≤ n, so up to 53 free primes. Part C covers small scales A = 4…512.
* **Random n, every height: remainders look o(A/log A) on every scale tested.** Median |ℛ| ≈ 0.10–0.34·√A.
  Median |ℛ|/(A/log A) falls from 0.04 (A = 10³) to 0.007–0.008 (A = 2·10⁴). 100% of random runs have
  |ℛ| < main/2, and no random run with A ≥ 64 is vacuous (main + ℛ ≤ 0). The guess |ℛ| ≍ √A·(0.3–3) was
  **too pessimistic** (Q2 falsified on the low side).
  Caveat (structural, PROVED): for any fixed A, ℛ_k(n) depends only on n mod P_k. So "random n at any height"
  is a statement about uniformly random residue vectors, and it cannot test the pointwise claim.
* **Where LEV fails.** (i) Primorial multiples at A ≤ 16 when n ≈ 10¹², i.e. 2A ≤ y: S = 0 and ℛ = −main,
  the CRT-free range. (ii) Greedy-CRT n built to deplete the band [1000,2000): at 60 digits (log n = 138)
  ℛ = −37 to −48 against main 45.6, and at 100 digits (log n = 230) ℛ = −55 to −66, so main + ℛ < 0
  and the sieve bound is vacuous there. Survivors S = 16–24 remain (random median 74), so the band is
  depleted but not killed. A multi-scale greedy adversary at 100 digits depressed A = 1000 and 2000
  (ℛ down to −57 and −53) but nothing at A ≥ 5000 (≈ 22·log n).
* **Primorial n at scales y < A < y²** have *excess* survivors (S = 98–106 at A = 10³ for 100 digits, against
  a random median of 74; ℛ up to +99). That helps the lower bound.
* **Verdict.** The data support LEV in the form stated: failures are confined to A ≲ 10·log n in every
  family tried. Our adversaries are weak (greedy, ≤ 53 free primes). A Jacobsthal-optimal covering would
  push failures to about Y(y) ≍ y log y·(…) ≈ log n·log log n, which is still inside (log n)^{C₀} for any C₀ > 1.
  **The data cannot test LEV where it matters**: n ≫ A^{K} with K → ∞ and **non-random, non-CRT** n.
  No computation over a small sample of n can certify a pointwise statement. Status: CONJECTURAL; no
  counter-evidence found.

## 9. Literature check: is Theorem C or a pointwise result already known? (VERIFIED by reading the sources)

**Eric Li, arXiv:2606.17955v2** (read 2026-12-16 from the arXiv HTML; theorem numbers as in v2):
* Thm 1.1 average order of 𝓜(n). Display after (1.7): Σ_{n≤N} 𝓛(n) = e^{−γ}N log log N + O(N).
  Prop 3.2: average lower bound.
* Thm 1.3: almost-all reduction 𝓜 = 𝓛 + o(log log n).
* **Thm 1.4, (1.10)–(1.11)**: almost-all normal order, exceptional set O_η(N log log log N/log log N),
  via **Thm 4.8** (truncated second moment) and Cor 4.9. **This is the almost-all version of (iii) for 𝓛 = R,
  and it is Li's.**
* Cor 5.3: two-sided order c log log n ≤ 𝓜(n) ≤ (2+ε) log log n + C_ε on a positive-density set.
* Prop 5.1: pointwise **upper** bound 𝓜(n) ≤ (2+ε) log log n + C_ε. Lemma 2.2: upper linear sieve in
  short intervals (cites Iwaniec–Kowalski Thm 11.13). Remark 5.4: the barrier at 2.
* Hyp 6.2 ⇒ Thm 6.3: conditional pointwise **upper** bound (Hardy–Littlewood window packing). Prop 6.5:
  prime-interval barrier.
* Hyp 4.14 / 4.16, Props 4.15 / 4.17, Questions 4.18 / 4.19: conditional full-variance and fixed-power
  criteria. These are distributional, not pointwise.
* Prop 10.1, Remark 10.2, **Question 10.3** (far-rough limsup problem): constructions of large far-rough
  coprime sets by random residues plus CRT, with modulus at least exp(cM). The text just before Question 10.3
  notes that a bound 𝓜(n) ≤ (e^{−γ}−δ) log log n for all large n would contradict the first moment. This is
  the only pointwise-flavoured lower statement, and it concerns lim sup 𝓜, not 𝓛.
* Appendix Thm A.1: the imported beta-sieve fundamental lemma (Iwaniec–Kowalski Thm 6.9; Friedlander–Iwaniec
  Ch. 6).
* **No pointwise lower bound for 𝓛(n) = R(n), conditional or unconditional, and nothing like Theorem C**
  (a lower linear sieve of level > (interval length)² at height n). Li's conditional theorems are on the
  upper side.
* Li's bibliography [1]–[19]: Bloom pages #855/#460/#950/#1210; Li's Lean repository; Buchstab 1937;
  Ahlswede–Khachatrian 1995; Erdős–Sárközy 1993; Hardy–Littlewood 1923; Hensley–Richards 1974;
  Montgomery–Vaughan 1973 (large sieve); Richards 1974; Erdős 1977 and 1980; Friedlander–Iwaniec 2010;
  Gallagher 1976; Halberstam–Richert 1974; Iwaniec–Kowalski 2004; Tenenbaum 2015. I checked these **by title
  and by how Li uses them** only, not by reading them. None is used by Li for a pointwise lower bound.
**erdosproblems.com/460** (page last edited 14 Jan 2026, read 2026-12-16): records Chojecki's reduction to
f(n) = Σ_{a<n} 1_{P⁻(n−a)>a}/a, notes divergence on average, and says "it is unclear whether f(n) → ∞ for
all n". So the pointwise question is open as recorded there.
Conclusion: Theorem C is not found in Li or in the problem page. It is a routine combination of the
linear sieve with an explicitly assumed remainder hypothesis. Its value is in isolating LEV, not in any
depth, so **no novelty claim**.
