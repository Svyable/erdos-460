# An elementary proof of density-one divergence (a known result) and a uniform variance bound for periodic truncations

Status: **written proof plus a separate red-team pass (REDTEAM.md). The Abel and local-factor
lemmas are Lean-compiled. The result is not new: see NOVELTY.md (Li, arXiv:2606.17955).** What
this note adds is a different and more elementary route. It uses complete periods (the
profinite model) and Abel summation instead of the beta-sieve fundamental lemma, and gives an
explicit variance bound that is uniform in the truncation level. It gives no exceptional-set
rate in N, so it is weaker than Li's quantitative statement.

## Definitions

- V(d) = Π_{p≤d}(1−1/p), with V(1) = 1. I_d(n) = 1[n−d has no prime factor ≤ d].
- R_D(n) = Σ_{d≤D} I_d(n)/d. L(n) = Σ_{1≤d<n} I_d(n)/d (Li's L, Chojecki's f).
- X is Haar-uniform on Ẑ, and I_d(X) is defined through residues modulo primes ≤ d.
- S_b(n) is the truncated #460 sum Σ_{0<a_i<n} 1/a_i in convention b.

## Theorem A (uniform variance, complete periods)

For every D ≥ 1: E R_D(X) = Σ_{d≤D} V(d)/d, and Var R_D(X) ≤ 2 + (π²/6 − 1)/4 < 2.17.

## Theorem B (density-one divergence; known via Li)

Accepted background: Mertens, V(d) ≫ 1/log d. For both conventions and every T ∈ ℝ,
the set {n : S_b(n) ≤ T} has natural density 0. Hence S_b(n) → ∞ along a set of density one.

## Lamport proof

```
<1>1. Two-point law. For a = d1 < d2, h = d2 − a:
      E[I_a I_d2] = V(a) V(d2) C_a(h),  C_a(h) = Π_{p≤a} c_p(h),
      c_p(h) = (1−2/p)/(1−1/p)² if p∤h,   1/(1−1/p) if p|h.
  PROOF: CRT. For p ≤ a, both X ≢ a and X ≢ d2 (mod p) are needed, which excludes 1 class
         if p | h and 2 classes otherwise. For a < p ≤ d2, only X ≢ d2 is needed. The residues
         of X are independent across primes.
<1>2. Divisor expansion. Write c_p(h) = α_p + β_p·1[p|h], where α_p = (1−2/p)/(1−1/p)² and
      β_p = p/(p−1)² for p ≥ 3, and α_2 = 0, β_2 = 2. Then
      C_a(h) = Σ_{q | P(a)} κ_a(q) 1[q|h], with κ_a(q) = Π_{p|q} β_p Π_{p≤a, p∤q} α_p ≥ 0,
      Σ_q κ_a(q)/q = Π_p (α_p + β_p/p) = 1, and
      Σ_q κ_a(q) = Π_p (α_p + β_p) = Π_{p≤a} (1−1/p)^{−1} = 1/V(a).
  PROOF: Expand the product. Local identities: Lean `local_mean_one`, `local_total`, `local_two`.
<1>3. Inner sum. For each a ≥ 1, with F_a(h) = V(a+h)/(a+h)·1[a+h ≤ D]:
      |Σ_{a<d2≤D} V(d2)(C_a(d2−a) − 1)/d2| = |Σ_{h≥1} F_a(h)(C_a(h)−1)| ≤ 1/(a+1).
  <2>1. C_a(h) − 1 = Σ_q κ_a(q)(1[q|h] − 1/q), by <1>2.
  <2>2. F_a ≥ 0 is nonincreasing on h ≥ 1 and finitely supported.
  <2>3. Abel: for F nonnegative and nonincreasing, Σ_{h≤M} F(h)(1[q|h] − 1/q) ∈ [−F(1), 0].
        PROOF: Lean `abel_bound`, `abs_abel_bound`.
  <2>4. So |inner| ≤ Σ_q κ_a(q) F_a(1) = V(a+1)/((a+1)V(a)) ≤ 1/(a+1).
<1>4. Var R_D = Σ_d Var(I_d)/d² + 2 Σ_{a<d2} Cov(I_a, I_d2)/(a·d2), with
      Cov = V(a)V(d2)(C_a(h) − 1). Diagonal: Var(I_1) = 0 and Var(I_d) ≤ 1/4, so it is
      ≤ (π²/6 − 1)/4. Off-diagonal: ≤ 2 Σ_a (V(a)/a)·1/(a+1) ≤ 2 Σ 1/(a(a+1)) = 2.   QED A
<1>5. Transfer. For n > D:
  <2>1. Each d ≤ D with I_d(n) = 1 is selected in both conventions (forced rough; Lean
        `rough_forced`). So S_b(n) ≥ L(n) ≥ R_D(n).
  <2>2. R_D(n) depends only on n mod P(D), so the density of {n : R_D(n) ≤ T} equals
        Pr(R_D(X) ≤ T).
  <2>3. E_D := Σ_{d≤D} V(d)/d ≥ c log log D → ∞ (Mertens).
  <2>4. Chebyshev: upper density of {S_b ≤ T} ≤ Pr(R_D ≤ T) ≤ 2.17/(E_D − T)² for E_D > T.
        Let D → ∞.
  <2>5. If every set {S_b ≤ T} has density 0, the standard diagonal argument gives a density-one
        set along which S_b → ∞.                                                    QED B
```

## Gap register

| ID | Step | Status |
|---|---|---|
| A1 | <1>1 CRT two-point law | written. The finite one- and two-offset product counts are in SieveCounts.lean (`card_surviveOne`, `card_surviveTwo`); the transport to Ẑ is not formalised |
| A2 | <1>2 expansion | local identities Lean-compiled; the full product expansion over primes ≤ a is not formalised |
| A3 | <2>3 Abel | **Lean-compiled** (`RoughVariance.lean`, standard axioms) |
| A4 | <1>4 assembly | written; elementary |
| B1 | <2>3 Mertens lower bound | accepted background (classical); not formalised |
| B2 | <2>5 diagonal argument | standard; written only |
| B3 | quantitative rate in N | **not obtained.** For a fixed D the period P(D) ≈ e^D, so D cannot depend on n; Li's beta-sieve route is needed for rates |

## Numerics (check_variance.py, exact closed-form densities; separate from Monte Carlo)

D = 3000: E R_D = 2.314 and Var R_D ≈ 0.059 (off-diagonal truncated at a ≤ 300). The largest
|inner|·(a+1) for a ≤ 300 is 0.349 (claim ≤ 1). The Monte Carlo values in 06-NUMERICS.md
(Var ≈ 0.060, flat in D) agree.

## Relation to Li

Li's two-point local density (his (4.8), Remark 4.2) is the same product as <1>1. His
finite-interval proof bounds the normalised main-term sum (4.27) by ≪ (log log Y)². Theorem A
gives an O(1) bound for the exact covariance sum, but only in the complete-period model. It
does **not** give O(1) variance for L(n) over actual integers; Li's Remark 4.10 records that
(4.35) is open because of the tail d > Y. (Li's text was read from the arXiv PDF extraction;
some displays were garbled.) We do not
claim novelty for Theorem A either; this is a standard Gallagher-type computation, and we have
not searched the sieve literature for it.

Remark (sharper constant, not needed). For a = 1, C_1 ≡ 1, so the a = 1 terms vanish; for a ≥ 2, V(a) ≤ 1/2. The off-diagonal is therefore at most Σ_{a≥2} 1/(a(a+1)) = 1/2, and Var R_D ≤ 1/2 + (π²/6−1)/4 < 0.67. The exact numerical value is about 0.059.
