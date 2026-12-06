# 6. Numerical sanity checks

All code is in `review/numerics/`. Raw data is compressed under `data/`. The checkers are
separate implementations: `greedy_exact.c` (spf sieve plus a used-prime set) is checked against
`check_greedy.py` (a literal gcd scan with exact Fractions). There are 0 mismatches for n ≤ 1,500,
for both conventions and for U(n).

## Exact greedy, n ≤ 60,000 (`analyze_exact.out`)

| N | mean P_noZero | mean P_zero | mean U(n) | mean proper-first greedy |
|---|---|---|---|---|
| 1,000 | 0.5747 | 0.2583 | 0.9933 | 0.8479 |
| 10,000 | 0.6187 | 0.3014 | 1.0523 | 0.9032 |
| 60,000 | 0.6413 | 0.3239 | 1.0826 | 0.9298 |

- U(n) = Σ_p 1/d_min(p), where d_min(p) is the least d ≥ p with P⁻(n−d) = p. It is an upper
  bound for the proper weight of **every** admissible family, by least-prime injectivity. Its
  running mean peaks at 1.083. The 42N bound is therefore correct but loose by a factor of about 40.
- Over all N ≤ 60,000, the largest running means are 0.641 (no-zero) and 0.324 (zero-included).
- The window claim says some n ∈ (m, 2m] has P ≤ 84. Observed max_m min_{(m,2m]} P is 0.150
  (no-zero), 0.137 (zero-included) and 0.773 (U).
- max P_noZero = 1.603 at n = 30030 = 13#. max P_zero = 0.870 at n = 14282. The limsup grows
  very slowly, as expected from ½Σ_{p≤y}1/p with n ≈ (y+3)!.
- Exact zeros: no-zero {1,2,3,5,7,11}; zero-included {1,2,3,4,5,6,7,9,10,11,15,21}. Both match C7,
  and no further zeros occur up to 60,000.

## Lemma checks (`check_lemmas.out`)

- (a) Factorial forcing on whole progressions n = kM+s, y = 3, 4, 5: PASS.
- (b) Small-prime suppression, 24,622 inputs, y ∈ {3,5,7,11,13}: PASS.
- (c) Proper blocks partition the non-reserved primes, n ≤ 2,500, both conventions: PASS.
- (d) Σ_{m≤N} k(P⁻(m))/N ≤ 0.696 for N ≤ 10^6 (claim ≤ 20). max D_j/bound = 0.058.
- (e) Level reciprocal-prime sums for k = 0..3: 0.833, 0.511, 0.640, 0.684 (claim ≤ 2).
- (f) Far weight per n ≤ 0.885 for n ≤ 3,000 (claim ≤ 2).

## Profinite truncations V_D (4,000 Haar samples, `profinite.c`)

| D | E V_D noZero | E V_D zero | Pr(V_D = 0) noZero / zero |
|---|---|---|---|
| 10 | 0.3715 ± 0.005 | 0.0569 ± 0.002 | 0.277 / 0.690 |
| 10^3 | 0.5771 | 0.2582 | 0 / 0 |
| 10^6 | 0.6876 ± 0.005 | 0.3686 ± 0.002 | 0 / 0 |

- Convergence in D is slow. The increments per decade are consistent with a tail of order
  log log D/log D, matching the heuristic Σ_{p>D/log D} log log p/(p log p). Heuristic fits put
  E V roughly in [0.80, 0.92] (no-zero) and [0.48, 0.61] (zero-included). **This is an
  extrapolation, not a measurement.** Either way it is far below the proven 42.
- The sample maxima of V at D = 10^6 are 1.57 and 0.82. The upper tail is extremely thin, which
  is consistent with (and much stronger than) the exponential-tail claim.
- No mass near 0 at large D, consistent with C6.

## Zero-liminf cylinders (X ≡ −c mod primes ≤ y, D = 10^6, 300 samples)

| y | E[V_D] (zero-included, c = 0) | E[V_D] (no-zero, c = 1) | (1+log log y)/log y |
|---|---|---|---|
| 16 | 0.270 | 0.248 | 0.73 |
| 256 | 0.133 | 0.127 | 0.49 |
| 4096 | 0.066 | 0.064 | 0.37 |
| 65536 | 0.020* | 0.020* | 0.31 |

\*The truncation at D = 10^6 matters when y is large, because proper offsets need d > y. These
values are lower bounds on the conditional mean. They are consistent with the claimed decay
but cannot confirm the upper bound. The suppression claim (no proper offsets ≤ y) is visible:
V_{10^4} = 0 exactly for y = 65536.

## Rough-only sum (motivates the next step)

R_D(X) = Σ_{a≤D} (1/a)·1[X−a has no prime ≤ a], from 3,000 Haar samples (`rough_profinite.c`):

| D | E R_D | Var R_D | Var/E² | sample min |
|---|---|---|---|---|
| 10 | 1.655 | 0.0649 | 0.024 | 1.000 |
| 10^3 | 2.235 | 0.0600 | 0.012 | 1.589 |
| 10^6 | 2.623 | 0.0599 | 0.0087 | 1.978 |

The variance is **flat** in D (≈ 0.060) while the mean grows like e^{−γ} log log D + const.
Numerically, the tail Σ_{D₀<a≤D} is almost deterministic.
