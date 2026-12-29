# Computed results (exact finite computations), scored against PREDICTIONS.md

Reproduce: gcc -O2 -o bands bands.c -lm; gcc -O2 -o adversary adversary.c; gcc -O2 -o model model.c;
python3 run_bands.py (≈1 min); ./adversary 1000000 1000; ./adversary 10000000 56;
./model 7 100000; ./model 11 100000; ./model 13 20000; python3 sieve_lp.py (needs scipy).
Raw outputs: bands_raw.csv, bands_summary.txt, adversary_*.txt, model_out.txt, sieve_lp_out.txt, buchstab_check.txt.

## 1. Bands for random n ∈ [10⁹,10¹⁰] (300 samples, seed 460, a ≤ 10⁶)

| k | A | rough obs/pred | Buchstab ω(u)e^γ | T3 obs/pred | T3/rough |
|---|---|---|---|---|---|
| 6 | 64 | 1.013 | – | 1.000 | 0.69 |
| 8 | 256 | 1.004 | – | 1.004 | 0.70 |
| 10 | 1024 | 1.011 | – | 0.992 | 0.68 |
| 12 | 4096 | 1.004 | – | 0.999 | 0.69 |
| 13 | 8192 | 0.986 | 0.990 | 0.998 | 0.71 |
| 14 | 16384 | 0.956 | 0.961 | 1.002 | 0.73 |
| 15 | 32768 | 0.924 | 0.921 | 0.999 | 0.76 |
| 16 | 65536 | 0.922 | 0.913 | 1.000 | 0.76 |
| 17 | 131072 | 0.973 | 0.968 | 1.001 | 0.72 |
| 18 | 262144 | 1.028 | 1.023 | 1.000 | 0.68 |
| 19* | 524288 | 1.081 | 1.078 | 0.845* | 0.59 |

\* Band 19 is truncated at a ≤ 10⁶. Its T3 prediction did not account for the truncation (an artifact).
Pooled obs/pred for A ≥ 64 is 1.030.

* **P1 not falsified** (max deviation 8.1% < 15%; pooled ratio 1.030 is inside [0.95,1.05]). The
  systematic deviation for A ≥ n^{0.4} is explained to within 1% by Buchstab's ω(u). The
  independent-residue model V(a) is correct only for A = n^{o(1)}.
* **P2 partly falsified.** Classes C0, C1 and C2 match within 3% up to A = n^{0.4}, and C2 is +9% at 2^16.
  Class C3 (least killer in (A,a]) deviates (×1.43 at 2^14, ×0.59 at 2^16) and is exactly 0
  for A ≥ √n, as NOTES §0.1 proves. The model is wrong for C3 at finite u.
* **P3 confirmed** (T3 within 1% for A ≤ 2^18; T3/rough between 0.68 and 0.76, prediction 0.69).

## 2. Primorial families (P = 23#, k = 5..44; and 29#)

The primorial model (rough ⇒ (a,P(y)) = 1, then independent) matches within 3% for bands
16 ≤ A ≤ 8192. Above that, the same Buchstab factor applies as for random n. **P4 confirmed.**
Short sums Σ_{2≤a≤10⁶} rough 1/a (medians):

| family | median | min | max |
|---|---|---|---|
| random (300) | 1.621 | 0.994 | 2.056 |
| kP23 (40) | 0.887 | 0.835 | 0.939 |
| kP23+1 (40) | 1.380 | 1.329 | 1.431 |
| kP23+12 (40) | 1.174 | 1.132 | 1.230 |
| P29, P29+1, P29+12 | 1.169 | 0.882 | 1.376 |

The random-model mean is 1.620, which matches the random median. Primorial n lose ≈ 0.73, all of it
in bands ≤ y, and gain a little in (y, y²): ×1.33 at A = 32 and ×1.28 at A = 64.

## 3. Exact adversary over all n ∈ (N, 2N]

| N | X | mean R_X | min R_X | minimiser | (min−1)/(mean−1) |
|---|---|---|---|---|---|
| 10⁶ | 1000 | 2.2288 | 1.4844 | 1689870 = 2·3·5·7·13·619 | 0.39 |
| 10⁷ | 56 | 1.9341 | 1.1664 | 13273260 = 2²·3·5·7·11·13²·17 | 0.18 |

All 12 smallest values are at n divisible by 30 in both runs (**P5a confirmed**). **P5b is falsified
at N = 10⁷, X = N^{1/4} = 56** (0.18 < 0.2): this X lies inside the CRT-free range
(17# = 510510 ≤ 2·10⁷), so the adversary kills almost the whole short range. Band weights of
the N = 10⁶ minimiser for A = 8..512 are 0.091, 0.076, 0.063, 0.073, 0.065, 0.067, 0.050,
about the random-model level e^{−γ} ln2/ln(1.5A) ≈ 0.11–0.06.

## 4. Budget model (residues free mod p ≤ y, larger primes independent)

| y | X | vectors | all-zero | min | mean | max |
|---|---|---|---|---|---|---|
| 7 | 10⁵ | 210 | 1.9645 | 1.9645 | 2.5180 | 2.9336 |
| 11 | 10⁵ | 2310 | 1.9147 | 1.9147 | 2.5180 | 2.9698 |
| 13 | 2·10⁴ | 30030 | 1.7872 | 1.7872 | 2.4335 | 2.9155 |

The argmin is the all-zero (primorial) vector each time. **P6 confirmed.**

## 5. Lens 2: covering LP and Type-I dual (sieve_lp.py)

| z | Jacobsthal j(P(z)) (TRUE > 0 from) | first h with Type-I LP > 0 | h_LP/z² | FRAC LP |
|---|---|---|---|---|
| 7 | 10 | 14 | 0.29 | 0 everywhere |
| 11 | 14 | 30 | 0.25 | 0 everywhere |
| 13 | 22 | 30 | 0.18 | 0 everywhere |
| 17 | 26 | 60 | 0.21 | 0 everywhere |

The Type-I LP is ≤ 0 for all h ≤ 2z (**P7 confirmed**). For large h, LP → h·V(z) from below
(e.g. z = 13, h = 1352: TRUE 254, LP 236, hV 259). The Jacobsthal values agree with the known
j(210) = 10, j(2310) = 14, j(30030) = 22, j(510510) = 26.
