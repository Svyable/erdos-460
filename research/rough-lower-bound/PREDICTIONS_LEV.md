# Pre-registered predictions for the Lemma LEV test (written before the main run)

Written 2026-12-16 ~00:35 CT. Disclosure: one pilot run was done first to check the code
(n = 1000000000039, eta = 0.5, A = 1000/3000/10000 gave R = +9.4/-29.6/-18.4 against
A/log A = 145/375/1086). Everything below was written after that pilot and before any other run.

Object: Rosser-Iwaniec linear-sieve (beta = 2) lower-bound weights lambda_d, level D = A^(2+eta),
sifting primes p < z = 2A, interval I = (n-2A, n-A] of length A.
R(n,A) = sum_d lambda_d r_d = sum_{m in I} theta(m) - A sum_d lambda_d/d,
where theta(m) = sum_{d | (m,P(z))} lambda_d. Theorem C needs |R| = o(A/log A); for
positivity at a given scale it needs R > -main, where main = A sum lambda_d/d.
Scales A in {1000, 1500, 2000, 3000, 5000, 7000, 10000, 20000}; eta in {0.25, 0.5}.
Families: 30 random n in [1e12, 2e12] (seed 4600); primorial multiples k*31# (k = 5..9);
greedy-CRT adversarial n (primes <= 31, aimed at the band [1000,2000) and at the weighted union of all bands).

Q1 (sanity, proved inequality): sum theta <= S for every run. Falsified = code bug.
Q2 (square-root cancellation, random n): median |R|/sqrt(A) lies in [0.3, 3] at every scale and does not
   grow by more than 3x from A = 1000 to A = 20000. Consequence: median |R|/(A/log A) decreases with A.
   Falsified if either fails.
Q3 (positivity margin, random n): for A >= 3000, at least 90% of random n have |R| < main/2.
   Falsified otherwise.
Q4 (primorial multiples): at each scale the median |R|/(A/log A) is within a factor 3 of the random median.
   Falsified otherwise.
Q5 (adversarial): at the targeted band (A = 1000), the adversarial S and R fall below the random
   10th percentile. At non-targeted scales A >= 5000 they fall inside the random 5-95% range.
   Falsified if either fails.
Q6 (eta): |R| at eta = 0.25 is within a factor 2 of |R| at eta = 0.5 (median, each scale);
   main(eta = 0.25) < main(eta = 0.5). Falsified otherwise.

## Part B: huge n (written 2026-12-16 ~00:55 CT, after Part A results, before any Part B run)

Part A (n in [1e12,2e12]) had log A/log n between 0.25 and 0.36, which is not the n^{o(1)} regime. Observation that
motivates Part B: for random n every quantity above depends only on n mod P(2A), so the height of n
matters only through **which residue vectors a given size of n can realise**. Part B uses rosser_big.c
(validated to agree exactly with rosser.c at n = 1000000000039, A = 3000).
Digits d in {30, 60, 100}. y_d = largest y with P(y) <= 10^d. eta = 0.5. A in {1000, 2000, 5000, 10000, 20000}.
Families: 10 random d-digit n; primorial k*P(y_d), k = 1..3; advBand = greedy CRT over all primes <= y_d
aimed at the band [1000,2000), plus k*P(y_d), k = 1..3; advMulti = the same with weights 1/a on [1000,40000).

B1 (random): median |R|/sqrt(A) in [0.05, 0.5] at every scale and digit count; no vacuous run (main+R <= 0).
B2 (CRT kill at the target): advBand at A = 1000 has S <= 0.25 x random median S at 100 digits, and
    S <= 0.7 x random median at 30 digits. Falsified otherwise.
B3 (no spill-over): advBand at A >= 5000 has R inside the random [min,max] at each scale (allowing 1 exception per scale).
B4 (primorial excess): at 100 digits (y ~ 230 < A < y^2) the primorial S exceeds the random median S at
    a majority of scales. Falsified otherwise.
