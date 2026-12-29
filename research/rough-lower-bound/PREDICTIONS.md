# Pre-registered predictions (written before any run)

Written 2026-12-16 ~00:20 CT, before running bands.c / adversary.c / model.c / sieve_lp.py.
Notation: V(t) = prod_{p<=t}(1-1/p), L = ln n, band k is a in [A,2A), A = 2^k.
"Smallest killer" of a non-rough a = least prime p <= a with p | n-a.
Classes: C0: p <= L; C1: L < p <= max(L, sqrt A); C2: up to A; C3: (A, a].

P1 (H1, random n in [1e9,1e10], 300 samples, window a <= 1e6).
  Mean rough count per band = sum_{a in band} V(a) (independent-residue model).
  Falsified if some band with A >= 64 has |obs/pred - 1| > 0.15,
  or the pooled ratio over A >= 64 is outside [0.95, 1.05].
P2 (H3 kill attribution, same samples). Mean count in class Cj =
  sum_a [V(b_{j-1} ^ a) - V(b_j ^ a)]. Falsified if a class with predicted
  mean >= 20 per band (A >= 256) is off by more than 15%.
P3 (H3 single kills). T3 = #{a in band : some prime p in (A,a] divides n-a}
  (at most one a per p). Predicted mean sum_{A<p<2A} (2A-p)/p, approx
  (2 ln 2 - 1) A/ln A. Predicted ratio T3 / rough-count ~ 0.69 for large A.
  Falsified if T3 ratio obs/pred outside [0.9, 1.1] for A >= 1024, or the
  T3/rough ratio outside [0.5, 0.9] for A >= 4096.
P4 (primorial n = kP(y), P = 23#, 29#; also +1 and +12 shifts).
  For n = kP(y): rough a <= y is only a = 1; for a > y the model is
  1[(a,P(y))=1] prod_{y<q<=a}(1-1/q). Predicted: bands A >= y^2 match this
  model within 20% after averaging over k; first block (y, y^2] matches the
  prime-model within 25%. Falsified otherwise.
P5 (exact adversary, all n in (N,2N], N = 1e6 with X = N^(1/2) and N = 1e7
  with X = N^(1/4)). Predicted: (a) the 10 minimisers of R_X are all
  divisible by 2*3*5 (falsified if fewer than 8 of 10 are); (b) the minimum
  of R_X - 1 is at least 0.2 * (mean of R_X - 1) (falsified if smaller).
P6 (budget model, residues mod p <= y free, primes > y independent).
  Predicted argmin over all residue vectors is the all-zero vector
  (primorial). Falsified if any vector gives a strictly smaller model weight.
P7 (sieve-LP dual, lens 2). For sifting primes <= z and interval length h,
  the best Type-I certificate (lower-bound sieve weights with exact
  worst-case remainders) is <= 0 whenever h <= z (rough-band regime), and is
  positive only for h well beyond the Jacobsthal length. Falsified if the LP
  certifies a positive count at some h <= z.
