"""Exact finite regression for research/PeriodVarianceRowSign.md (not a proof).

1. Prefix-sign lemma: for S = primes <= a, every prefix sum over h = 1..H of
   c(h) = prod_{p in S} (p - 2 + [p | h]) is at most H * prod (p-1)^2/p.
2. Period variance of R_D(n) = sum_{1<=a<=D} [no prime p<=a divides n-a]/a over one
   period D# is at most 2 (exact rational arithmetic).
"""
from fractions import Fraction
from math import prod

def primes_le(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p**0.5) + 1))]

def prefix_check(a, H):
    S = primes_le(a)
    mean = prod(Fraction((p - 1) ** 2, p) for p in S)
    run, worst = 0, Fraction(0)
    for h in range(1, H + 1):
        run += prod(p - 2 + (1 if h % p == 0 else 0) for p in S)
        worst = max(worst, run - h * mean)
        assert run <= h * mean, (a, h)
    return worst

def period_variance(D):
    P = prod(primes_le(D))
    ps = {a: primes_le(a) for a in range(1, D + 1)}
    vals = []
    for n in range(P):
        s = Fraction(0)
        for a in range(1, D + 1):
            if all((n - a) % p for p in ps[a]):
                s += Fraction(1, a)
        vals.append(s)
    mu = sum(vals) / P
    return sum((v - mu) ** 2 for v in vals) / P

if __name__ == "__main__":
    for a in range(1, 14):
        w = prefix_check(a, 3000)
        print(f"prefix a={a:2d}: max_H (sum c - H*mean) = {float(w):.6f} (<= 0)")
    for D in range(1, 14):
        v = period_variance(D)
        assert v <= 2
        print(f"D={D:2d}: periodVar R_D = {float(v):.6f}")
