"""Exact independent check of the normalized loads and a failed mutation."""
from fractions import Fraction as F
from math import gcd


def omega(x):
    count = 0
    for p in range(2, x + 1):
        if x % p == 0:
            count += 1
            while x % p == 0:
                x //= p
    return count


def check(n, marks):
    H = sum(F(1, n-x) for x in range(1, n))
    loads = dict.fromkeys(marks, F(0))
    raw = F(0)
    for x in range(1, n):
        hits = [m for m in marks if m < x and gcd(x, m) > 1]
        assert len(hits) <= omega(x)
        raw += F(len(hits), n-x)
        for m in hits:
            loads[m] += F(1, (n-x)*omega(x))
    assert sum(loads.values()) <= H
    assert sum(F(1, n-m) for m in marks if loads[m]*(n-m) >= H) <= 1
    return raw, H


for N in range(257):
    for anchor in (False, True):
        A = []
        for a in range(N-1, 0, -1):
            if (not anchor or gcd(N, a) == 1) and all(gcd(m, a) == 1 for m in A):
                A.append(a)
        check(N, A)

# Pairwise coprime, as required by capacity. Remove the divisor count.
raw, total = check(11, [2, 3, 5, 7])
assert raw == F(709, 210) > total == F(7381, 2520)
print("514 scans passed. Unnormalized capacity fails at n=11.")
