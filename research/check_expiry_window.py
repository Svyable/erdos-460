"""Independent finite tests. Use division, exact fractions and actual history."""
from fractions import Fraction as F
from math import gcd, isqrt


def least(m):
    if m == 1:
        return float("inf")
    return next((i for i in range(2, isqrt(m)+1) if m % i == 0), m)


def rough(m, d):
    return all(m % i for i in range(2, d+1))


def mass(n, marks):
    return sum(F(1, n-m) for m in marks)


checks = 0
for n in range(1, 121):
    all_marks = range(1, n)
    forced = {m for m in all_marks if rough(m, n-m)}
    for anchored in (False, True):
        chosen = []
        for m in reversed(all_marks):
            if (not anchored or gcd(n, m) == 1) and all(gcd(m, x) == 1 for x in chosen):
                chosen.append(m)
        assert forced <= set(chosen)
    for H in range(1, n+1):
        if n > 2**H:
            continue
        old = {m for t in range(n-H, n+1) for m in range(1, t-H+1)
               if rough(m, t-m)}
        # Earliest allowed time maximizes each original reciprocal.
        original = sum(F(1, max(H, n-H-m)) for m in old)
        assert original <= mass(n, forced) + 4
        assert original <= mass(n, old) + 1
        expired = old - forced
        labels = [least(m) for m in expired]
        assert len(labels) == len(set(labels))
        assert all(H < least(m) <= n-m < least(m)+H for m in expired)
        assert sum(F(1, p) for p in labels if p <= H*H) <= 2
        assert sum(F(1, p) for p in labels if p > H*H) <= 1
        assert mass(n, expired) <= 3
        checks += 1

# Mutate the age restriction. Count distinct marks, never repeated visits.
# The first collision of expiry labels invalidates the injectivity step.
def bad(n, H):
    old = {m for t in range(n-H, n+1) for m in range(1, t)
           if rough(m, t-m) and not rough(m, n-m)}
    return sorted((least(m), m) for m in old)


assert bad(6, 3) == [(2, 2), (2, 4), (3, 3)]
print(checks, "windows passed. Age mutation repeats prime 2 at n=6, H=3.")
