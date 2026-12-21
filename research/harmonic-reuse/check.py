"""Check actual least factors and all prefixes in each fibre."""
from fractions import Fraction
from math import isqrt


def least(m):
    return next((d for d in range(2, isqrt(m)+1) if m % d == 0), m)


def slot(p, start, i):
    return start + p * (6*(i//2) + 2*(i%2))


count = 0
for n in range(2, 501):
    acc = {}
    for a in range(1, n):
        p = least(n-a)
        if not 5 <= p <= a:
            continue
        start, i, mass, cap = acc.get(p, (a, 0, Fraction(), Fraction()))
        first = slot(p, start, i)
        assert first <= a
        mass += Fraction(1, a)
        cap += Fraction(1, first)
        assert mass <= cap
        acc[p] = start, i+1, mass, cap
        count += 1
for k in range(101):
    n = 30*k+10
    xs = [slot(5, 5, i) for i in range(k)]
    assert all(a < n and least(n-a) == 5 for a in xs)
print(count, "prefix checks and 101 equality witnesses passed")
