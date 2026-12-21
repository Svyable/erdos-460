"""Independent finite checks by literal trial division and smaller LCM endpoints."""
from math import lcm


def prime(p):
    return p > 1 and all(p % d for d in range(2, p))


def first(n, a):
    return next((d for d in range(2, a+1) if (n-a) % d == 0), None)


def ternary(a):
    while a % 3 == 0:
        a //= 3
    return a == 1


chains = offsets = 0
for D in range(151):
    m = lcm(*(d for d in range(1, D+1) if d % 3))
    for r in [1, 2]:
        n = next(t*m for t in range(D//m+1, D//m+5) if (t*m) % 3 == 3-r)
        for a in range(1, D+1):
            assert (first(n, a) is None) == ternary(a)
            offsets += 1
        for p in range(5, D+1):
            if not prime(p) or p % 3 != r:
                continue
            a = p
            while a <= D:
                assert first(n, a) == p
                a *= 3
                chains += 1

for n in range(2, 2001):
    for p in range(5, min(70, (n-1)//3)+1):
        if first(n, p) == p and first(n, 3*p) == p:
            assert p % 3 == 3-n % 3
print(offsets, "offsets and", chains, "chain hits checked, necessity through n=2000")
