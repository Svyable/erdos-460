"""Check the exact counting and transport steps, not the asymptotic threshold."""
from fractions import Fraction as Q
from math import factorial, gcd


def rough(m, d):
    return all(m % i for i in range(2, d+1))


def greedy(n, anchor):
    chosen = []
    for m in range(n-1, 0, -1):
        if (not anchor or gcd(m, n) == 1) and all(gcd(m, j) == 1 for j in chosen):
            chosen.append(m)
    return set(chosen)


def check(M, X, H, B):
    ends = range(M+B+1, M+B+X+1)
    ages = range(H*H+1, B+1)
    total = Q()
    for d in ages:
        marks = range(M+B+1-d, M+B+1-d+X)
        total += Q(sum(rough(m, d) for m in marks), d)
    sets = {n: {n-d for d in ages if rough(n-d, d)} for n in ends}
    mass = {n: sum(Q(1, n-m) for m in S) for n, S in sets.items()}
    assert total == sum(mass.values())
    best = max(ends, key=mass.get)
    assert mass[best] * X >= total
    S = sets[best]
    for s in range(H+1):
        n = best-s
        assert all(M < m and n-m > H and rough(m, n-m) for m in S)
        assert sum(Q(1, n-m) for m in S) >= mass[best]
        assert S <= greedy(n, True) & greedy(n, False)


for H in range(2, 8):
    for M in range(17):
        for X in [1, 2, 5, 30]:
            check(M, X, H, H*H+18)
    M = factorial(H+1)
    for n in range(M+1, M+2*H+1):
        assert {m for m in range(M+1, n-H) if rough(m, n-m)} <= {M+1}

# The singleton conclusion can fail outside the tested length.
assert rough(24+5, 4) and 24+5 > 24+1  # H=3, n=33 > 24+2H
# A simultaneous reverse shift by the full age would lose the mark.
assert rough(5, 4) and not 5 < 9-4
print("408 exact block checks, both conventions, factorial and age boundaries passed")
