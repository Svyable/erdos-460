#!/usr/bin/env python3
"""Independent finite oracle, including activated holes and exact reciprocal mass."""
from fractions import Fraction
from math import isqrt

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))

P = [x for x in range(250) if prime(x)]

def rough(m, d):
    return all(m % p for p in P if p <= d)

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

tests = cut = inactive = odd_tests = 0
for M in range(5, 121):
    for Y in range(3, min(36, M-1)):
        holes = [q for q in P if q <= Y and M % q]
        for h in range(1, min(Y, 8)):
            costs = []
            for a in P:
                if not h < a <= Y:
                    continue
                expected = all((M-a) % q for q in holes if q <= a-h)
                direct = rough(M-a, a-h)
                require(expected == direct, (M, Y, h, a, holes))
                tests += 1
                cut += not direct
                inactive += direct and any((M-a) % q == 0 for q in holes)
                if direct:
                    costs.append(Fraction(1, a-h))
            if M % 2:
                for a in range(max(2*h, h+2), min(2*Y, M-2) + 1):
                    if rough(M-a, a-h):
                        require(a % 2 == 0 and not any(
                            a % q == 0 for q in P if q != 2 and q not in holes
                        ), ('odd-centre survivor', M, Y, h, a, holes))
                        odd_tests += 1
            full = sum(Fraction(1, d) for d in range(1, M-h)
                       if rough(M-h-d, d))
            require(sum(costs) <= full, ('mass', M, Y, h))

require(tests and cut and inactive and odd_tests, 'unexercised branch')
require(rough(15, 2) and not rough(15, 3), 'boundary')
require(not rough(30-5, 5), 'h=0 regression')
require(not rough(35-7, 7-1), 'omitted 2 regression')
print(f'{tests:,} reflection checks; {cut:,} blocked, {inactive:,} inactive holes')
print(f'{odd_tests:,} checked odd-centre smooth survivors')
