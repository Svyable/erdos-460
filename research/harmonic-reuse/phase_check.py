"""Independent least-divisor classification and term-by-term checks."""
from math import isqrt
from fractions import Fraction


def least(x):
    return next((d for d in range(2, isqrt(x)+1) if x % d == 0), x)


def fibres(n):
    hits = {}
    for a in range(1, n):
        p = least(n-a)
        if 5 <= p <= a:
            hits.setdefault(p, []).append(a)
    return hits


def slots(p, a, n, k):
    gap = 2 if n % 3 == (p+a) % 3 else 4
    return [a + p*(6*(i//2) + gap*(i%2)) for i in range(k)]


packets = delayed = 0
for n in range(1, 601):
    actual = cap = Fraction()
    for p, xs in fibres(n).items():
        # Every starting hit, including packets with an omitted prefix.
        for i, a in enumerate(xs):
            ys = slots(p, a, n, len(xs)-i)
            assert all(x >= y for x, y in zip(xs[i:], ys))
            packets += 1
            delayed += len(ys) > 1 and ys[1] == a+4*p
            if i == 0:
                actual += sum(Fraction(1, x) for x in xs)
                cap += sum(Fraction(1, y) for y in ys)
    assert actual <= cap

for k in range(101):
    n = 30*(k+1)
    assert fibres(n)[5][:k] == slots(5, 5, n, k)

assert fibres(130)[5][:4] == [5, 15, 35, 45]
assert fibres(130)[7][:4] == [11, 39, 53, 81]
assert fibres(220)[5][:2] == [5, 15]
assert fibres(220)[11][:2] == [11, 33]
print(packets, "packets,", delayed, "delayed packets, joint checks and equality witnesses passed")
