"""Independent exact controls for positive wheel shifts, including growing h."""
from fractions import Fraction
from math import isqrt, prod


def least_factor(n):
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return d
    return n


def offsets(n, lo, hi):
    return {a for a in range(lo, hi + 1) if n-a == 1 or least_factor(n-a) > a}


def mass(xs):
    return sum((Fraction(1, a) for a in xs), Fraction(0))


def require(condition, context):
    if not condition:
        raise AssertionError(context)


cases = 0
for y in range(5, 18):
    wheel = prod(p for p in range(2, y+1) if least_factor(p) == p)
    for multiple in (1, 2, 3):
        for h in range(2, y):
            actual = offsets(wheel*multiple+h, 1, y)
            copied = offsets(h, 1, h-1)
            require(actual == copied | {h+1}, (y, multiple, h, actual, copied))
            require(mass(actual) == mass(copied) + Fraction(1, h+1), "mass")
            cases += 1

# Adversarial controls: remove a wheel prime, or omit the h >= 2 hypothesis.
require(offsets(82, 1, 5) != offsets(2, 1, 1) | {3}, "missing wheel prime")
require(offsets(31, 1, 5) == {1, 2}, "shift one has a second boundary term")
print(f"{cases} exact shifted-prefix controls; 2 hypothesis-drop controls")
