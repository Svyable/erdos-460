#!/usr/bin/env python3
"""Exact-arithmetic controls for the complete rough-tail L2 theorem.

Regression checker only; the Lean file provides the proof.
"""
from fractions import Fraction
from math import lcm, prod


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def primes_upto(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, int(p**0.5) + 1))]


def is_rough(a, n, primes):
    return all((n - a) % p != 0 for p in primes if p <= a)


def moments(L, D, ps):
    period = prod(ps)
    den = lcm(*range(1, D + 1))
    total = total_sq = 0
    for n in range(period):
        value = sum(den // a for a in range(L + 1, D + 1)
                    if is_rough(a, n, ps))
        total += value
        total_sq += value * value
    mean = Fraction(total, period * den)
    variance = Fraction(total_sq, period * den * den) - mean * mean
    return mean, variance


def covariance(D, a, b):
    ps = primes_upto(D)
    P = prod(ps)
    ma = sum(is_rough(a, n, ps) for n in range(P))
    mb = sum(is_rough(b, n, ps) for n in range(P))
    mab = sum(is_rough(a, n, ps) and is_rough(b, n, ps)
              for n in range(P))
    return Fraction(P * mab - ma * mb, P * P * a * b)


def main():
    tested = 0
    for D in range(1, 14):
        ps = primes_upto(D)
        for L in range(1, D + 1):
            mean, var = moments(L, D, ps)
            diagonal = sum((Fraction(1, a * a)
                            for a in range(L + 1, D + 1)), Fraction())
            telescoping = Fraction(1, L) - Fraction(1, D)
            check(0 <= var <= diagonal <= telescoping,
                  f"failed L={L},D={D}: mean={mean}, var={var}, diag={diagonal}, bound={telescoping}")
            tested += 1
    c24 = covariance(4, 2, 4)
    check(c24 == Fraction(1, 48), f"sparse pair falsifier changed: {c24}")
    check(covariance(4, 2, 3) + covariance(4, 2, 4) <= 0,
          "complete row lost its sign")
    print(f"PASS: {tested} exact complete-interval L2 checks; positive sparse covariance={c24}")


if __name__ == "__main__":
    main()
