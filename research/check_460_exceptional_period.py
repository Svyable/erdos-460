#!/usr/bin/env python3
"""Independent checker for the exceptional-period / second-moment lane.

Reimplements Rough/bandWeight from scratch (exact Fractions) and checks:
- positive: bandWeight(n + j*M, k) == bandWeight(n, k) for M = product of
  primes below the band top, and bad translates count >= J in [n, n+J*M);
- falsifier/boundary: a non-period shift (M=30 at k=2, missing prime 7)
  does change bandWeight; moment data at the cap is compatible with f(0)=0;
- Paley-Zygmund finite inequality on deterministic pseudo-random windows;
- elimination criterion: deficit < (1-t)*J over J periods => n good,
  tested on every n in a range where the hypothesis holds, and the
  converse direction (bad n => deficit >= (1-t)*J).
Guards are explicit raises so the checker survives `python3 -O`.
Computational only; proves nothing about (i)/(iii).
"""
from fractions import Fraction
import random


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def rough(n, a):
    return all((n - a) % p != 0 for p in range(2, a + 1) if is_prime(p))


def band_weight(n, k):
    return sum(Fraction(1, a) for a in range(2 ** k, 2 ** (k + 1))
               if a < n and rough(n, a))


def period(k):
    m = 1
    for p in range(2, 2 ** (k + 1)):
        if is_prime(p):
            m *= p
    return m


def main():
    # Positive: periodicity + bad propagation.
    for k in (1, 2, 3):
        M = period(k)
        for n in range(2 ** (k + 1), 2 ** (k + 1) + 60):
            base = band_weight(n, k)
            for j in (1, 2, 3):
                check(band_weight(n + j * M, k) == base,
                      f"periodicity fails k={k} n={n} j={j}")
    # Bad example: k=3, n=17, bandWeight=0 < t=1/20; J=3 periods of 30030.
    k, n, t, J = 3, 17, Fraction(1, 20), 3
    M = period(k)
    check(band_weight(n, k) < t, "bad example is not bad")
    bad = sum(1 for m in range(n, n + J * M) if band_weight(m, k) < t)
    check(bad >= J, f"bad count {bad} < J={J}")
    print(f"bad propagation: k={k} n={n} M={M} J={J} bad_count={bad} "
          f"density={bad / (J * M):.6f} >= 1/M={1 / M:.6f}")

    # Boundary/falsifier: M=30 is NOT a period at k=2 (prime 7 missing).
    diffs = [(n, band_weight(n, 2), band_weight(n + 30, 2))
             for n in range(8, 200) if band_weight(n, 2) != band_weight(n + 30, 2)]
    check(diffs, "non-period shift unexpectedly preserved bandWeight")
    print(f"non-period boundary: M=30 k=2 first diff n={diffs[0][0]} "
          f"{diffs[0][1]} -> {diffs[0][2]} ({len(diffs)} diffs in [8,200))")

    # Elimination criterion, both directions, k=2 (M=210), J=2, t=1/20.
    k, J, t = 2, 2, Fraction(1, 20)
    M = period(k)
    fired = 0
    for n in range(2 ** (k + 1), 2 ** (k + 1) + 210):
        deficit = sum(1 - band_weight(m, k) for m in range(n, n + J * M))
        if deficit < (1 - t) * J:
            fired += 1
            check(band_weight(n, k) >= t,
                  f"elimination criterion violated at n={n}")
        if band_weight(n, k) < t:
            check(deficit >= (1 - t) * J,
                  f"bad n={n} with deficit below threshold")
    print(f"elimination criterion k=2: hypothesis fired {fired}/210 times "
          f"(mean deficit must be < {(1 - t) / M} ~ {float((1 - t) / M):.5f})")

    # Paley-Zygmund finite form on deterministic windows.
    rng = random.Random(460)
    for trial in range(200):
        W = list(range(rng.randint(1, 40)))
        f = [Fraction(rng.randint(0, 100), 100) for _ in W]
        tt = Fraction(rng.randint(0, 100), 100)
        s1 = sum(f)
        if s1 > tt * len(W):
            good = sum(1 for x in f if x >= tt)
            s2 = sum(x * x for x in f)
            check((s1 - tt * len(W)) ** 2 <= good * s2,
                  f"Paley-Zygmund fails trial={trial}")
    print("Paley-Zygmund: 200 deterministic windows OK")

    # Falsifier: moments at cap, zero present.
    for m in (0, 1, 5, 100):
        f = [Fraction(0)] + [Fraction(1)] * m
        check(sum(f) >= m and sum(x * x for x in f) >= m, "moment falsifier")
        check(sum((1 - x) ** 2 for x in f) <= 1 and f[0] == 0,
              "deficit falsifier")
    print("second-moment falsifier: mean/second moment at cap, f(0)=0, OK")
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
