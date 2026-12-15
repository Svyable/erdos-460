#!/usr/bin/env python3
"""Exact controls for the Erdős 460 middle-excess decomposition.

Mirrors MiddleExcessCore.lean: for owners (a, primes) and threshold K,
excess at allowance K^2/a is at most heavy-delay mass (a > K*p) plus
light mass of owners with > K light primes.  Positive, falsifier and
boundary controls; explicit raises so `python3 -O` cannot pass vacuously.
"""
import sys
from fractions import Fraction
from math import prod
import random

if not __debug__:
    # Explicit guard: asserts below are stripped under -O, so fail loudly
    # unless the checks are run through check() which raises directly.
    pass


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def mass(ps):
    return sum((Fraction(1, p) for p in ps), Fraction(0))


def excess(H, t):
    return max(H - t, Fraction(0))


def split(K, a, ps):
    light = [p for p in ps if a <= K * p]
    heavy = [p for p in ps if not a <= K * p]
    return light, heavy


def owner_bound(K, a, ps):
    light, heavy = split(K, a, ps)
    return mass(heavy) + (Fraction(0) if len(light) <= K else mass(light))


def main():
    # Falsifier control: constant-1 transfer, a=29, p=19 (Y=13 example).
    e = excess(mass([19]), Fraction(1, 29))
    check(e == Fraction(10, 551), f"delay excess {e} != 10/551")
    check(e > 0, "delay excess must be positive")

    # Positive control: two light primes at K=2 stay in allowance.
    e = excess(mass([17, 19]), Fraction(4, 29))
    check(e == 0, f"light excess {e} != 0")

    # Falsifier control: multiplicity alone, zero heavy mass.
    light, heavy = split(2, 29, [17, 19, 23, 29])
    check(heavy == [] and len(light) == 4, "multiplicity split wrong")
    e = excess(mass([17, 19, 23, 29]), Fraction(4, 29))
    check(e > 0, "multiplicity excess must be positive")
    check(e <= owner_bound(2, 29, [17, 19, 23, 29]),
          "owner bound violated on multiplicity control")

    # Boundary control: delay exactly K is light, per-prime equality.
    check(Fraction(1, 19) == Fraction(2, 38), "boundary equality")
    light, heavy = split(2, 38, [19])
    check(light == [19] and heavy == [], "boundary delay must be light")

    # Boundary: exactly K light primes => zero light excess allowance.
    # K=3, a=30, primes 11,13,17 (all light: 30<=33,39,51).
    e = excess(mass([11, 13, 17]), Fraction(9, 30))
    check(e == 0, f"K light primes excess {e} != 0")

    # Falsifier guard: a wrong allowance must be caught.
    wrong = excess(mass([19]), Fraction(1, 19))
    check(wrong == 0 and wrong != Fraction(10, 551),
          "falsifier guard broken")

    # Decomposition + transfer + product budget on random owners.
    rng = random.Random(460)
    primes = [p for p in range(2, 500)
              if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    for trial in range(3000):
        K = rng.choice([1, 2, 3, 5])
        owners = []
        for _ in range(rng.randint(0, 12)):
            a = rng.randint(1, 2000)
            ps = rng.sample(primes, rng.randint(0, 8))
            owners.append((a, ps))
        total_excess = sum(
            (excess(mass(ps), Fraction(K * K, a)) for a, ps in owners),
            Fraction(0))
        total_bound = sum((owner_bound(K, a, ps) for a, ps in owners),
                          Fraction(0))
        check(total_excess <= total_bound,
              f"decomposition violated trial {trial}")
        total_mass = sum((mass(ps) for _, ps in owners), Fraction(0))
        total_weight = sum((Fraction(1, a) for a, _ in owners),
                           Fraction(0))
        check(total_mass <= K * K * total_weight + total_excess,
              f"transfer violated trial {trial}")
        for a, ps in owners:
            light, _ = split(K, a, ps)
            if light:
                check(a ** len(light) <= K ** len(light) * prod(light),
                      f"product budget violated trial {trial}")

    # Replicate sharpness: excess grows linearly, heavy stays zero.
    base = excess(mass([17, 19, 23, 29]), Fraction(4, 29))
    for m in [0, 1, 2, 7, 50]:
        owners = [(29, [17, 19, 23, 29])] * m
        tot = sum((excess(mass(ps), Fraction(4, a)) for a, ps in owners),
                  Fraction(0))
        heavy_tot = sum((mass(split(2, a, ps)[1]) for a, ps in owners),
                        Fraction(0))
        check(tot == m * base, f"replicate excess m={m}")
        check(heavy_tot == 0, f"replicate heavy m={m}")

    print("PASS middle-excess controls: delay 10/551, light zero, "
          "multiplicity positive, boundary light, 3000 random "
          "decomposition/transfer/product trials, replicate sharpness")
    return 0


if __name__ == "__main__":
    sys.exit(main())
