#!/usr/bin/env python3
"""Erdos 460(iii): do growing offsets rescue divergence at parity-trap endpoints?

Parity trap (PR #291, Lean): even n with every odd prime p <= y dividing n+1
has rough offsets a <= y exactly a = 2^k - 1, weighted prefix <= 2.
Extension (this branch, Lean): same classification and bound for a < 2y;
first non-power rough offset > 2y; any rough a has all odd prime factors
of a+1 above y.

This script tests the other side computationally: at the primorial trap
endpoints n = (product of odd primes <= y) - 1 for y = 7,11,13,17,19,
compute the FULL rough mass R(n) = sum_{a rough} 1/a by doubling bands.
If per-band mass stays bounded below across the ~log2(n) bands, growing
offsets rescue divergence along this family (computational lead only:
a stall would be a bounded-subsequence lead, growth here rules out this
family as a refutation construction, neither proves/disproves 460(iii)).

Rough: a in [1,n), every prime p <= a does not divide n-a.
With m = n-a this is m == 1 or spf(m) > a.

Controls (exact, asserted):
  positive: n = kP (P = primorial through y): rough mass over a <= y is 1
            (only a = 1); n = kP+1: mass over a <= y is 3/2 (a = 1, 2).
  boundary: trap prefix a < 2y contains only a = 2^k - 1 and mass <= 2;
            first non-power rough offset > 2y (Lean theorems, checked here).
  falsifier: an independent brute-force rough test for all a at y = 7, 11
            must agree with the spf computation; also every rough a at
            every y must satisfy: a odd, and every odd prime factor of
            a+1 exceeds y (Lean theorem, checked here).

Stdlib only.  Usage: growing_offsets.py [--check]
  default: print the table.  --check: also assert the recorded totals.
"""
import json
import math
import sys
from array import array
from fractions import Fraction


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def rough_offsets(n):
    """All rough offsets a in [1, n), via smallest prime factor of m = n-a."""
    spf = array("I", range(n + 1))
    for p in reversed(primes_upto(n)):
        start = p * p
        if start > n:
            continue  # spf[p] = p already; multiples kp, k < p, have smaller spf
        spf[start::p] = array("I", [p]) * ((n - start) // p + 1)
    return sorted(n - m for m in range(1, n) if m == 1 or spf[m] > n - m)


def brute_rough_offsets(n):
    primes = primes_upto(n)
    return [a for a in range(1, n)
            if all((n - a) % p != 0 for p in primes if p <= a)]


def odd_prime_factors(x):
    out, d = [], 3
    while x % 2 == 0:
        x //= 2
    while d * d <= x:
        while x % d == 0:
            out.append(d)
            x //= d
        d += 2
    if x > 1:
        out.append(x)
    return out


def is_power_offset(a):
    x = a + 1
    return x & (x - 1) == 0


RECORDED = {  # y: (n, total mass rounded to 6dp, rough count)
    7: (104, 1.794859, 13),
    11: (1154, 2.047942, 88),
    13: (15014, 2.187892, 810),
    17: (255254, 2.317019, 10520),
    19: (4849844, 2.473214, 160752),
}


def main():
    check = "--check" in sys.argv
    rows = []
    for y in (7, 11, 13, 17, 19):
        odd_primorial = math.prod(p for p in primes_upto(y) if p != 2)
        n = odd_primorial - 1
        assert n % 2 == 0 and all((n + 1) % p == 0
                                  for p in primes_upto(y) if p != 2)
        offsets = rough_offsets(n)
        if y <= 11:  # falsifier control: independent brute force
            assert offsets == brute_rough_offsets(n), f"brute mismatch y={y}"
        # Lean-theorem controls, verified on the computed set
        for a in offsets:
            assert a % 2 == 1, (y, a)
            assert all(p > y for p in odd_prime_factors(a + 1)), (y, a)
            if a < 2 * y:
                assert is_power_offset(a), (y, a)
        prefix = sum(Fraction(1, a) for a in offsets if a < 2 * y)
        assert prefix <= 2
        first_nonpower = min(a for a in offsets if not is_power_offset(a))
        assert first_nonpower > 2 * y
        bands = {}
        for a in offsets:
            b = a.bit_length() - 1
            bands[b] = bands.get(b, 0.0) + 1.0 / a
        total = sum(1.0 / a for a in offsets)
        rows.append({
            "y": y, "n": n, "total_mass": round(total, 6),
            "rough_count": len(offsets),
            "prefix_lt_2y_mass": round(float(prefix), 6),
            "first_nonpower_offset": first_nonpower,
            "mass_beyond_2y": round(total - float(prefix), 6),
            "bands": {str(b): round(v, 6) for b, v in sorted(bands.items())},
        })
        if check:
            rn, rtotal, rcount = RECORDED[y]
            assert (n, round(total, 6), len(offsets)) == (rn, rtotal, rcount), y
    # exact primorial controls
    for y in (7, 11, 13):
        primorial = math.prod(primes_upto(y))
        for k in (1, 2):
            mass = sum(Fraction(1, a) for a in rough_offsets(k * primorial)
                       if a <= y)
            assert mass == 1, (y, k, mass)
            mass1 = sum(Fraction(1, a) for a in rough_offsets(k * primorial + 1)
                        if a <= y)
            assert mass1 == Fraction(3, 2), (y, k, mass1)
    print(json.dumps(rows, indent=2))
    print("controls: primorial kP mass<=y == 1, kP+1 == 3/2 (exact); "
          "brute-force agreement y=7,11; Lean boundary controls all pass",
          file=sys.stderr)
    if check:
        print("recorded totals match", file=sys.stderr)


if __name__ == "__main__":
    main()
