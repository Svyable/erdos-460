#!/usr/bin/env python3
"""Erdos #460(iii): primorial good-scale recovery + averaging controls.

Prediction (Buchstab/Mertens heuristic, NOT a proof): for primorial n=y#
and n=y#+1, bandWeight(n,k) * k -> ~0.55 for k above the suppression
scale k ~ log2(y); hence good-scale harmonic mass at c=1/4 grows like
sum_{suppression<k<=kmax} 1/k, kmax = floor(log2 n)/4 - 1, instead of
stalling.  Falsifier: k*bandWeight staying < 1/4 for most k in
[10, kmax] at the largest y, or good mass flat as y grows.

Exact controls: n=kP (P=y#) rough weight through a<=y is exactly 1;
n=kP+1 through a<=y+1 exactly 3/2.  Labels: computational only; growth
on primorials rules out that bounded-subsequence construction, not the
worst case.  (i)/(iii) remain open.
"""
import math
import random

A = 1 << 20  # bands k <= 19 exact (a < A, a < n for all n used)


def primes_upto(m):
    is_p = bytearray(b"\x01") * m
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(m ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = b"\x00" * len(is_p[i * i :: i])
    return [i for i in range(m) if is_p[i]]


PRIMES = primes_upto(A)


def rough_flags(n, limit=A):
    """rough[a] for a<limit: no prime p<=a divides n-a (a == n mod p, a>=p)."""
    rough = bytearray(b"\x01") * limit
    rough[0] = 0
    for p in PRIMES:
        if p >= limit:
            break
        r = n % p
        start = r if r >= p else r + p * ((p - r + p - 1) // p)
        if start < limit:
            rough[start::p] = b"\x00" * len(rough[start::p])
    return rough


def band_weights(n, kmax=19):
    rough = rough_flags(n, min(A, 1 << (kmax + 1)))
    return [sum(1.0 / a for a in range(1 << k, min(1 << (k + 1), A)) if rough[a])
            for k in range(kmax + 1)], rough


def primorial(y):
    n = 1
    for p in PRIMES:
        if p > y:
            break
        n *= p
    return n


def main():
    # Exact controls (positive + boundary).
    for y in (7, 11, 13, 17, 19, 23):
        P = primorial(y)
        for n, lim, exp in ((P, y, 1.0), (2 * P, y, 1.0), (P + 1, y + 1, 1.5)):
            _, rough = band_weights(n, 5)
            s = sum(1.0 / a for a in range(1, lim + 1) if rough[a])
            assert abs(s - exp) < 1e-12, (y, n, s, exp)
    print("controls OK: n=kP rough through y == 1; n=kP+1 through y+1 == 3/2")

    print(f"{'n':>8} {'log2n':>6} {'kmax':>4} {'lowBandSum':>10} "
          f"{'goodMass c=1/4':>14}  min k*bw on [10,kmax]")
    masses = []
    for y in (19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67):
        P = primorial(y)
        for label, n in ((f"{y}#", P), (f"{y}#+1", P + 1)):
            bw, _ = band_weights(n)
            kmax = int(math.log2(n)) // 4 - 1
            good = [k for k in range(1, kmax + 1) if bw[k] >= 0.25 / k]
            mass = sum(1.0 / k for k in good)
            tail = [k * bw[k] for k in range(10, kmax + 1)]
            print(f"{label:>8} {math.log2(n):6.1f} {kmax:4d} "
                  f"{sum(bw[1:kmax+1]):10.4f} {mass:14.4f}  "
                  f"{min(tail) if tail else float('nan'):.3f}  good={good}")
            if label.endswith("#"):
                # Not monotone: when suppression reaches a new band
                # (53#: k=5 drops out) mass dips before new scales win.
                masses.append(mass)
                # Falsifier check: every scale k>=10 up to kmax is good.
                assert all(k * bw[k] >= 0.4 for k in range(10, kmax + 1)), y
    assert masses[-1] > 5 * masses[0], masses
    print("prediction holds in range: k*bw >= 0.4 for all 10<=k<=kmax, "
          f"good mass {masses[0]:.3f} -> {masses[-1]:.3f} (one dip at 53# "
          "when suppression reaches k=5); primorial stall falsified as a "
          "bounded-subsequence lead in tested range (not a proof).")

    # Averaging control: exact mean of bandWeight over a complete residue
    # system mod prod_{p<=2^{k+1}} p is sum_a (1/a) prod_{p<=a}(1-1/p)
    # (CRT independence per a).  Compare k*mean with primorial k*bw.
    for k in (8, 10, 12, 14, 16):
        mean = 0.0
        for a in range(1 << k, 1 << (k + 1)):
            prod = 1.0
            for p in PRIMES:
                if p > a:
                    break
                prod *= 1.0 - 1.0 / p
            mean += prod / a
        print(f"exact residue-mean band k={k}: k*mean = {k*mean:.3f}")

    # Sample proportion of bad n (bw < (1/4)/k) near 10^12, k=10:
    # averaging predicts small bad proportion, never zero exceptional set.
    rng = random.Random(460)
    bad = 0
    trials = 200
    for _ in range(trials):
        n = rng.randrange(10**12, 10**12 + 10**6)
        bw, _ = band_weights(n, 10)
        bad += bw[10] < 0.25 / 10
    print(f"sample n~1e12, k=10: bad proportion {bad}/{trials}")


if __name__ == "__main__":
    main()
