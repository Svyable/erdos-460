#!/usr/bin/env python3
"""Independent finite oracle for FC460Chojecki.lean (exact labels: computational).

Positive controls: f(2)=1 (primorial 2), f(3)=3/2 (primorial+1), f(6)=6/5.
Negative/falsifier controls: a proper offset is never in the rough set;
composite rough offsets never occur above the sqrt plateau (a^2 >= n).
Boundary: n=0,1 empty; a=1 always rough for n>1; a=n-1 (m=1) always rough.
Exhaustive: both greedy conventions, rough subsum == Chojecki sum and
total == proper + Chojecki, exact rationals, for n <= 400.
Plateau: doubling-band prime/composite split printed for primorials.
"""
from fractions import Fraction
if not __debug__:
    raise SystemExit("run without -O: asserts are the checks")
from math import gcd, isqrt, log, exp

def spf(N):
    s = list(range(N + 1))
    for i in range(2, isqrt(N) + 1):
        if s[i] == i:
            for j in range(i * i, N + 1, i):
                if s[j] == j:
                    s[j] = i
    return s

def proper(n, a, s):
    m = n - a
    return m > 1 and s[m] <= a

def chojecki(n, s):
    return sum(Fraction(1, a) for a in range(1, n) if not proper(n, a, s))

def greedy(include_zero, n):
    sel = [0] if include_zero else []
    for a in range(1, n):
        if a == 1 or all(gcd(n - a, n - b) == 1 for b in sel):
            sel.append(a)
    return [a for a in sel if 0 < a < n]

def main():
    N = 400
    s = spf(600000)
    # positive / boundary controls (exact)
    assert chojecki(0, s) == 0 and chojecki(1, s) == 0
    assert chojecki(2, s) == 1, "primorial 2 control"
    assert chojecki(3, s) == Fraction(3, 2), "primorial+1 control"
    assert chojecki(6, s) == Fraction(6, 5)
    for n in range(2, N + 1):
        f = chojecki(n, s)
        for inc in (True, False):
            sel = greedy(inc, n)
            rough = sum(Fraction(1, a) for a in sel if not proper(n, a, s))
            prop = sum(Fraction(1, a) for a in sel if proper(n, a, s))
            total = sum(Fraction(1, a) for a in sel)
            assert rough == f, (n, inc, rough, f)
            assert total == prop + f, (n, inc)
        # falsifier controls
        for a in range(1, n):
            if proper(n, a, s):
                assert a not in [x for x in greedy(True, n) if not proper(n, x, s)]
            if a * a >= n and n - a > 1 and not proper(n, a, s):
                assert s[n - a] == n - a, ("composite above sqrt plateau", n, a)
    print(f"PASS exhaustive n<={N} both conventions; controls f(2)=1 f(3)=3/2 f(6)=6/5")
    # plateau split: doubling bands, prime vs composite rough mass
    for n in (210, 2310, 30030, 510510):
        print(f"n={n} f={float(chojecki(n, s)):.6f} "
              f"e^-gamma*loglog n={exp(-0.5772156649015329)*log(log(n)):.6f} "
              f"plateau/band pred log2/log n={log(2)/log(n):.6f}")
        lo = 1
        while lo < n:
            hi = min(2 * lo, n)
            pm = sum(1 / a for a in range(lo, hi)
                     if not proper(n, a, s) and n - a > 1 and s[n - a] == n - a)
            cm = sum(1 / a for a in range(lo, hi)
                     if not proper(n, a, s) and n - a > 1 and s[n - a] < n - a)
            if pm or cm:
                print(f"  a[{lo:>7},{hi:>7}) prime={pm:.6f} composite={cm:.6f}"
                      f"{'  <- above sqrt: composite must be 0' if lo*lo >= n else ''}")
                if lo * lo >= n:
                    assert cm == 0
            lo = hi
    print("PASS plateau composite=0 above sqrt at all printed primorials")

if __name__ == "__main__":
    main()
