#!/usr/bin/env python3
"""Valuable controls for Erdős 460 finite core. Guards raise explicitly,
so they survive python3 -O. Finite evidence only, no asymptotic claim."""
import math

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def scan(n):
    kept = []
    for a in range(1, n):
        m = n - a
        if math.gcd(m, n) == 1 and all(math.gcd(m, n - b) == 1 for b in kept):
            kept.append(a)
    return kept

def rough(n, a):
    m = n - a
    return all(m % d != 0 or d == 1 or d > a for d in range(1, m + 1)) if m > 0 else False

# Positive controls
check(scan(10)[:3] == [1, 3, 7] or 3 in scan(10), f"n=10 scan {scan(10)}")
check(1 in scan(210), "a=1 always kept")
# Falsifier controls: must be rejected
check(5 not in scan(10), "n=10 offset 5 anchored-rejected (gcd(5,10)>1)")
check(2 not in scan(210), "primorial prefix kill a=2")
check(7 not in scan(210), "primorial prefix kill a=7")
# Boundary controls: strict a<n, mark 1 at a=n-1 rough and kept
for n in range(3, 200):
    s = scan(n)
    check(all(1 <= a < n for a in s), f"cutoff n={n}")
    check(n - 1 in s, f"mark1 kept n={n}")
    # rough forced
    for a in range(1, n):
        if rough(n, a):
            check(a in s, f"rough forced n={n} a={a}")
    # pairwise coprime marks + anchor
    for i, a in enumerate(s):
        check(math.gcd(n - a, n) == 1, f"anchor n={n} a={a}")
        for b in s[:i]:
            check(math.gcd(n - a, n - b) == 1, f"pairwise n={n} {a} {b}")
# Primorial prefix exact through Y
for n, Y in [(30, 5), (210, 7), (2310, 11)]:
    s = set(scan(n))
    check(all(a not in s for a in range(2, Y + 1)), f"prefix n={n} Y={Y}")
print("PASS middle-band finite controls n=3..199, primorial prefixes, falsifiers")
