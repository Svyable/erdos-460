#!/usr/bin/env python3
"""Independent small-prefix gcd replay for the exact primorial-wheel dichotomy.

The checker never invokes Lean, the synthetic Prime predicate, or a prior
greedy definition. It uses trial-division primality and the gcd rule.
Assertions remain active under python3 -O through explicit need().
"""
from math import factorial, gcd

def need(value, *details):
    if not value:
        raise AssertionError(details)

def prime(p):
    return p >= 2 and all(p % q for q in range(2, int(p**0.5) + 1))

def scan(n, d, anchored):
    chosen = [0] if anchored else []
    for a in range(1, min(d, n - 1) + 1):
        if all(gcd(n - a, n - b) == 1 for b in chosen):
            chosen.append(a)
    return [a for a in chosen if a > 0]

def check_wheel(n, d):
    need(d < n, "invalid endpoint", n, d)
    need(all(n % p == 0 for p in range(2, d + 1) if prime(p)), "not a wheel", n, d)
    anchor = scan(n, d, True)
    bare = scan(n, d, False)
    need(anchor == ([1] if d >= 1 else []), "anchor contradiction", n, d, anchor)
    expected = ([1] if d >= 1 else []) + [p for p in range(2, d + 1) if prime(p)]
    need(bare == expected, "bare contradiction", n, d, bare, expected)
    return 1

if __name__ == "__main__":
    count = 0
    for d in range(0, 61):
        f = factorial(d + 1)
        for multiplier in (1, 2, 7, 31):
            count += check_wheel(f * multiplier, d)
    # Nonfactorial wheels with a period and unrelated larger prime factors.
    for d, n in ((7, 210), (7, 420), (11, 30030), (13, 30030), (19, 9699690)):
        count += check_wheel(n, d)
    # Explicit controls showing that assumptions really matter.
    # Without the wheel, anchored offset 2 can be selected.
    need(2 in scan(7, 5, True), "missing wheel is load-bearing")
    # Without the wheel, even a prime offset can be rejected in the bare scan.
    need(3 not in scan(11, 7, False), "bare prime claim needs the wheel")
    # The cutoff must be strictly below n; offset a=n is not selected.
    need(7 not in scan(7, 7, False), "strict cutoff is load-bearing")
    print(f"PASS {count} exact wheel prefixes; both conventions, no -O bypass")
