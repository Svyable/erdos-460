#!/usr/bin/env python3
"""Exhaustive finite check for the exact-zero classification; no external deps."""
from math import gcd

def has_proper(n: int, include_zero: bool) -> bool:
    selected = [n] if include_zero else []
    for d in range(1, n):
        m = n - d
        if all(gcd(m, t) == 1 for t in selected):
            selected.append(m)
            if any(m % a == 0 for a in range(2, d + 1)):
                return True
    return False

expected = {
    False: [1, 2, 3, 5, 7, 11],
    True: [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 21],
}
for b, zeros in expected.items():
    actual = [n for n in range(1, 75) if not has_proper(n, b)]
    assert actual == zeros, (b, actual)
    print(f"include_zero={b}: {actual}")
