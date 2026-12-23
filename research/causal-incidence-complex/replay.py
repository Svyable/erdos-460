#!/usr/bin/env python3
"""Independent brute-force controls for the causal incidence complex.

Positive: capacity and separation hold on every rung found in range.
Falsifier: repeated rails break capacity (distinctness is load-bearing).
Boundary: empty and singleton rungs, rough two-rail height bound.
"""
from itertools import combinations
from math import prod


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return out


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def main():
    primes = primes_upto(200)
    rungs = 0
    separations = 0
    for n in range(2, 300):
        for a in range(n):
            rails = [p for p in primes if (n - a) % p == 0]
            for k in range(len(rails) + 1):
                for ps in combinations(rails, k):
                    rungs += 1
                    check(prod(ps) <= n - a, f"capacity n={n} a={a} ps={ps}")
                    if k == 2 and all(a < p for p in ps):
                        check(a * a + a < n, f"rough height n={n} a={a} ps={ps}")
            for b in range(a + 1, n):
                shared = [p for p in rails if (n - b) % p == 0]
                for k in range(len(shared) + 1):
                    for ps in combinations(shared, k):
                        separations += 1
                        check((b - a) % prod(ps) == 0,
                              f"separation n={n} a={a} b={b} ps={ps}")
                        if k == 2:
                            check(not all(b < p for p in ps),
                                  f"two common rough rails n={n} a={a} b={b} ps={ps}")
    # Falsifier: repeated rail 2,2 at n-a=6 gives prod 4 <= 6, but 3,3 at
    # n-a=6 gives prod 9 > 6 -- distinctness cannot be dropped.
    check(3 * 3 > 6 and 6 % 3 == 0, "repeated-rail falsifier")
    # Boundary: empty rung prod=1, singleton exact.
    check(prod([]) == 1 and prod([7]) == 7, "boundary products")
    print(f"PASS: {rungs} rungs, {separations} separations, "
          "falsifier + boundary controls")


if __name__ == "__main__":
    main()
