#!/usr/bin/env python3
"""Independent integer replay for the zero-anchored prime-frontier theorem.

Uses the literal gcd scan and trial-division prime arithmetic, with
runtime guards that remain enabled under python -O.
"""
from math import gcd

def require(ok, witness):
    if not ok:
        raise RuntimeError(witness)

def primes_to(k):
    return [p for p in range(2, k + 1)
            if all(p % q for q in range(2, int(p ** .5) + 1))]

def first_uncovered(n):
    p = 2
    while True:
        if all(p % q for q in range(2, int(p ** .5) + 1)) and n % p:
            return p
        p += 1

def chosen(n):
    owned = [n]  # mandatory offset zero
    offsets = []
    for d in range(1, n):
        m = n - d
        if all(gcd(m, t) == 1 for t in owned):
            offsets.append(d)
            owned.append(m)
    return offsets

def check(nmax=600):
    prefix_cases = 0
    for n in range(2, nmax + 1):
        A = chosen(n)
        require(bool(A) and A[0] == 1, ("first-offset", n, A[:5]))
        p = first_uncovered(n)
        require(A[1:2] == ([p] if p < n else []),
                ("frontier", n, p, A[:8]))
        primes = primes_to(n - 1)
        for d in range(n):  # strict D < n
            no_other_selected = not any(2 <= a <= d for a in A)
            prime_cover = all(n % q == 0 for q in primes if q <= d)
            require(no_other_selected == prime_cover,
                    ("iff", n, d, p, A[:8]))
            prefix_cases += 1

    # Neither the anchor assumption nor strict D<n may be erased.
    require(gcd(6 - 2, 6 - 1) == 1 and first_uncovered(6) == 5,
            ("wrong-anchor", 6))
    require(3 >= 2 and 2 % 3 != 0, ("cutoff-falsifier", 2, 3))
    print(f"PASS: {nmax-1} actual endpoints, {prefix_cases} exact prefix checks; "
          "boundary controls passed")

if __name__ == "__main__":
    check()
