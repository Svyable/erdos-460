#!/usr/bin/env python3
"""Exact genuine anchored-offset replay of the cofactor injection.

Runs with and without -O. No approximation or random witness assignment.
Each prime is owned by the FIRST selected translated integer divisible
by it, or by the initial translated integer n.
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def smallest_prime_factors(N: int) -> list[int]:
    spf = list(range(N + 1))
    for p in range(2, isqrt(N) + 1):
        if spf[p] == p:
            for m in range(p * p, N + 1, p):
                if spf[m] == m:
                    spf[m] = p
    return spf


def distinct_prime_factors(n: int, spf: list[int]) -> list[int]:
    factors = []
    while n > 1:
        p = spf[n]
        factors.append(p)
        while n % p == 0:
            n //= p
    return factors


def anchored_scan(n: int, spf: list[int]) -> tuple[set[int], dict[int, int]]:
    owner = {p: n for p in distinct_prime_factors(n, spf)}
    selected = set()
    for a in range(1, n):
        m = n - a
        factors = distinct_prime_factors(m, spf)
        if not any(p in owner for p in factors):
            selected.add(m)
            owner.update({p: m for p in factors})
    return selected, owner


def check_endpoint(n: int, primes: list[int], spf: list[int],
                   weighted: bool = True) -> tuple[int, int, int]:
    require(n >= 2, f"bad endpoint {n}")
    A, owner = anchored_scan(n, spf)
    T = isqrt(n)
    if T * T < n:
        T += 1
    omissions = [p for p in primes if p < n and p not in A]
    large = [p for p in omissions if p >= T]
    cofactors = []
    for p in large:
        m = owner.get(p, 0)
        require(m != 0 and m % p == 0,
                f"prime {p} has no owner at n={n}")
        k = m // p
        require(2 <= k <= T and k * p == m and (m == n or m in A),
                f"bad cofactor: n={n}, p={p}, m={m}, k={k}, T={T}")
        cofactors.append(k)

    require(len(cofactors) == len(set(cofactors)),
            f"repeated cofactor at n={n}: {list(zip(large, cofactors))}")
    require(len(large) <= T - 1,
            f"large prime count exceeds cap at n={n}")
    require(all(p * 2 <= n for p in omissions),
            f"omitted prime exceeds half of endpoint at n={n}")
    require(len(omissions) <= 2 * (T - 1),
            f"total omitted count exceeds rough cap at n={n}")

    # Exact rational arithmetic; compare the *actual* lost reciprocal mass,
    # not merely the count. This audits the paper-only prime-skeleton error.
    if weighted:
        eps = sum((Fraction(1, n - p) for p in omissions), Fraction())
        bound = Fraction(4 * (T - 1), n)
        require(0 <= eps <= bound,
                f"weighted error at n={n}: {eps} > {bound}")
        S = sum((Fraction(1, n-m) for m in A), Fraction())
        P = sum((Fraction(1, n-p) for p in primes if p < n), Fraction())
        C = sum((Fraction(1, n-m) for m in A if spf[m] != m), Fraction())
        # 1 is a non-prime translate, unlike the integer 2.
        C += Fraction(1, n-1) if 1 in A else Fraction()
        require(S == P + C - eps,
                f"incorrect prime-skeleton decomposition at n={n}")
    return len(A), len(large), len(omissions)


def main() -> None:
    endpoints = list(range(2, 1300)) + [
        1369, 1681, 2025, 2310, 2401, 30030, 510510
    ]
    spf = smallest_prime_factors(max(endpoints))
    primes = [p for p in range(2, len(spf)) if spf[p] == p]
    max_large = (0, 0, 0)
    for n in endpoints:
        selected, large, missed = check_endpoint(n, primes, spf)
        if large > max_large[1]:
            max_large = (n, large, missed)
        if n in (4, 30, 210, 2310, 30030, 510510):
            print(f"n={n}: selected={selected}, omitted_large={large}, "
                  f"omitted_total={missed}")
    print(f"PASS: {len(endpoints)} exact anchored greedy histories, "
          f"including primorials and square boundaries")
    print(f"Maximum observed large-prime omission: n={max_large[0]}, "
          f"large={max_large[1]}, total={max_large[2]}")
    print("PASS: cofactor injection; endpoint-bound count; "
          "exact weighted prime skeleton")


if __name__ == "__main__":
    main()
