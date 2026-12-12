#!/usr/bin/env python3
"""Exact finite controls for the Erdős #460 final-attack core.

The analytic divergence/bounded-subsequence alternative is not checked here.
This script verifies the finite greedy-history statements formalized in
FinalAttackCore.lean on genuine histories, plus positive/falsifier/boundary
controls.  It uses explicit raises so `python3 -O` cannot disable checks.
"""
from fractions import Fraction
import math

if not __debug__:
    # Deliberately continue: checks below are explicit, not assert-based.
    pass

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def spf(limit):
    s = list(range(limit + 1))
    for p in range(2, int(limit ** 0.5) + 1):
        if s[p] == p:
            step = p
            start = p * p
            s[start:limit + 1:step] = [min(x, p) for x in s[start:limit + 1:step]]
    return s

def prime_factors(m, s):
    out = set()
    while m > 1:
        p = s[m]
        out.add(p)
        while m % p == 0:
            m //= p
    return out

def history(n, s):
    claimed = prime_factors(n, s)
    selected = [0]
    for a in range(1, n):
        f = prime_factors(n - a, s)
        if f.isdisjoint(claimed):
            selected.append(a)
            claimed |= f
    return selected, claimed

def history_direct(n):
    selected = [0]
    for a in range(1, n):
        if all(math.gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected

def weight(selected):
    return sum((Fraction(1, a) for a in selected if a), Fraction(0))

def main():
    limit = 30030
    s = spf(limit)

    # Positive / falsifier / boundary controls.
    sel10, _ = history(10, s)
    check(sel10 == [0, 1, 3, 9], f"n=10 history {sel10}")
    check(weight(sel10) == Fraction(13, 9), "n=10 weight")
    check(5 not in sel10, "boundary divisor d=a=5 must block via anchor")
    check(3 in sel10 and 9 in sel10, "rough offsets 3 and 9 forced")
    check(history(2, s)[0] == [0, 1], "n=2 boundary")

    theorem_cases = 0
    for n in range(2, 301):
        selected, claimed = history(n, s)
        if n <= 200:
            check(selected == history_direct(n), f"claimed-prime model differs n={n}")
        selset = set(selected)
        # Pairwise coprime endpoint values + gap coprimality.
        for i, b in enumerate(selected):
            for c in selected[i + 1:]:
                check(math.gcd(n - c, n - b) == 1, f"pairwise n={n} {b} {c}")
                if c < n:
                    check(math.gcd(c - b, n - b) == 1, f"gap-left n={n} {b} {c}")
                    check(math.gcd(c - b, n - c) == 1, f"gap-right n={n} {b} {c}")
                theorem_cases += 1
        # Bundle freshness: every prime divisor of a selected value is
        # absent from every earlier selected value.
        seen = set()
        for b in selected:
            f = prime_factors(n - b, s) if n - b > 1 else set()
            check(f.isdisjoint(seen), f"bundle freshness n={n} b={b}")
            seen |= f
        check(seen == claimed, f"claimed set n={n}")
        # Prime partition: every prime q<=n divides exactly one selected value.
        for q in range(2, n + 1):
            if all(q % d for d in range(2, int(q ** 0.5) + 1)):
                owners = [b for b in selected if (n - b) % q == 0]
                check(len(owners) == 1, f"prime partition n={n} q={q} owners={owners}")
                theorem_cases += 1
        # Rejected witness + owner AP blocking + rough forcing.
        for a in range(1, n):
            if a not in selset:
                witnesses = [b for b in selected if b < a and math.gcd(n - a, n - b) > 1]
                check(bool(witnesses), f"rejected witness n={n} a={a}")
                b = witnesses[0]
                d = math.gcd(n - a, n - b)
                check(d > 1 and (a - b) % d == 0, f"witness divides gap n={n} a={a}")
            divisors = [d for d in range(2, n - a + 1) if (n - a) % d == 0]
            if all(d > a and n % d != 0 for d in divisors):
                check(a in selset, f"rough forced n={n} a={a}")
            theorem_cases += 1
        for b in selected:
            for d in range(2, n - b + 1):
                if (n - b) % d == 0:
                    for a in range(b + d, n, d):
                        check(a not in selset, f"owner blocks n={n} b={b} d={d} a={a}")
                        theorem_cases += 1

    # Computational data only: slow growth, no asymptotic claim.
    data = {}
    for n in [10, 100, 1000, 10000, 210, 2310, 30030]:
        selected, _ = history(n, s)
        data[n] = (float(weight(selected)), len(selected) - 1)
    check(data[30030][0] > data[2310][0] > data[210][0], "primorial data order")

    print(f"PASS theorem_cases={theorem_cases}")
    print("S data (computational only):", data)

if __name__ == "__main__":
    main()
