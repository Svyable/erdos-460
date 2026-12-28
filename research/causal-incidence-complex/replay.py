#!/usr/bin/env python3
"""Independent brute-force controls for the causal incidence complex
and Lemma L (single-rail dyadic accumulation / late-blocker pricing).

Positive: capacity and separation hold on every rung found in range.
Falsifier: repeated rails break capacity (distinctness is load-bearing).
Boundary: empty and singleton rungs, rough two-rail height bound.

Lemma L positive: shell counts, one-rung threshold, late uniqueness,
scaled shell prices.
Lemma L falsifiers: unfiltered rail-2 harmonic mass, p = 2^k - 1 two
hits, modulus 1 filling a shell, dropping late height, growing global
late-offset counts.
"""
from itertools import combinations
from math import prod
from collections import defaultdict


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return out


def is_prime(p):
    if p <= 1:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def shell(a):
    if a <= 1:
        return 0
    return a.bit_length() - 1


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def rail_hits(n, p):
    return [a for a in range(n) if (n - a) % p == 0]


def check_complex():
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
    check(3 * 3 > 6 and 6 % 3 == 0, "repeated-rail falsifier")
    check(prod([]) == 1 and prod([7]) == 7, "boundary products")
    print(f"PASS: {rungs} rungs, {separations} separations, "
          "falsifier + boundary controls")


def check_lemma_l():
    primes = primes_upto(120)
    shell_checks = 0
    late_checks = 0
    for n in range(0, 180):
        for p in primes:
            if p >= max(n, 2) and n > 0:
                pass
            hits = rail_hits(n, p)
            by = defaultdict(list)
            for a in hits:
                by[shell(a)].append(a)
            for k, xs in by.items():
                shell_checks += 1
                if k == 0:
                    check(len(xs) <= 1, f"shell0 n={n} p={p} xs={xs}")
                else:
                    bound = (2 ** k - 1) // p + 1
                    check(len(xs) <= bound,
                          f"shell count n={n} p={p} k={k} xs={xs} bound={bound}")
                    if p >= 2 ** k:
                        check(len(xs) <= 1,
                              f"one rung n={n} p={p} k={k} xs={xs}")
                    # scaled charge: each positive hit contributes 2^k // a <= 1
                    charge = sum(0 if a == 0 else (2 ** k) // a for a in xs)
                    check(charge <= len(xs),
                          f"scaled charge n={n} p={p} k={k}")
                    check(charge <= bound,
                          f"shell price n={n} p={p} k={k}")
            late = [a for a in hits if a < p]
            late_checks += 1
            check(len(late) <= 1, f"late unique n={n} p={p} late={late}")
            if late:
                check(late[0] == n % p, f"late residue n={n} p={p} late={late}")
            if n > 0:
                check(len(hits) <= (n - 1) // p + 1,
                      f"total count n={n} p={p} hits={len(hits)}")
            for i, a in enumerate(hits):
                for b in hits[i + 1:]:
                    check((b - a) % p == 0, f"spacing n={n} p={p} a={a} b={b}")

    # Multi-rail product spacing and two-rail rough obstruction.
    multi = 0
    for n in range(2, 120):
        ps = primes_upto(n)
        for p, q in combinations(ps, 2):
            hits = [a for a in range(n) if (n - a) % p == 0 and (n - a) % q == 0]
            for i, a in enumerate(hits):
                for b in hits[i + 1:]:
                    multi += 1
                    check((b - a) % (p * q) == 0,
                          f"multi spacing n={n} p={p} q={q} a={a} b={b}")
                    if b < p and b < q:
                        check(False, f"two rough rails n={n} a={a} b={b}")

    # Tightness: p = 2^k - 1 can place two hits.
    check(8 in rail_hits(22, 7) and 15 in rail_hits(22, 7),
          "two rungs at p=7=2^3-1")
    check(shell(8) == 3 and shell(15) == 3, "shell 3 endpoints")
    check(len([a for a in rail_hits(22, 7) if shell(a) == 3]) == 2,
          "shellHits 22 7 3 length")

    # Unfiltered rail 2 at n=17: scaled harmonic 91072 > 90090.
    hits = rail_hits(17, 2)
    check(hits == [1, 3, 5, 7, 9, 11, 13, 15], f"railHits 17 2 = {hits}")
    L = 45045
    scaled = sum(L // a for a in hits)
    check(scaled == 91072 and 2 * L == 90090 and 90090 < 91072,
          "unfiltered rail2 price > 2")

    # Dropping primality: modulus 1 fills shell 3.
    filled = [a for a in range(22) if (22 - a) % 1 == 0 and shell(a) == 3]
    check(len(filled) == 8 and not is_prime(1), "modulus 1 fills shell")

    # Dropping separation: 8 consecutive offsets vs bound 2 for p=7.
    check(len([8, 9, 10, 11, 12, 13, 14, 15]) == 8, "unseparated shell")
    check((2 ** 3 - 1) // 7 + 1 == 2, "p=7 shell-3 bound")

    # Dropping late height: two hits on rail 7, neither late? 8 < 7 is false.
    check(8 in rail_hits(22, 7) and 15 in rail_hits(22, 7) and not (8 < 7),
          "late height drop")

    # Global late-blocked offsets grow: 10 at n=32, 16 at n=70.
    def late_blocked(n):
        out = []
        for a in range(n):
            if any(is_prime(p) and (n - a) % p == 0 and a < p for p in range(n)):
                out.append(a)
        return out

    check(len(late_blocked(32)) == 10, f"late 32 = {late_blocked(32)}")
    check(len(late_blocked(70)) == 16, f"late 70 = {late_blocked(70)}")
    check(len(late_blocked(32)) < len(late_blocked(70)), "late count grows")

    # Boundaries: empty, singleton late, modulus two, shell 0.
    check(rail_hits(0, 2) == [], "empty endpoint")
    check([a for a in rail_hits(5, 3) if a < 3] == [2], "lateHits 5 3")
    check([a for a in rail_hits(8, 2) if shell(a) == 0] == [0], "shell0 n=8")
    check([a for a in rail_hits(9, 2) if shell(a) == 0] == [1], "shell0 n=9")
    check(len([a for a in rail_hits(17, 2) if a < 2]) == 1, "late rail2 n=17")

    print(f"PASS: Lemma L {shell_checks} shell counts, {late_checks} late rails, "
          f"{multi} multi-rail spacings, falsifier + boundary controls")


def main():
    check_complex()
    check_lemma_l()


if __name__ == "__main__":
    main()
