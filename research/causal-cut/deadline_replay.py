#!/usr/bin/env python3
"""Independent finite checks of actual acquisition deadlines; not asymptotic evidence."""
from math import gcd

def primes_to(N):
    s = [True] * (N + 1)
    s[0:2] = [False, False]
    for p in range(2, int(N**0.5) + 1):
        if s[p]:
            for k in range(p*p, N+1, p):
                s[k] = False
    return [i for i, v in enumerate(s) if v]

def greedy(n):
    accepted = [0]
    for b in range(1, n):
        if all(gcd(n-b, n-c) == 1 for c in accepted):
            accepted.append(b)
    return accepted

K = 1 << 20
checks = 0
two_checks = 0
example = None
shared_example = None
for n in range(3, 241):
    accepted = greedy(n)
    owner_of = {}
    small_primes = primes_to(n)
    for c in accepted:
        for p in small_primes:
            if (n-c) % p == 0:
                assert p not in owner_of
                owner_of[p] = c
    deadlines = {}
    for b in range(1, n):
        t = n-b
        small = [g for g in range(2, b+1) if t % g == 0]
        for p in small_primes:
            if t % p != 0 or n % p == 0 or not all(g % p == 0 for g in small):
                continue
            assert p in owner_of, (n, b, p)
            c = owner_of[p]
            assert 0 < c <= b, (n, b, p, c, t, small, accepted)
            weight = sum(K // a for a in accepted if a > 0)
            assert K // b <= weight
            checks += 1
            deadlines.setdefault(p, b)
    for p, bp in deadlines.items():
        for q, bq in deadlines.items():
            if p >= q or gcd(p, q) > 1:
                continue
            cp, cq = owner_of[p], owner_of[q]
            if cp == cq:
                assert p*q <= n
                if shared_example is None:
                    shared_example = (n,p,q,cp,p*q)
            if p*q <= n:
                continue
            assert cp != cq
            weight = sum(K // a for a in accepted if a > 0)
            assert K // bp + K // bq <= weight
            two_checks += 1
            if example is None or bp+bq < example[0]:
                example = (bp+bq, n, p, bp, cp, q, bq, cq, weight)
print(f"PASS n=3..240, {checks} single-factor deadlines, {two_checks} separated pairs")
if example:
    _, n, p, bp, cp, q, bq, cq, weight = example
    print(f"example n={n}, p={p}, deadline={bp}, owner={cp}; q={q}, deadline={bq}, owner={cq}")
    print(f"scaled cost K=2^20: {K//bp}+{K//bq} <= {weight}")
if shared_example:
    n,p,q,c,product = shared_example
    print(f"capacity obstruction n={n}, p={p}, q={q}, both owned at {c}, product={product} <= n")
