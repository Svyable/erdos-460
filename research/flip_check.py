#!/usr/bin/env python3
"""Exact finite controls for flip-attack.md. Guards raise explicitly (survive -O).
Finite evidence only; no asymptotic claim."""
import math
from collections import defaultdict

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def primes_upto(N):
    sieve = bytearray(b'\x01') * (N + 1); sieve[0:2] = b'\x00\x00'
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]: sieve[i*i::i] = b'\x00' * (((N - i*i)//i) + 1)
    return [i for i in range(N + 1) if sieve[i]]

def scan(n, Amax):
    """Anchored greedy, offsets a<Amax. owner[p]=a(p) if a(p)<Amax (censored otherwise), 0 if p|n."""
    pr = primes_upto(Amax)
    factors = [[] for _ in range(Amax)]
    for p in pr:
        r = n % p; a0 = r if r else p
        for a in range(a0, Amax, p):
            if a >= 1: factors[a].append(p)
    selected = bytearray(Amax); blocked = bytearray(Amax)
    owner = {p: 0 for p in pr if n % p == 0}
    sel = []
    for a in range(1, Amax):
        if math.gcd(a, n) > 1 or blocked[a]: continue
        selected[a] = 1; sel.append(a)
        for p in factors[a]:
            if p not in owner: owner[p] = a
            for a2 in range(a + p, Amax, p): blocked[a2] = 1
    return pr, factors, selected, sel, owner

def root_of(n, Amax, factors, selected, owner, p):
    while True:
        r = n % p
        if r == 0: return 0
        if r < Amax and selected[r]: return p
        cand = [q for q in factors[r] if q <= r and owner.get(q, 10**18) < r]
        if not cand: return None
        p = min(cand)

# Positive controls: descent/floor + consecutive-cofactor E2 equivalence (primorial 29#)
n = 6469693230; Amax = int(math.isqrt(n - 1)) + 1
pr, factors, selected, sel, owner = scan(n, Amax)
check(abs(sum(1/a for a in sel) - 1.965678) < 1e-6, "primorial29 W(<sqrt n)")
for p in pr:
    if p < 100 or p > 4000: continue
    r = n % p
    if r == 0: continue
    hits = [r + j*p for j in range(3)]
    check(all(not selected[d] for d in hits) == (owner.get(p, 10**18) > r + 2*p),
          f"E2 cofactor equivalence p={p}")
    for d in hits:
        if not selected[d] and math.gcd(d, n) == 1 and owner.get(p, 10**18) > d:
            check(any(q != p and owner.get(q, 10**18) < d for q in factors[d]),
                  f"witness q|cofactor p={p} d={d}")
    if not selected[r]:  # parent q | floor(n/p), q<r<p
        cand = [q for q in factors[r] if q <= r and owner.get(q, 10**18) < r]
        check(cand and min(cand) <= r < p and (n//p) % min(cand) == 0, f"descent p={p}")

# Falsifier controls: proper root-fibre candidate fibre_s(P) <= C/(s log P)
for (nn, P, s, C) in [(221, 32, 5, 1), (573, 32, 13, 2)]:
    pr2, f2, sel2b, sel2, own2 = scan(nn, nn)
    fib = [p for p in pr2 if P <= p < 2*P and root_of(nn, nn, f2, sel2b, own2, p) == s]
    mass = sum(1/p for p in fib)
    check(mass * s * math.log(P) > C, f"fibre falsifier n={nn} must violate C={C}: {fib} {mass}")
    print(f"falsifier n={nn} P={P} s={s} fibre={fib} mass={mass:.6f} ratio={mass*s*math.log(P):.4f} > C={C}")

# Boundary controls: n=10 offset 5 anchored-rejected; primorial prefix; a=1 always selected
_, _, sel10, _, _ = scan(10, 10)
check(sel10[1] == 1 and sel10[5] == 0, "n=10 boundary")
_, _, sel210, _, _ = scan(210, 210)
check(all(sel210[a] == 0 for a in range(2, 8)), "primorial prefix Y=7")
print("PASS flip finite controls (descent, cofactor E2, fibre falsifiers, boundary)")
