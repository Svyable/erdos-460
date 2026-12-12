#!/usr/bin/env python3
"""Independent exact-integer check of certified deadline mass and owner fibers.
This is finite regression, NOT a proof of the analytic supply needed for #460.
"""
from collections import Counter
from math import gcd, isqrt

def smallest_prime_factors(limit):
    spf = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if spf[p] == p:
            for k in range(p*p, limit+1, p):
                if spf[k] == k: spf[k] = p
    return spf

def factors(t, spf):
    result = []
    while t > 1:
        p = spf[t]
        result.append(p)
        while t % p == 0: t //= p
    return result

def scan(n):
    used = [0]
    for b in range(1, n):
        if all(gcd(n-b, n-c) == 1 for c in used):
            used.append(b)
    return used

K = 1 << 24
inputs = list(range(3, 241)) + [256, 300, 360, 420, 512, 720, 900,
                                   1024, 1440, 2048, 2310, 2520, 3000, 4096]
spf = smallest_prime_factors(max(inputs))
tests = 0
claims_seen = 0
max_load = 0
print("n Q R claims weighted_claims weighted_greedy bound_ratio")
for n in inputs:
    used = scan(n)
    owner = {}
    for c in used:
        for p in factors(n-c, spf):
            assert p not in owner, (n,c,p)
            owner[p] = c
    first_deadline = {}
    for b in range(1, n):
        t = n-b
        fac = factors(t, spf)
        for p in fac:
            if n % p != 0 and all(q == p or q > b for q in fac):
                first_deadline.setdefault(p,b)
    for p,b in first_deadline.items():
        assert p in owner and 0 < owner[p] <= b, (n,p,b,owner.get(p))
        claims_seen += 1
    if n <= 10:
        qset = [2,3,5]
    else:
        root = isqrt(n)
        qset = sorted({2,3,5,7,11,13,root//2,root,root+1,2*root+1,
                       max(2,n//5)})
    w = sum(K//a for a in used if a)
    for Q in qset:
        if Q < 2: continue
        R = 0
        while Q**(R+1) <= n:
            R += 1
        cc = [(p,b) for p,b in first_deadline.items() if p>=Q]
        mass = sum(K//b for p,b in cc)
        loads = Counter(owner[p] for p,b in cc)
        assert max(loads.values(),default=0) <= R, (n,Q,R,loads)
        assert mass <= R*w, (n,Q,R,mass,w)
        max_load = max(max_load,max(loads.values(),default=0))
        tests += 1
        if n in (210, 512, 1024, 2310, 4096) and Q in (2,root+1, 2*root+1):
            print(f"{n} {Q} {R} {len(cc)} {mass} {w} {mass/(R*w):.6f}")
print(f"PASS {len(inputs)} anchors, {claims_seen} actual prime deadlines, {tests} height tests, maximal observed owner load {max_load}")
print("All arithmetic sums used floor(2^24/b), not floating-point proof arithmetic.")
