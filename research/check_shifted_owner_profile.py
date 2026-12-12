#!/usr/bin/env python3
"""Exact finite controls; no endpoint-density or asymptotic inference."""
from math import gcd, prod
from collections import defaultdict
def need(p, message):
    if not p: raise RuntimeError(message)
def factors(n):
    out, p = [], 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out
def scan(n):
    selected, owner = [], {}
    for d in range(n):
        fs = factors(n-d)
        by_labels = all(q not in owner for q in fs)
        by_gcd = all(gcd(n-d, n-b) == 1 for b in selected)
        need(by_labels == by_gcd, ("independent scans", n, d))
        if by_gcd:
            selected.append(d)
            for q in fs: owner[q] = d
    return selected, owner
counts = defaultdict(int)
for n in range(2, 181):
    bs, tau = scan(n)
    ps = [p for p in range(2, min(n, 31)+1) if factors(p) == [p]]
    for b in bs:
        for p in ps:
            if tau.get(p, n) <= b: continue
            for r in ps:
                if r <= p: continue
                for h in range(-5, 6):
                    g = n//p-n//r-h
                    D = p*r*g-(r-p)*(n-b)
                    E = (abs(h)+1)*p*r+b*(r-p)
                    Q = gcd(n-b, g)
                    need(D == p*(n%r)-r*(n%p)+b*(r-p)-h*p*r, ("balance", n, b, p, r, h))
                    need(D != 0 and abs(D) < E and Q < E, ("shifted determinant", n, b, p, r, h))
                    counts["actual_common_moduli"] += 1
                    counts["zero_shifted_gaps"] += (g == 0)
                    counts["negative_shifted_gaps"] += (g < 0)
n, b, p, r, h = 465, 28, 13, 17, 8
bs, tau = scan(n)
need((tau[19], tau[23], tau[13], tau[17]) == (28, 28, 296, 176), "actual n465 owner schedule")
for q, i, j in ((19,16,8),(23,12,4)):
    dp, dr = n%p+i*p, n%r+j*r
    need(b < dp < tau[p] and b < dr < tau[r] and i-j == h, "strict delayed rows")
    need((n//p-i) % q == 0 and (n//r-j) % q == 0, "cofactor incidence")
Q = 19*23
need(n//p-n//r-h == 0 and Q == n-b, "zero-gap control")
need(Q > p*r+b*(r-p) and Q < (abs(h)+1)*p*r+b*(r-p), "displacement cannot be deleted")
need(p*r*(n//p-n//r-h)-(r-p)*(n-b) == -1748, "nonzero determinant")
# Here q>p: a control of the finite theorem, not the q<p/R supply regime.
n, p, r, J = 24575451021190070, 323333, 323339, 5
qs = [7,11,13,17,19]
pairs = [(0,1),(1,2),(2,3),(3,0),(4,4)]
need(factors(p) == [p] and factors(r) == [r], "CRT target primality")
need((n-1) % prod(qs) == 0 and gcd(n,n-1) == 1, "actual owner1")
need((n%p,n%r) == (136039,280909), "exact CRT residues")
groups = defaultdict(list)
for q,(i,j) in zip(qs,pairs):
    need(0 <= i < J and 0 <= j < J and q > J, "CRT slots")
    need((n//p-i) % q == 0 and (n//r-j) % q == 0, "CRT blockers")
    need(1 < n%p+i*p < n and 1 < n%r+j*r < n, "strict CRT chronology")
    groups[i-j].append(q)
need(sorted(i for i,j in pairs) == list(range(J)) and sorted(j for i,j in pairs) == list(range(J)),
     "every prior occurrence blocked")
for h,labels in groups.items():
    need(prod(labels) < (abs(h)+1)*p*r+(r-p), "class product")
need(prod(qs) < (J*p*r+(r-p))**(2*J-1), "arbitrary-profile product")
need(set(groups) == {-1,0,3} and len(groups[-1]) == 3, "class nonvacuity")
# Exact prefix arithmetic, not a full-n scan.
need(gcd(42,43//2-43//3) == 2*3+(3-2) == 7, "late-target boundary")
need(2**8 > 11*13+(13-11), "repeated labels do not make distinct factors")
bs,_ = scan(6)
need(bs == [0,1,5], "strict anchored convention")
need(counts["zero_shifted_gaps"] > 0 and counts["negative_shifted_gaps"] > 0, "signed-gap nonvacuity")
print("PASS",dict(sorted(counts.items())))
print("PASS n465 delayed-row falsifier, multi-class CRT, lateness, duplicates, anchor")
