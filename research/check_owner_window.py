#!/usr/bin/env python3
"""Actual anchored histories; exact arithmetic, independent of Lean.
This is a finite regression, not an asymptotic or kernel certificate.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

@lru_cache(None)
def factors(n):
    out = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        out.append(n)
    return tuple(out)

def actual_scan(n):
    selected = []
    for b in range(n):
        if all(gcd(n-b, n-a) == 1 for a in selected):
            selected.append(b)
    by_labels, owner = [], {}
    for b in range(n):
        qs = factors(n-b)
        if all(q not in owner for q in qs):
            by_labels.append(b)
            for q in qs:
                owner[q] = b
    require(selected == by_labels, ("scan disagreement", n))
    return selected, owner

def determinant(n,b,p,r,j,k):
    return abs(p*(n%r)+b*(r-p)+p*r*k-r*(n%p)-p*r*j)

def window(n,b,p,r,J):
    return [determinant(n,b,p,r,max(h,0),max(-h,0))
            for h in range(1-J,J)]

def inspect(n,b,p,r,J,qs,left,right,owner):
    require(b < owner.get(p,n), ("late target",n,b,p))
    require(all(owner[q] == b for q in qs), ("actual owner",n,b))
    require(len(qs) == len(set(qs)), ("repeated label",qs))
    for q in qs:
        j,k = left[q],right[q]
        require(0 <= j < J and 0 <= k < J, ("slots",q,j,k))
        require(n//p-j > 0 and n//r-k > 0, ("zero cofactor",q))
        require((n//p-j)%q == 0 and (n//r-k)%q == 0, ("cofactor",q))
        require(b < n%p+j*p and b < n%r+k*r, ("strict chronology",q))
        d = determinant(n,b,p,r,j,k)
        require(d%q == 0, ("determinant divisor",n,b,p,r,q))
    E = J*p*r+b*(r-p)
    ds = window(n,b,p,r,J)
    require(len(ds) == 2*J-1, ("factor count",J))
    require(all(0 < d < E for d in ds), ("factor bound",n,b,p,r,J,ds))
    Q,D = prod(qs),prod(ds)
    require(D%Q == 0 and Q < E**(2*J-1), ("window product",n,b,p,r,J,Q))
    return Q,E

def controls():
    _,owner = actual_scan(466)
    qs = [3,5,31]
    left, right = dict(zip(qs,[0,1,4])), dict(zip(qs,[2,0,4]))
    Q,E = inspect(466,1,7,13,5,qs,left,right,owner)
    require((Q,E) == (465,461) and Q > E, "missing exponent falsifier")
    require(determinant(43,1,2,3,0,0) == 0, "late-target zero factor")
    require(actual_scan(43)[1][2] == 1, "late-target assumption really fails")
    require(window(466,1,7,13,0) == [], "zero window boundary")
    require(31**20 > 461**9, "repeated label falsifier")
    require(actual_scan(467)[1].get(3) != 1, "endpoint perturbation")

def main():
    controls()
    ps = [p for p in range(2,301) if factors(p) == (p,)]
    cases = changed = multi = 0
    for n in range(2,901):
        selected,owner = actual_scan(n)
        for J in (1,2,3,5,7):
            for b in selected:
                if b == 0 or n-b == 1:
                    continue
                maps = []
                for p in ps:
                    if p >= n or owner.get(p,n) <= b:
                        continue
                    labels = {}
                    for q in factors(n-b):
                        for j in range(min(J,n//p)):
                            if (n//p-j)%q == 0 and b < n%p+j*p:
                                labels[q] = j
                                break
                    if labels:
                        maps.append((p,labels))
                for (p,left),(r,right) in combinations(maps,2):
                    if r > 2*p:
                        continue
                    qs = [q for q in left if q in right]
                    if not qs:
                        continue
                    inspect(n,b,p,r,J,qs,left,right,owner)
                    cases += 1
                    changed += any(left[q] != right[q] for q in qs)
                    multi += len(qs)>1
    require((cases,changed,multi) == (1507440,861506,200477),
            ("regression coverage changed",cases,changed,multi))
    print("PASS", {"endpoints":899, "pair_bundles":cases,
                   "differing_slots":changed, "multiple_labels":multi})

if __name__ == "__main__":
    main()
