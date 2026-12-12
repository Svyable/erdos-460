#!/usr/bin/env python3
"""Exact primorial replay of global blocker-slot capacity; no floats."""
from math import gcd, isqrt, prod
from collections import defaultdict

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def primes(n):
    return [p for p in range(2,n+1) if all(p%j for j in range(2,isqrt(p)+1))]

def run(Y):
    n=prod(primes(Y))
    D=isqrt(n-1)
    hits=[[] for _ in range(D+1)]
    for p in primes(D):
        for d in range(n%p,D+1,p):
            hits[d].append(p)
    owners={p:0 for p in hits[0]}
    rejected={}
    chosen=[0]
    for d in range(1,D+1):
        blocked=[q for q in hits[d] if q in owners]
        if blocked:
            rejected[d]=blocked
        else:
            chosen.append(d)
            for p in hits[d]:
                owners[p]=d
    # Verify this independent prime-event scan against the literal greedy scan.
    direct=[0]
    for d in range(1,D+1):
        if all(gcd(n-d,n-b)==1 for b in direct):
            direct.append(d)
    require(chosen==direct,"scanner mismatch")
    rows=defaultdict(lambda: defaultdict(set))
    for d,qs in rejected.items():
        if gcd(n,d)!=1:
            continue
        for q in qs: # all actual blockers, not a favorable assignment
            b=owners[q]
            require(b>0 and b<d and b%2==d%2==1 and q>Y, "bad owner/eligibility")
            require((d-b)%(2*q)==0, "bad slot")
            k=(d-b)//(2*q)
            for p in hits[d]:
                if p in owners and owners[p]>d:
                    require(p!=q and p>Y,"bad delayed prime")
                    rows[q][k].add(p)
    total=0
    for q,slots in rows.items():
        b=owners[q]
        require((n-b)%q==0,"owner not divisible")
        m=(n-b)//q
        K=(D-b)//(2*q)
        for s in [Y+1,2*Y+1,4*Y+1]:
            R=0
            while s**(R+1)<=m:
                R+=1
            count=0
            bound=1
            for k,ps0 in slots.items():
                require(1<=k<=K,"slot out of range")
                ps={p for p in ps0 if p>=s}
                c=m-2*k
                require(c>0 and c%prod(ps)==0, "cofactor product does not divide")
                require(s**len(ps)<=c and len(ps)<=R,"row capacity failed")
                count+=len(ps)
                bound*=c
            require(s**count<=bound and count<=K*R,"global capacity failed")
            if s==Y+1:
                total+=count
    print(f"PASS Y={Y}, strict D={D}, blocker groups={len(rows)}, incidences={total}")

for Y in [3,5,7,11,13,17,19]:
    run(Y)
# Tight single-row product and duplicate-prime falsifier.
require((7*3*5)//7==3*5,"tight cofactor control")
require(gcd(3,3)!=1,"duplicate prime invalid")
