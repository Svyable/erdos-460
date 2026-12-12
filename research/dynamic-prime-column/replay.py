#!/usr/bin/env python3
"""Finite exact tests of residue-column ownership, off-prime roughness,
and conditional reciprocal-charge inequality at the same endpoint."""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError('Assertions disabled')

def factors(x):
    out=[]
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            out.append(p)
            while x%p==0: x//=p
    if x>1: out.append(x)
    return out

def primes(n):
    return [p for p in range(2,n+1) if factors(p)==[p]]

def greedy(n):
    u=[0]
    for b in range(1,n):
        if all(gcd(n-b,n-c)==1 for c in u):
            u.append(b)
    return u

K=1<<20
tested=0
all_failed=0
rough_cases=0
cost_checked=0
active_examples=[]
for n in range(5,241):
    gs=greedy(n); sel=set(gs)
    owners={}
    for c in gs:
        for q in factors(n-c):
            assert q not in owners
            owners[q]=c
    for p in primes(min(n,65)):
        r=n%p
        if not (0<r<p):continue
        for L in range(1,min(11,(n-r-1)//p+1)):
            bs=[r+i*p for i in range(L)]
            assert all(b<n for b in bs)
            for c in gs:
                if p|(n-c):continue
                assert c==r+(c-r)//p and c>=r and (c-r)%p==0
            hnone=all(b not in sel for b in bs)
            if not hnone:
                continue
            all_failed+=1
            hrough=True
            qs=[]
            for b in bs:
                off=[q for q in factors(n-b) if q!=p]
                if any(q<L or n%q==0 for q in off):
                    hrough=False
                    break
                actual=[(q,owners[q]) for q in off if q in owners and owners[q]<b]
                assert actual,(n,p,r,L,b,off,gs)
                q,c=actual[0]
                assert q>=L and c>0 and c<b and n%q!=0
                qs.append((q,c))
            if not hrough:continue
            rough_cases+=1
            assert len({q for q,c in qs})==L,(n,p,r,L,qs)
            if L>1 and len(active_examples)<15:
                active_examples.append((n,p,r,L,bs,qs))
            for R in range(0,12):
                if n>=L**(R+1):continue
                cost=sum(K//b for b in bs)
                ownercost=sum(K//c for c in gs if c)
                assert cost <= R*ownercost,(n,p,r,L,R,bs,qs)
                cost_checked+=1
                break
            tested+=1
print(f'PASS all-failed-prefixes={all_failed}, off-prime-rough actual histories={rough_cases}, dynamic pairwise prime charge tests={cost_checked}')
print('active examples',active_examples[:8])
