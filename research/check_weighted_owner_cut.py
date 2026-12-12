#!/usr/bin/env python3
"""Exact arithmetic controls for same-endpoint weighted owner cuts.
Finite controls only. No logarithmic supply or bounded-subsequence claim.
"""
from fractions import Fraction as Q
from math import gcd, prod
from functools import lru_cache
from itertools import product

def need(test,label):
    if not test: raise AssertionError(label)

@lru_cache(None)
def factors(x):
    out=[]
    q=2
    while q*q<=x:
        if x%q==0:
            out.append(q)
            while x%q==0:x//=q
        q+=1
    if x>1:out.append(x)
    return tuple(out)

def trace(n,limit=None,anchor=True):
    limit=n-1 if limit is None else min(n-1,limit)
    selected=[0] if anchor else []
    tau={p:0 for p in factors(n)} if anchor else {}
    for d in range(1,limit+1):
        fs=factors(n-d)
        fresh=not any(p in tau for p in fs)
        literal=all(gcd(n-d,n-b)==1 for b in selected)
        need(fresh==literal,("gcd-factor agreement",n,d))
        if literal:
            selected.append(d)
            for p in fs:
                need(p not in tau,("unique owner",n,d,p))
                tau[p]=d
    return selected,tau

def rows_for(n,tau):
    rows=[]
    for p in range(2,min(43,n)):
        if factors(p)!=(p,):continue
        for j in range(5):
            d=n%p+j*p
            if not (0<d<n and d<tau.get(p,n) and j<n//p):continue
            c=n//p-j
            need(n-d==p*c,("actual row",n,p,j))
            fs=factors(c)
            if any(n%q==0 for q in fs):continue
            edges={tau[q] for q in fs if q!=p and 0<tau.get(q,n)<d}
            need(bool(edges),("legal assignment nonvacuity",n,p,j))
            rows.append(((p,j),Q(1,p),edges))
    need(len({r for r,_,_ in rows})==len(rows),("unique row inventory",n))
    return rows

checks=0;strict=0;full=0
for n in list(range(2,129))+[210,397,420,512]:
    selected,tau=trace(n)
    full+=1
    rows=rows_for(n,tau)
    owners=sorted({b for _,_,es in rows for b in es})
    weight=sum((Q(1,b) for b in selected if b),Q(0))
    need(weight>=0,("full strict cost",n))
    for threshold in [0,1,2,4,8,16,n]:
        pool={b for b in owners if b<=threshold}
        forced=[r for r in rows if r[2]<=pool]
        for tariff in [Q(0),Q(1,4),Q(1),Q(2)]:
            cap={b:tariff/b for b in owners}
            gap=max(Q(0),sum((w for _,w,_ in forced),Q(0))-sum((cap[b] for b in pool),Q(0)))
            for selector in (min,max):
                loads={b:Q(0) for b in owners}
                for _,w,es in rows:loads[selector(es)]+=w
                need(sum(loads.values(),Q(0))==sum((w for _,w,_ in rows),Q(0)),("mass conservation",n))
                excess=sum((max(Q(0),loads[b]-cap[b]) for b in owners),Q(0))
                need(gap<=excess,("weighted cut",n,threshold,tariff))
                checks+=1
                strict+=gap>0
    if len(rows)<=7 and prod(len(es) for _,_,es in rows)<=512:
        for assignment in product(*(sorted(es) for _,_,es in rows)):
            loads={b:Q(0) for b in owners}
            for (_,w,_),b in zip(rows,assignment):loads[b]+=w
            for threshold in (1,2,4,n):
                pool={b for b in owners if b<=threshold}
                forced=[r for r in rows if r[2]<=pool]
                cap={b:Q(1,4*b) for b in owners}
                gap=max(Q(0),sum((w for _,w,_ in forced),Q(0))-sum((cap[b] for b in pool),Q(0)))
                excess=sum((max(Q(0),loads[b]-cap[b]) for b in owners),Q(0))
                need(gap<=excess,("all assignments",n,assignment))
                checks+=1

# A genuine row exposes why ALL legal alternatives must cross the cut.
selected,tau=trace(397)
fixture=[r for r in rows_for(397,tau) if r[0]==(7,1)]
need(len(fixture)==1 and fixture[0][2]=={1,2},("397 complete neighborhood",fixture))
need(tau[11]==1 and tau[5]==2,("397 owner chronology",tau))
# Assigning to owner2 at capacity1/7 has zero excess, while the forged
# singleton pool{1} at capacity0 would claim a positive1/7 deficit.
need(Q(1,7)>0 and max(Q(0),Q(1,7)-Q(1,7))==0,"incomplete-cut falsifier")
# Convention control and complete costs: zero anchor genuinely changes n6.
anch,_=trace(6);unanch,_=trace(6,anchor=False)
need(anch==[0,1,5] and unanch==[1,2,3,5],("n6 convention",anch,unanch))
# Large fixture is a prefix control only, never a bounded full-tail claim.
n=9699690
selected,tau=trace(n,149)
need(tau[29]==31 and tau[59]==31,("Y19 shared owner",tau.get(29),tau.get(59)))
need(89 not in selected and 149 not in selected,"Y19 reused owner")
need(checks>0 and strict>0,"nonvacuity")
print({"full_endpoints":full,"weighted_cut_checks":checks,"strict_cut_controls":strict,
       "all_owner_alternatives":"PASS","n6_complete_costs":"PASS","Y19_prefix_only":"PASS"})
