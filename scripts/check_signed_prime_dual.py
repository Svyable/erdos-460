#!/usr/bin/env python3
"""Exact integer signed dual, with separate verification; no asymptotic claim."""
from collections import defaultdict
from fractions import Fraction
from math import gcd

SCALE = 1 << 40
SAMPLES = (768, 954, 1024, 2048, 4096, 8192, 16384)

def factor_table(N):
    f = [[] for _ in range(N+1)]
    for p in range(2,N+1):
        if not f[p]:
            for m in range(p,N+1,p):
                f[m].append(p)
    return f

def greedy(n, zero, f, D):
    owner = dict.fromkeys(f[n],0) if zero else {}
    selected = set()
    for a in range(1,D+1):
        if all(p not in owner for p in f[n-a]):
            selected.add(a)
            owner.update(dict.fromkeys(f[n-a],a))
    return selected, owner

def construct(n, zero, f, S, owner, strategy, D):
    prices = defaultdict(int)  # nonnegative penalties; lambda=-prices
    y = {}
    for a in range(D,0,-1):
        ps = f[n-a]
        if zero and any(owner.get(p)==0 for p in ps):
            continue  # no positive owner column
        cost = SCALE//a
        if a in S:
            y[a] = cost + sum(prices[p] for p in ps)
        else:
            later = {owner[p] for p in ps if owner.get(p,0)>a}
            excess = sum(y[d] for d in later)-sum(prices[p] for p in ps)-cost
            if excess>0:
                earlier = [p for p in ps if 0<owner.get(p,0)<a]
                assert earlier
                if strategy=='earliest':
                    q=min(earlier,key=lambda p:(owner[p],p))
                else:
                    q=max(earlier,key=lambda p:(owner[p],-p))
                prices[q]+=excess
    return y, {p:t for p,t in prices.items() if t}

def verify(n,zero,f,y,prices,D):
    # Does not use greedy owners. Verify each demand and every eligible column.
    forbidden = set(f[n]) if zero else set()
    assert all(0<d<=D and t>=0 and not forbidden.intersection(f[n-d]) for d,t in y.items())
    assert all(1<p<n and f[p]==[p] and p not in forbidden and t>=0 for p,t in prices.items())
    incidence=defaultdict(list)
    for d,t in y.items():
        for p in f[n-d]:
            incidence[p].append(d)
    for a in range(1,D+1):
        ps=f[n-a]
        if forbidden.intersection(ps):
            continue
        hits={d for p in ps for d in incidence[p] if d>a}
        assert y.get(a,0)+sum(y[d] for d in hits)-sum(prices.get(p,0) for p in ps)<=SCALE//a
    return sum(y.values())-sum(prices.values())

def main():
    f=factor_table(max(SAMPLES))
    cases=columns=0
    nonzero={'earliest':0,'latest':0}
    maxima={k:(Fraction(0),None) for k in nonzero}
    for n in (*range(2,513),*SAMPLES):
        for zero in (False,True):
            S,owner=greedy(n,zero,f,n-1)
            rounded=sum(SCALE//a for a in S)
            for strategy in nonzero:
                y,prices=construct(n,zero,f,S,owner,strategy,n-1)
                assert verify(n,zero,f,y,prices,n-1)==rounded
                mass=sum(prices.values())
                nonzero[strategy]+=bool(mass)
                ratio=Fraction(mass,rounded)
                if ratio>maxima[strategy][0]: maxima[strategy]=(ratio,(n,zero,len(prices)))
            columns+=sum(not (zero and gcd(n-a,n)>1) for a in range(1,n))
            cases+=1
    print(f'PASS: {cases} inputs; {2*cases} exact signed certificates; {2*columns} column checks')
    for k in nonzero:
        ratio,where=maxima[k]
        print(f'{k}: {nonzero[k]} nonzero penalty cases; max penalty/rounded W={float(ratio):.12f} at {where}')
    prefixes=prefix_columns=0
    for n in (*range(2,513),*SAMPLES):
        for zero in (False,True):
            for D in sorted({1,max(1,n//8),max(1,n//2)}-{n-1}):
                S,owner=greedy(n,zero,f,D)
                y,prices=construct(n,zero,f,S,owner,'earliest',D)
                assert verify(n,zero,f,y,prices,D)==sum(SCALE//a for a in S)
                prefixes+=1
                prefix_columns+=sum(not (zero and gcd(n-a,n)>1) for a in range(1,D+1))
    print(f'PASS: {prefixes} proper-prefix certificates; {prefix_columns} column checks')
    n=954
    S,owner=greedy(n,False,f,n-1)
    y,prices=construct(n,False,f,S,owner,'earliest',n-1)
    print('n=954 earliest penalties:',sorted(prices.items()))

if __name__=='__main__': main()
