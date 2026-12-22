"""Exact scan with independently computed owner and prime-power tables."""
from fractions import Fraction as F
from math import gcd
N=1500
P=[[] for _ in range(N+1)]
for q in range(2,N+1):
    if not P[q]:
        for x in range(q,N+1,q):
            v=x
            while v%q==0:
                v//=q
            P[x].append((q,x//v))
H=[F(0)]
for i in range(1,N+1):
    H.append(H[-1]+F(1,i))
first={}
counts=[0,0,0]
for n in range(6,N+1):
    s=n%2
    D=n//3
    A=[n]
    owner={q:n for q,_ in P[n]}
    for x in range(n-1,0,-1):
        if all(gcd(m,x)==1 for m in A):
            A.append(x)
            for q,_ in P[x]:
                assert q not in owner
                owner[q]=x
    used=set()
    for p in range(5,D+1):
        if P[p]!=[(p,p)] or (n-s)%p==0:
            continue
        x=n-s-p
        if x in A:
            continue
        past=[(q,owner[q]) for q,_ in P[x] if owner[q]>x]
        assert past
        if any(m-x<10*q or H[m//q]*len(P[m])*(n-m+1)<=q for q,m in past):
            continue
        counts[0]+=1
        far=all(m-x>=14*q for q,m in past)
        keys=[(q,z) for q,z in P[x] if q>s+p or z>D]
        forward=[q for q,z in keys if owner[q]<x]
        if far:
            first.setdefault(bool(forward),(n,p,x,keys,past))
        if forward:
            counts[1]+=1
            for q in forward:
                m=owner[q]
                assert m in A and m<x and (x-m)%q==0 and q<=n-m
        elif keys:
            counts[2]+=1
            for q,z in keys:
                assert z>D and q not in used and 10*q<=s+p
                used.add(q)
assert all(counts) and len(first)==2
assert first[False][:3]==(123,41,81) and first[True][:3]==(171,41,129)
print('four-return unpaid, forward, backward with power',counts)
print('first six-return controls',first)
