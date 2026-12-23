"""Independent scan. Charge all incidences, including shared owners."""
from fractions import Fraction
from math import gcd
N=800
pf=[set() for _ in range(N+1)]
for q in range(2,N+1):
    if not pf[q]:
        for i in range(q,N+1,q):
            pf[i].add(q)
first={}
hits=0
for n in range(6,N+1,2):
    A=[n]
    for m in range(n-1,0,-1):
        if all(gcd(m,t)==1 for t in A):
            A.append(m)
    for p in range(5,n):
        if pf[p]!={p} or n%p==0 or n-p in A:
            continue
        x=n-p
        past=[(m,q) for m in A if m>x for q in pf[m]&pf[x]]
        if not past or any(m-x<=12*q for m,q in past):
            continue
        future=[m for m in A if m<x and gcd(m,x)>1]
        first.setdefault(bool(future),(n,p,future))
        for z in (p,2*p,3*p):
            if z>=n or not any(q>z for q in pf[x]):
                continue
            assert future
            if any(q<=z for m in future for q in pf[m]&pf[x]):
                continue
            hits+=1
            assert all(n-m>z for m in future)
            assert (z+1)**len(future)<=x
            assert sum(Fraction(1,n-m) for m in future)<=Fraction(len(future),z+1)
assert hits and len(first)==2
print("large-label checks",hits,"first empty and nonempty",first)
# An empty later neighborhood is possible if the fresh prime is omitted.
assert first=={False:(46,43,[]),True:(76,43,[11])}
