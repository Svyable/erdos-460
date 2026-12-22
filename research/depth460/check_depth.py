#!/usr/bin/env python3
"""Small exact controls for the depth and first-residue cuts."""
from math import gcd,isqrt
def prime(x):
    return x>1 and all(x%d for d in range(2,isqrt(x)+1))
def factors(x):
    a=[]
    for d in range(2,isqrt(x)+1):
        while x%d==0:a.append(d);x//=d
    if x>1:a.append(x)
    return a
def scan(n,anchor):
    s=[0] if anchor else []
    for a in range(1,n):
        if a==1 or all(gcd(n-a,n-b)==1 for b in s):s.append(a)
    return set(s)
def need(cond,msg):
    if not cond:raise ValueError(msg)
num=chains=0;maxdepth=0
for n in range(2,513):
    p=next(q for q in range(2,n+2) if prime(q) and n%q)
    for a in range(1,n):
        if all(q>a for q in factors(n-a)):
            need(p**len(factors(a))<=a,(n,p,a))
            if a<p*p:need(a==1 or prime(a),(n,p,a))
            num+=1
    for anchor in (True,False):
        s=scan(n,anchor)
        if anchor:
            for a in s-{0}:need(p**len(factors(a))<=a,(n,p,a))
        for q in range(2,n+1):
            if not prime(q):continue
            r=n%q;depth=0
            while r and r not in s:
                b=next(b for b in sorted(s) if b<r and gcd(n-r,n-b)>1)
                v=factors(gcd(n-r,n-b))[0]
                nr=n%v
                need(v<q and 2*nr<r,(n,q,v,b,r,nr))
                q,r=v,nr;depth+=1
            chains+=1;maxdepth=max(maxdepth,depth)
need(5 in scan(62,True) and 11 not in scan(62,True) and 2 not in scan(62,True),"anchor control")
print(num,"rough offsets;",chains,"first-attempt chains; maximum depth",maxdepth)
for p in (2,3,5,7,11,13):
    mod=1
    for q in range(2,p):
        if prime(q):mod*=q
    ell=next(q for q in range(p*p+1,100000) if prime(q) and (p*p+q)%mod==0 and (p*p+q)%p!=0)
    need(all(q>p*p for q in factors(ell)),(p,ell))
    print("sharp square boundary",p,p*p+ell,p*p)
