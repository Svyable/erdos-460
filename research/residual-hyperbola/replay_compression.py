#!/usr/bin/env python3
"""Exact two-tier packing, both arithmetic and actual greedy rows."""
from math import gcd, isqrt
from collections import defaultdict

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def ceildiv(a,b):
    return (a+b-1)//b

def validate(n,b,q,J,Z,rows):
    rows=sorted(rows)
    if not rows: return False
    P,U=rows[0][0],rows[-1][0]
    T=(n-b-1)//(P*q)
    H=ceildiv(J*U*U,n)
    H1=min(H,ceildiv(J*U,q))
    H2=min(H,ceildiv(J*U,q*(Z+1)))
    keys=[]
    for p,d,t in rows:
        require(b<d<J*p and p*q*t+d==n,("row",n,p,d,t))
        require(t==1 or t>Z,("rough",n,t))
        k=p%H1 if t==1 else H1+H2*(t-(Z+1))+p%H2
        require(0<=k<H1+H2*max(T-Z,0),("range",n,k))
        keys.append(k)
    require(len(set(keys))==len(keys),("collision",n,rows))
    cap=H1+H2*max(T-Z,0)
    require(len(rows)<=cap,("capacity",n,rows))
    if n<=P*q*(Z+1)+b:
        require(len(rows)<=H1,("unit",n,rows))
    return cap < H*(1+max(T-Z,0))

def main():
    N=500
    spf=list(range(N+1))
    for p in range(2,isqrt(N)+1):
        if spf[p]==p:
            for m in range(p*p,N+1,p):
                if spf[m]==m: spf[m]=p
    fs=[set() for _ in range(N+1)]
    for m in range(2,N+1):
        p=spf[m]; fs[m]=fs[m//p]|{p}
    primes=[p for p in range(2,N+1) if spf[p]==p]
    counts=defaultdict(int)
    for n in range(2,N+1):
        selected=[]; tau={}
        for d in range(n):
            if all(gcd(n-d,n-e)==1 for e in selected):
                selected.append(d)
                for p in fs[n-d]: tau[p]=d
        for J in (1,2,3,5,8):
            for Z in (1,2,3,5):
                groups=defaultdict(list)
                for p in primes:
                    if p>n: break
                    if p<=Z: continue
                    for j in range(min(J,n//p)):
                        d=n%p+j*p; c=n//p-j
                        if not 0<d<tau[p] or any(r<=Z for r in fs[c]): continue
                        for q in fs[c]:
                            if q<=Z or q<J or not 0<tau[q]<d: continue
                            groups[q].append((p,d,c//q))
                for q,rows in groups.items():
                    rows.sort()
                    require(len({p for p,_,_ in rows})==len(rows),("duplicate",n,q))
                    for family in (rows,rows[::2],rows[1::2]):
                        if not family: continue
                        improved=validate(n,tau[q],q,J,Z,family)
                        counts["families"]+=1
                        counts["rows"]+=len(family)
                        counts["improved"]+=improved
                        counts["above_square"]+=J*family[-1][0]**2>n
    # Pure arithmetic families, including high-height cases with no
    # assumption of genuine ownership; these test only the geometry.
    for n in range(10,150):
        for q in range(2,8):
            for J in (1,2,4):
                if J>q: continue
                for b in (0,1,3):
                    for Z in (1,2,3):
                        rows=[]
                        for p in range(2,n+1):
                            for t in range(1,n//(p*q)+1):
                                d=n-p*q*t
                                if b<d<J*p and (t==1 or t>Z):
                                    rows.append((p,d,t))
                        if rows:
                            validate(n,b,q,J,Z,rows)
                            counts["arithmetic"]+=1
    print("PASS exact two-tier compression",dict(sorted(counts.items())))

if __name__=="__main__":
    main()
