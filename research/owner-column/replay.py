from math import gcd, prod, isqrt
from fractions import Fraction

def factors(x):
    out=set()
    for p in range(2,isqrt(x)+1):
        if p*p>x: break
        if x%p==0:
            out.add(p)
            while x%p==0: x//=p
    if x>1: out.add(x)
    return out

def crt(n,m,r,p):
    if gcd(m,p)!=1: raise ValueError("noncoprime moduli")
    return n+m*((r-n)*pow(m,-1,p)%p),m*p

def witness(Y,K):
    ps=[p for p in range(2,Y+1) if factors(p)=={p}]
    q=Y+1
    while factors(q)!={q}: q+=1
    p=q+1
    while factors(p)!={p}: p+=1
    Q=prod(ps+[q])
    r,M=crt(1,Q,q,p)
    ds=[r+k*M for k in range(1,K+1)]
    fs=set().union(*(factors(d) for d in ds))
    n,m=0,prod(ps)
    n,m=crt(n,m,1,q)
    n,m=crt(n,m,q,p)
    for s in sorted(fs):
        n,m=crt(n,m,1,s)
    n+=m*(ds[-1]**2//m+1)
    owners=[n]
    for a in range(1,q+1):
        if all(gcd(n-a,b)==1 for b in owners): owners.append(n-a)
    if owners!=[n,n-1,n-q]: raise AssertionError("owner not accepted")
    for d in ds:
        if not (Y<q<d and d*d<n and gcd(n,d)==1 and gcd(n-q,n-d)%p==0):
            raise AssertionError("bad demand")
    return q,p,M,n.bit_length(),sum((Fraction(1,d) for d in ds),Fraction())

if __name__=="__main__":
    for Y in (2,3,5,7):
        for K in (10,100,1000):
            q,p,M,bits,w=witness(Y,K)
            print(Y,K,q,p,M,bits,float(w),float(q*w))
