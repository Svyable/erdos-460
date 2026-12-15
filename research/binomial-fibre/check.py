#!/usr/bin/env python3
"""Exact arithmetic against actual anchored greedy histories."""
from math import gcd,prod,comb,factorial,isqrt
from collections import defaultdict

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def primes(n):
    out=[]
    for p in range(2,n+1):
        if all(p%d for d in out if d*d<=p):
            out.append(p)
    return out

def factors(x,ps):
    return [p for p in ps if p<=x and x%p==0]

def scan(n,ps):
    a=[0]
    owner={p:0 for p in factors(n,ps)}
    for d in range(1,n):
        mark=n-d
        if all(gcd(mark,n-b)==1 for b in a):
            a.append(d)
            for p in factors(mark,ps):
                require(p not in owner,("unique",n,p,d))
                owner[p]=d
    return a,owner

def main():
    ps=primes(700)
    endpoints=rows=blocks=multi=improve=nonempty=0
    example=None
    for n in range(2,701):
        S,owner=scan(n,ps)
        endpoints+=1
        for J in (1,2,3,4):
            for R in (1,2):
                Z=2*J
                fs=defaultdict(list)
                for p in ps:
                    if p>n:
                        break
                    for j in range(min(J,n//p)):
                        d=n%p+j*p
                        c=n//p-j
                        if d>=owner[p] or d<=0 or d>=n:
                            continue
                        for q in factors(c,ps):
                            if q==p or q<=Z or R*q>=p:
                                continue
                            b=owner[q]
                            if not 0<b<d:
                                continue
                            require(d not in S,("genuine rejection",n,d))
                            require((d-b)%q==0,("actual period",n,d,b,q))
                            t=(d-b)//q
                            M=(n-b)//q
                            require(0<t<M and (M-t)%p==0,("quotient",n,q,p,t))
                            P=1<<(p.bit_length()-1)
                            fs[q,P].append((p,j,t))
                            rows+=1
                for (q,P),xs in fs.items():
                    b=owner[q]
                    M=(n-b)//q
                    H=min(M-1,(2*J*P-b)//q)
                    require(0<H<P,("horizon",n,q,P,H))
                    targets=[p for p,j,t in xs]
                    require(len(set(targets))==len(targets),("nodup",n,q,xs))
                    require(all(0<t<=H for p,j,t in xs),("period horizon",n,q,xs))
                    B=comb(M-1,H)
                    require(B%prod(targets)==0,("binomial",n,q,P,H,xs))
                    require(P**len(xs)*factorial(H)<=(M-1)**H,("capacity",n,q,P,H,xs))
                    blocks+=1
                    if len(xs)>1:
                        multi+=1
                    # Check interval sub-blocks (not just prefix).
                    lo=min(t for p,j,t in xs)-1
                    hi=max(t for p,j,t in xs)
                    h=hi-lo
                    require(comb(M-lo-1,h)%prod(targets)==0,("shifted binomial",n,q,lo,h,xs))
                    nonempty+=1
                    old=(M-1)**H
                    def count_cap(B):
                        c=0
                        while P**(c+1)<=B:
                            c+=1
                        return c
                    if count_cap(B)<count_cap(old):
                        improve+=1
                        if example is None:
                            example=(n,J,R,q,P,b,H,M,B,count_cap(old),count_cap(B),xs)
    require(6%3==0 and comb(6,3)%3!=0,"small-target cancellation")
    require(multi>0 and improve>0,"nontrivial controls")
    print("endpoints",endpoints,"legal row incidences",rows,"dyadic blocks",blocks,
          "multi-target blocks",multi,"shifted blocks",nonempty,"strict capacity improvements",improve)
    print("first strict improvement (n,J,R,q,P,b,H,M,B,oldcap,newcap,rows):",example)
    print("small target denominator cancellation checked")
if __name__=="__main__":
    main()
