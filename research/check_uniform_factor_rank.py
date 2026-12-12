#!/usr/bin/env python3
from fractions import Fraction
from math import prod

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def factors(m):
    ps=[]
    p=2
    while p*p<=m:
        while m%p==0:
            ps.append(p)
            m//=p
        p+=1
    if m>1:
        ps.append(m)
    return ps

def main():
    X=128
    F={m:factors(m) for m in range(1,X+1)}
    P=[m for m,ps in F.items() if ps==[m]]
    require(all(prod(ps)==m for m,ps in F.items()),"factorization")
    bern=0
    for a in range(1,65):
        for r in range(65):
            require((a+1)**(r+1)<=(a+1)*a**r+r*(a+1)**r,("Bernoulli",a,r))
            if 2*r<=a+1:
                require((a+1)**r<=2*a**r,("half",a,r))
            bern+=1
    transfers=0
    for K in (0,1,2,3,4,8,16,32,128):
        a=2*K+1
        R=max(K,X)
        B=(a+1)**R
        discount=lambda r:a**r*(a+1)**(R-r)
        low=0
        tilted=0
        for n in range(2,X+1):
            for d in range(1,n):
                ps=F[n-d]
                if ps and ps[0]<=d:
                    continue
                w=10**8//d
                tilted+=discount(len(ps))*w
                if len(ps)<=K:
                    require(B<=2*discount(len(ps)),("row",K,n,d))
                    low+=w
            require(B*low<=2*tilted,("prefix",K,n))
            mark=sum(discount(len(F[m]))*sum(10**8//d
                 for d in range(1,(n-m if m==1 else min(n-m,F[m][0]-1))+1))
                 for m in range(1,n))
            require(tilted==mark,("transpose",K,n))
            transfers+=1
    log_checks=0
    for t in (Fraction(1,2),Fraction(3,4),Fraction(31,32)):
        for y in (2,3,5,11,23,127):
            g={m:t**len(ps) if not ps or ps[0]>y else Fraction(0)
               for m,ps in F.items()}
            for n in (2,17,53,127,128):
                lhs=sum((g[m]*sum(F[m]) for m in range(1,n+1)),Fraction())
                rhs=Fraction()
                for p in P:
                    q=p
                    while q<=n:
                        rhs+=g[q]*p*sum((g[k] for k in range(1,n//q+1)),Fraction())
                        q*=p
                require(lhs==rhs,("log convolution",t,y,n))
                log_checks+=1
    print("Bernoulli checks",bern,"scaled prefix/transpose checks",transfers,
          "exact additive convolution checks",log_checks)

if __name__=="__main__":
    main()
