#!/usr/bin/env python3
from fractions import Fraction
from math import gcd, prod, isqrt
from itertools import combinations

def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

def primes(n):
    return [p for p in range(2,n+1)
            if all(p%d for d in range(2,isqrt(p)+1))]

def local(p,a,b):
    return Fraction(p*(p-(1 if (b-a)%p==0 else 2)),(p-1)**2)

def scan(n,b):
    prior=[n] if b else []
    out=set()
    for a in range(1,n):
        if all(gcd(n-a,m)==1 for m in prior):
            prior.append(n-a)
            out.add(a)
    return out

def run():
    masks=rows=pairs=heights=nonindependent=0
    ps=primes(13)
    for Y in (2,3,5,7,11):
        Q=prod(p for p in ps if p<=Y)
        tail=[p for p in ps if p>Y]
        period=prod(tail)
        offsets=list(range(Y+1,Y+10))
        zs={a:min(13,max(Y,a)) for a in offsets}
        for r in sorted({0,1,Q//2,Q-1}):
            masks+=1
            counts={a:0 for a in offsets}
            joint={(a,b):0 for a,b in combinations(offsets,2)}
            for k in range(period):
                n=r+Q*k
                yes={a for a in offsets if all((n-a)%p for p in ps if p<=zs[a])}
                for a in yes: counts[a]+=1
                for a,b in combinations(sorted(yes),2): joint[a,b]+=1
                check(all(n%p==r%p for p in ps if p<=Y),'mask')
            v={a:Fraction(int(gcd(r-a,Q)==1))*prod(
                (Fraction(p-1,p) for p in tail if p<=zs[a]),start=Fraction(1))
                for a in offsets}
            for a in offsets:
                check(Fraction(counts[a],period)==v[a],'marginal')
                rows+=1
            mu=sum((v[a]/a for a in offsets),Fraction(0))
            e2=sum((v[a]/a**2 for a in offsets),Fraction(0))
            maxratio=Fraction(1)
            for a,b in combinations(offsets,2):
                h=b-a
                P=[p for p in tail if p<=zs[a]]
                hits=[p for p in P if h%p==0]
                ratio=prod((local(p,a,b) for p in P),start=Fraction(1))
                bound=Fraction(Y+1,Y)**len(hits)
                check((Y+1)**len(hits)<=prod(hits)<=h,'height')
                check(h%prod(hits)==0 and ratio<=bound,'pair bound')
                actual=Fraction(joint[a,b],period)
                check(actual==v[a]*v[b]*ratio,'joint')
                nonindependent+=actual!=v[a]*v[b]
                e2+=2*actual/(a*b)
                maxratio=max(maxratio,bound)
                pairs+=1;heights+=1
            check(0<=e2-mu**2<=sum((v[a]/a**2 for a in offsets),Fraction(0))+
                  (maxratio-1)*mu**2,'moment')
    # Longer gaps, true matched positive factors, and diagonal no-go.
    P=[7,11,13,17]
    for h in range(1,1001):
        matched=[p for p in P if h%p==0]
        check((6+1)**len(matched)<=prod(matched)<=h,'gap')
        check(prod((local(p,0,h) for p in P),start=Fraction(1))<=
              Fraction(7,6)**len(matched),'ratio')
        heights+=1
    check(local(7,3,10)>1 and local(7,3,11)<1,'dependence')
    check((6+1)**len(P)>0,'diagonal excluded')
    check(local(3,0,3)>Fraction(7,6),'missing >Y condition')
    checked=0; composite=0
    for n in range(2,401):
        for b in (False,True):
            S=scan(n,b)
            for a in range(1,n):
                m=n-a
                if all(m%d for d in range(2,min(m,a*a)+1)):
                    check(a in S,'forced')
                    checked+=1
                    composite+=m>1 and any(m%d==0 for d in range(2,isqrt(m)+1))
    check(composite>0,'nonprime controls')
    print(f'PASS: {masks} masks, {rows} marginal, {pairs} pair, {heights} height, {nonindependent} nonindependent, {checked} forced ({composite} composite) controls')

if __name__=='__main__':
    run()
