#!/usr/bin/env python3
from math import gcd, isqrt, prod
from fractions import Fraction
from itertools import combinations

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def prime(m):
    return m>=2 and all(m%d for d in range(2,isqrt(m)+1))

def scan(n, D=None, reverse=False):
    D=n-1 if D is None else min(D,n-1)
    offsets=range(1,D+1)
    if reverse:
        offsets=reversed(offsets)
    prior=[n]
    out=set()
    for a in offsets:
        if all(gcd(n-a,m)==1 for m in prior):
            out.add(a)
            prior.append(n-a)
    return out

def packing(n):
    return {a for a in range(1,n) if gcd(n-a,n)==1 and
            (n-a==1 or prime(n-a))}

def weight(A):
    return sum((Fraction(1,a) for a in A),Fraction(0))

def run():
    misses=late=full=0
    first=None
    for n in range(2,501):
        A=packing(n); B=scan(n)
        require(scan(n,reverse=True)==A,('reverse',n))
        require(all(gcd(n-a,n)==1 for a in A),('anchor',n))
        require(all(gcd(n-a,n-b)==1 for a,b in combinations(A,2)),('admissible',n))
        if A!=B and first is None:
            first=n
        for a in range(1,n):
            if a in A or gcd(n-a,n)>1:
                continue
            misses+=1
            blockers=[b for b in A if gcd(n-a,n-b)>1]
            require(blockers and all(b>a for b in blockers),('late-only',n,a))
            late+=len(blockers)
        full+=1
    require(first==5,'smallest')
    require(scan(5)=={1,2,4} and packing(5)=={2,3,4},'fixture')
    require(weight(scan(5))==Fraction(7,4) and weight(packing(5))==Fraction(13,12),'fixture weight')
    shifts=forced=prefix=0
    for Y in (2,3,5,7,11,13,17,19,23):
        ps=[p for p in range(2,Y+1) if prime(p)]
        Q=prod(ps)
        for h in range(1,Y+1):
            for k in (1,2,3,5):
                n=k*Q-h
                if n<=Y:
                    continue
                B=scan(n,Y)
                A={a for a in range(1,Y+1) if gcd(n-a,n)==1 and
                    (n-a==1 or prime(n-a))}
                shifts+=1
                for p in ps:
                    a=p-h
                    if h<p and 2*p<n+h:
                        require(a in B and a not in A,('shift',Y,h,k,p))
                        require(all((n-a)%q for q in range(2,a+1)),('rough',n,a))
                        require(p<=Y and (n-a)%p==0 and n-a>p,'composite')
                        require(n-p>a and gcd(p,n)==1 and gcd(p,n-a)>1,'late owner')
                        forced+=1
                require(weight(B)>=sum((Fraction(1,p-h) for p in ps if p>h and 2*p<n+h),Fraction(0)),'weighted')
        for r in (0,1,Q-1):
            n=Q+Y+r+1
            require(scan(n,Y)==scan(n+Q,Y),('prefix',Y,r))
            prefix+=1
    # Exact finite harmonic bound used for the written explicit height.
    harmonic=0
    for Q in (2,6,30,210):
        phi=sum(gcd(a,Q)==1 for a in range(1,Q+1))
        HQ=sum((Fraction(1,a) for a in range(1,Q+1)),Fraction(0))
        for blocks in (1,2,5,12):
            N=Q*blocks+Q//2
            s=sum((Fraction(1,a) for a in range(1,N+1) if gcd(a+1,Q)==1),Fraction(0))
            h=sum((Fraction(1,k) for k in range(1,blocks+1)),Fraction(0))
            require(s<=HQ+Fraction(phi,Q)*h,'periodic harmonic upper')
            harmonic+=1
    print(f'PASS: {full} complete endpoints; {misses} missing eligible marks; {late} later blockers; {shifts} shifted wheels, {forced} forced separations; {prefix} prefix pairs; {harmonic} harmonic controls; smallest n={first}')

if __name__=='__main__':
    run()
