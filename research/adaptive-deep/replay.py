#!/usr/bin/env python3
"""Exact finite controls for Profile.lean; not a numerical asymptotic test."""
from fractions import Fraction
from math import gcd, isqrt, prod
from itertools import product

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def minfac(m):
    if m==1:return None
    return next((d for d in range(2,isqrt(m)+1) if m%d==0),m)

def deep(n,F,a):
    p=minfac(n-a)
    return p is None or F*a<p

def divisor_test(n,F,a):
    return all((n-a)%d for d in range(2,min(F*a,n-a)+1))

def direct(n,D,anchor):
    prior=[n] if anchor else []
    out=set()
    for a in range(1,min(D,n-1)+1):
        m=n-a
        if all(gcd(m,k)==1 for k in prior):
            prior.append(m)
            out.add(a)
    return out

def prime_events(n,D,anchor):
    D=min(D,n-1)
    primes=[p for p in range(2,D+1) if minfac(p)==p]
    hits=[[] for _ in range(D+1)]
    for p in primes:
        for a in range(n%p,D+1,p): hits[a].append(p)
    used=set(hits[0]) if anchor else set()
    out=set()
    for a in range(1,D+1):
        if used.isdisjoint(hits[a]):
            out.add(a)
            used.update(hits[a])
    return out

def mass(S):
    return sum((Fraction(1,a) for a in S),Fraction(0))

def profile(n,L,D,bands):
    return {a for a in range(max(1,L),min(D,n-1)+1)
            if all(a<ell or deep(n,F,a) for ell,F in bands)}

def audit(n,L,D,bands,B,C):
    require(any(ell==L and F>=1 for ell,F in bands),'base')
    P=profile(n,L,D,bands)
    domain={a for a in range(max(1,L),min(D,n-1)+1)}
    P2={a for a in domain if divisor_test(n,max(F for ell,F in bands if ell<=a),a)}
    require(P==P2,('divisor profile',n,L,D,bands))
    bills=[]
    weights=[]
    for A in (B,C):
        S=A&domain
        fs=[{a for a in A if 0<a<n and ell<=a<=D and not deep(n,F,a)} for ell,F in bands]
        union=set().union(*fs)
        require(P<=S,('forced',n,L,D,bands))
        require(S-P<=union,('gap',n,L,D,bands))
        bill=sum(map(mass,fs),Fraction(0))
        w=mass(S)
        require(w==mass(P)+mass(S-P) and w<=mass(P)+bill,'sandwich')
        bills.append(bill); weights.append(w)
    require(weights[0]<=weights[1]+bills[0] and weights[1]<=weights[0]+bills[1],'same endpoint')
    return len(P),sum(w>mass(P) for w in weights)

def run():
    cases=forced=nonzero=0
    for n in range(2,301):
        D=n-1
        B,C=(direct(n,D,b) for b in (True,False))
        require(B==prime_events(n,D,True) and C==prime_events(n,D,False),'scan')
        for L,H in ((1,D),(2,isqrt(n-1)),(7,7),(8,7),(n,n)):
            for F in (1,2,4,9):
                bands=[(L,F),(max(L,5),2*F),(max(L,11),5*F)]
                for ts in (bands,bands[::-1]+[bands[1]]):
                    p,k=audit(n,L,H,ts,B,C)
                    cases+=1;forced+=p;nonzero+=k
    for Y in (2,3,5,7,11,13):
        n=prod(p for p in range(2,Y+1) if minfac(p)==p)
        D=isqrt(n-1)
        B,C=(direct(n,D,b) for b in (True,False))
        require(B==prime_events(n,D,True) and C==prime_events(n,D,False),'primorial scan')
        require({a for a in B if a<=Y}==({1} if D else set()),'prefix')
        for L in (Y+1,2*(Y+1),D+1):
            bands=[(L,1),(2*L,4),(4*L,16)]
            p,k=audit(n,L,D,bands,B,C)
            cases+=1;forced+=p;nonzero+=k
            lower={a for a in B if Y<a<L}
            upper={a for a in B if L<=a<=D}
            require(mass({a for a in B if Y<a<=D})==mass(lower)+mass(upper),'same sequence split')
    require(deep(30,3,7) and not deep(30,4,7),'threshold')
    require(not deep(22,3,1),'equality')
    require(deep(30,100,29),'unit')
    require(7 in direct(30,29,True) and 7 not in profile(30,1,29,[(1,1),(7,4)]),'gap positive')
    require(7 in profile(30,1,29,[(1,1),(8,4)]),'activation boundary')
    require(2 in profile(4,1,3,[(1,0)]) and 2 not in direct(4,3,True),'F>=1 necessary')
    require(3 in profile(5,1,4,[]) and 3 not in direct(5,4,False),'base necessary')
    require(not profile(30,30,30,[(30,1)]) and 0 not in profile(30,0,29,[(0,1)]),'strict')
    # Exact rational geometric and telescoping majorants underlying the
    # written adaptive bound; no numerical exponential-sum test.
    for J in range(100):
        require(sum((Fraction(1,8**j) for j in range(J+1)),Fraction(0))<=Fraction(8,7),'geometric')
        require(sum((Fraction(1,(j+1)**2) for j in range(J+1)),Fraction(0))<=2,'square series')
    print(f'PASS: {cases} profile controls; {forced} forced incidences; {nonzero} positive gaps; 200 series controls; boundary and falsifiers')

if __name__=='__main__':
    run()
