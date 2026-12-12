#!/usr/bin/env python3
"""Exact finite wheel moments and actual greedy candidate/blocker checks.
These tests are not an analytic verification of Suzuki or the sieve."""
from fractions import Fraction
from math import gcd, isqrt, prod
import json

def require(x,msg):
    if not x: raise AssertionError(msg)

def primes_to(n):
    if n<2: return []
    bits=bytearray(b'\x01')*(n+1)
    bits[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if bits[p]:
            bits[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if bits[p]]

def wheel(Y,Js):
    ps=primes_to(Y)
    n=prod(ps)
    unit=[int(gcd(x,n)==1) for x in range(n)]
    V=Fraction(sum(unit),n)
    for h in range(max(Js)):
        actual=sum(unit[x]*unit[(x+h)%n] for x in range(n))
        predicted=prod(p-(1 if h%p==0 else 2) for p in ps)
        require(actual==predicted,'pair CRT')
    out=[]
    for J in Js:
        z=sum(unit[-j%n] for j in range(J))
        s1=s2=covered=0
        for x in range(n):
            s1+=z; s2+=z*z; covered+=z>0
            z+=unit[(x+1)%n]-unit[(x-J+1)%n]
        expected2=J*sum(unit)+2*sum((J-h)*prod(p-(1 if h%p==0 else 2)
                                                  for p in ps) for h in range(1,J))
        require(s1==J*sum(unit) and s2==expected2,'window moments')
        require(s1*s1<=covered*s2,'second moment')
        require(2*covered>=2*s1-(s2-s1),'Bonferroni')
        require(covered<=s1,'union')
        out.append(dict(J=J,mean=str(Fraction(s1,n)),second=str(Fraction(s2,n)),
                        covered=str(Fraction(covered,n)),V=str(V)))
    return dict(Y=Y,period=n,windows=out)

def scan(n,D):
    hits=[[] for _ in range(D+1)]
    for p in primes_to(D):
        for a in range(n%p,D+1,p): hits[a].append(p)
    owner={p:0 for p in hits[0]}
    selected=[]
    for a in range(1,D+1):
        if all(p not in owner for p in hits[a]):
            selected.append(a)
            owner.update((p,a) for p in hits[a])
    return selected,owner,hits

def direct(n,D):
    selected=[]
    for a in range(1,D+1):
        if gcd(n,a)==1 and all(gcd(n-a,a-b)==1 for b in selected):
            selected.append(a)
    return selected

def primorial(Y,Js):
    n=prod(primes_to(Y))
    D=isqrt(n-1)
    selected,owner,hits=scan(n,D)
    if Y<=19: require(direct(n,D)==selected,'direct scan')
    S=set(selected)
    rows=[]
    for J in Js:
        stats=dict(J=J,primes=0,eligible_prime_count=0,acquired_by_window=0,
                   unacquired_with_candidate=0,eligible_hits_unacquired=0)
        for p in primes_to(D//J):
            if p<=Y: continue
            stats['primes']+=1
            r=n%p; H=r+(J-1)*p
            require(0<r and H<=D,'strict cutoff')
            E=[]
            for j in range(J):
                a=r+j*p; c=n//p-j
                require(n-a==p*c and c>0,'exact quotient')
                require((gcd(c,n)==1)==(gcd(n-a,n)==1),'eligibility')
                if gcd(c,n)==1:E.append((j,a,c))
            if not E:continue
            stats['eligible_prime_count']+=1
            if p in owner and owner[p]<=H:
                stats['acquired_by_window']+=1
                require(owner[p] in S,'owner')
                continue
            stats['unacquired_with_candidate']+=1
            chosen=[]
            for j,a,c in E:
                require(a not in S,'unacquired candidate accepted')
                qs=[q for q in hits[a] if q in owner and 0<owner[q]<a]
                require(qs,'no earlier blocker')
                q=min(qs)
                require(q!=p and q>Y and c%q==0,'cofactor blocker')
                chosen.append(q)
            require(len(set(chosen))==len(chosen),'short-window injectivity')
            stats['eligible_hits_unacquired']+=len(chosen)
        require(stats['eligible_prime_count']==stats['acquired_by_window']+
                stats['unacquired_with_candidate'],'split')
        rows.append(stats)
    return dict(Y=Y,n=n,D=D,selected_middle=sum(a>Y for a in S),windows=rows)

if __name__=='__main__':
    result=dict(wheel=[wheel(y,[1,2,3,5,9,17,32]) for y in [2,3,5,7,11,13]],
                primorial=[primorial(y,[1,2,3,5,9] if y>=11 else [1,2]) for y in [3,5,7,11,13,17,19,23]])
    n=9699690
    S,O,_=scan(n,307)
    require(O[79]==307 and O[59]==31 and 149 not in S and gcd(n//79-1,n)==1,'fixture')
    result['fixture']=dict(n=n,p=79,eligible_hit=149,actual_owner=307,blocker=59,blocker_owner=31)
    print(json.dumps(result,indent=2,sort_keys=True))
