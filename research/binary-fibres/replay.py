#!/usr/bin/env python3
from collections import defaultdict
from fractions import Fraction
from itertools import product, combinations
from math import gcd, isqrt, prod

def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def primes(n):
    return [p for p in range(2,n+1)
            if all(p%q for q in range(2,isqrt(p)+1))]

def factors(n):
    out=set()
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            out.add(p)
            while n%p==0:
                n//=p
        if p*p>n:
            break
    if n>1:
        out.add(n)
    return out

def split(a,D):
    u=1; v=a
    for p in primes(D):
        while v%p==0:
            v//=p; u*=p
    check(u*v==a and all(p<=D for p in factors(u))
          and all(p>D for p in factors(v)),("split",a,D,u,v))
    return u,v

def scan(n,H):
    out=[0]
    for a in range(1,min(n,H+1)):
        if all(gcd(n-a,n-b)==1 for b in out):
            out.append(a)
    return out

def crt(D,E):
    ps=primes(D); B=prod(ps)
    r=sum((B//p)*pow(B//p,-1,p) for p in E)%B
    n=B+r
    check(n>D and B<=n<2*B and all(n%p==int(p in E) for p in ps),
          ("lift",D,E,n))
    return n

def euler(ps):
    return prod((Fraction(p,p-1) for p in ps), start=Fraction(1))

counts=defaultdict(int)
def test(n,D,H):
    check(D>=2 and all(n%p==0 or (n-1)%p==0 for p in primes(D)),
          ("wheel",n,D))
    H=min(H,n-1)
    selected=scan(n,H); ss=set(selected)
    E={p for p in primes(D) if (n-1)%p==0}
    F=set(primes(D))-E
    eligible=[a for a in range(2,H+1) if gcd(n-a,n)==gcd(n-a,n-1)==1]
    fibres=defaultdict(list)
    colour={}
    edges={}
    owner_groups=defaultdict(dict)
    slab_groups=defaultdict(dict)
    full_edges=defaultdict(list)
    badmass=Fraction()
    old=set(sorted(E)[::2]); new=E-old
    M=max(1,D//2)
    for a in eligible:
        if a in ss:
            counts["selected"]+=1
        sides=[]
        for s,allowed in ((0,E),(1,F)):
            u,v=split(a-s,D)
            check(factors(u)<=allowed,("small support",n,D,a,s,u))
            ps=factors(v)
            for p in ps:
                fibres[s,p].append(a)
            sides.append(ps)
            counts["split"]+=1
            if a<(D+1)**2:
                check(len(ps)<=1 and (not ps or u<=D and v in ps),
                      ("square split",n,D,a,s,u,v))
        if a>D and a in ss:
            u,v=split(a,D)
            if u>M or bool(factors(u)&new):
                badmass+=Fraction(1,a)
        for p,r in product(*sides):
            for b in full_edges[p,r]:
                check((a-b)%(p*r)==0 and a-b>=p*r,("parallel edge spacing",n,D,p,r,a,b))
                counts["parallel spacing"]+=1
            full_edges[p,r].append(a)
        if a<(D+1)**2 and all(sides):
            edge=tuple(next(iter(ps)) for ps in sides)
            check(edge not in edges or edges[edge]==a,("parallel",n,D,a,edge))
            edges[edge]=a; counts["edges"]+=1
        if a in ss:
            continue
        owners=[]
        for b in selected:
            if b>=a:
                break
            for q in factors(gcd(n-a,n-b)):
                check(b>1 and q>D,("chronology",n,D,a,b,q))
                owners.append((b,q))
                for s,ps in enumerate(sides):
                    for p in ps:
                        check(q!=p,("colour equals coordinate",n,D,a,s,p,q))
                        slab=(a-s)//p//(2*(D+1))
                        sg=slab_groups[b,s,p,slab]
                        check(q not in sg or sg[q]==a,("slab matching",n,D,b,s,p,slab,q,a))
                        sg[q]=a
                        counts["slab incidence"]+=1
                        if a<(D+1)**2:
                            key=(s,p,q)
                            check(key not in colour or colour[key]==a,("matching",n,D,key,a,colour.get(key)))
                            colour[key]=a
                            owner_groups[b,s,p][q]=a
                            counts["incidence"]+=1
        check(bool(owners),("actual rejection",n,D,a,selected))
        counts["rejected"]+=1
    for (s,p),rows in fibres.items():
        for b,a in combinations(rows,2):
            for q in factors(gcd(n-a,n-b)):
                gap=(a-b)//p
                check(q>D and q!=p and gap%(2*q)==0 and gap>=2*q,
                      ("cofactor gap",n,D,s,p,q,b,a))
                counts["gap"]+=1
    for (b,s,p),labels in owner_groups.items():
        P=prod(labels)
        check((n-b)%P==0 and (D+1)**len(set(labels.values()))<=P<=n-b,
              ("height tariff",n,D,b,s,p,labels,P))
        counts["owner groups"]+=1
    for key,labels in slab_groups.items():
        b=key[0]; P=prod(labels)
        check((n-b)%P==0 and (D+1)**len(set(labels.values()))<=P<=n-b,
              ("slab height tariff",n,D,key,labels,P))
        counts["slab owner groups"]+=1
    # Finite control for the written convolution inequality, without
    # asserting a numerical Mertens bound or simulating infinite AP batches.
    hold=euler(old)
    old_prefix=sum((Fraction(1,u) for u in range(1,M+1)
                    if factors(u)<=old),Fraction())
    bad_budget=hold*(euler(new)-1)+hold-old_prefix
    Hrough=euler(p for p in primes(H) if p>D)
    check(badmass<=bad_budget*Hrough,
          ("bad cofactor convolution",n,D,H,badmass,bad_budget,Hrough))
    counts["convolution"]+=1
    counts["scans"]+=1

# Complete small histories: every cutoff through the first missing prime,
# capped at 19. Find the first genuine equality-gap example independently.
first=None
for n in range(2,401):
    selected=scan(n,n-1)
    if first is None:
        for b in selected:
            if b<2:
                continue
            for a in range(b+1,n):
                if a in selected or gcd(n-a,n)!=1 or gcd(n-a,n-1)!=1:
                    continue
                for q in factors(gcd(n-a,n-b)):
                    for s in (0,1):
                        for p in factors(gcd(a-s,b-s)):
                            if p>2 and q>2 and a-b==2*p*q:
                                first=(n,2,s,p,q,b,a)
                                break
                        if first: break
                    if first: break
                if first: break
            if first: break
    for D in (2,3,5,7,10,11,13,17,19):
        if all(n%p==0 or (n-1)%p==0 for p in primes(D)):
            test(n,D,n-1)
check(first==(38,2,0,3,5,3,33),("first sharp fixture",first))

# CRT masks are genuinely realized at integer endpoints. Prefix scan
# stops at square band; no claim of complete scan at these huge n.
mask_count=0
for D in (3,5,7,11,13,17,19):
    ps=primes(D)
    for mask in product((0,1),repeat=len(ps)):
        E={p for p,x in zip(ps,mask) if x}
        test(crt(D,E),D,(D+1)**2-1)
        mask_count+=1

for n,D,b,rows in ((385,11,24,((62,19),(138,19))),
                   (6861,10,10,((44,17),(88,13)))):
    H=(D+1)**2-1
    S=scan(n,H)
    check(b in S,("actual owner",n,b))
    for a,q in rows:
        check(a not in S and gcd(n-a,n)==gcd(n-a,n-1)==1
              and (n-a)%q==(n-b)%q==0,("fixture",n,b,a,q))
    test(n,D,H)
check(31*2==62 and 61==62-1 and 23*6==138 and 137==138-1,
      "matching coordinates")
check(44%11==88%11==0 and 6851%(13*17)==0,"owner degree fixture")
print("PASS",dict(sorted(counts.items())), "CRT masks",mask_count,
      "first sharp",first,"matching and owner degree fixtures passed")
