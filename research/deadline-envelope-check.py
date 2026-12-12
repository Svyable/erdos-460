"""Independent arithmetic envelopes. Explicit checks, including under -O."""
from collections import defaultdict
from math import gcd,isqrt,prod
from pathlib import Path
from fractions import Fraction
import csv
def check(h,msg):
    if not h: raise AssertionError(msg)
def factors(n):
    ps=[];p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:ps.append(n)
    return ps
def independent(n,D):
    # Direct factoring of translates and direct gcd acceptance.
    first=set();dead={};actual=[n];L=[];U=[];W=[]
    for d in range(1,D+1):
        if gcd(n-d,n)>1:continue
        ps=factors(n-d)
        potential=first.intersection(ps)
        force=not potential
        keep=not any(p in dead for p in ps)
        accepted=all(gcd(n-d,m)==1 for m in actual)
        check(not force or accepted,("lower",n,d))
        check(not accepted or keep,("upper",n,d))
        if force:L.append(d)
        if keep:U.append(d)
        if accepted:actual.append(n-d);W.append(d)
        for p in ps:
            if force or potential=={p}:dead.setdefault(p,d)
        first.update(ps)
        check(all(any(gcd(m,p)==p for m in actual[1:]) for p in ps if p in dead),
              ("bad deadline",n,d))
    return L,W,U
checks=0;largest=Fraction();worst=None
for n in range(3,3001):
    D=isqrt(n-1)
    L,W,U=independent(n,D)
    check(set(L)<=set(W)<=set(U),(n,D))
    gap=sum((Fraction(1,d) for d in set(U)-set(W)),Fraction())
    if gap>largest:largest=gap;worst=n
    checks+=1
print(f"all_inputs={checks} largest_upper_gap={largest} at_n={worst}")
with (Path(__file__).parent/'deadline-envelope.csv').open() as f:
    rows={int(r['Y']):r for r in csv.DictReader(f)}
n=1
for y in (2,3,5,7,11,13,17,19):
    n*=y
    if y<7:continue
    r=rows[y]
    L,W,U=independent(n,isqrt(n-1))
    L,W,U=([d for d in S if d>y] for S in (L,W,U))
    for S,key,count in ((L,'L','forced'),(W,'W','selected'),(U,'U','upper')):
        check(len(S)==int(r[count]),(y,key,'count'))
        lo=sum(10**12//d for d in S)
        hi=sum((10**12+d-1)//d for d in S)
        check((lo,hi)==(int(r[key+'lo']),int(r[key+'hi'])),(y,key,'weight'))
    print(f"primorial Y={y} forced={len(L)} selected={len(W)} upper={len(U)}")
