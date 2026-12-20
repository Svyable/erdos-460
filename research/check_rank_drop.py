from fractions import Fraction as F
from math import prod
from functools import cache
@cache
def factors(m):
    for p in range(2,int(m**.5)+1):
        if m%p==0: return (p,)+factors(m//p)
    return () if m==1 else (m,)
def rough(n,k):
    return {m for m in range(1,n) if len(factors(m))>=k and (m==1 or factors(m)[0]>n-m)}
def check(c,msg):
    if not c: raise ValueError(msg)
def verify(N,j):
    before=rough(N-1,j)
    after=rough(N,j)
    lost=before-after
    check(after-before<={N-1},'extra birth')
    check(lost=={N-p for p in range(2,N) if N%p==0 and factors(N-p) and factors(N-p)[0]==p and len(factors(N-p))>=j},'expired')
    return sum((F(1,N-1-m) for m in before),F())-sum((F(1,N-m) for m in after),F())
for N in range(3,501):
    for j in range(6): verify(N,j)
for y,k in [(5,0),(5,1),(5,2),(3,3)]:
    P=[p for p in range(2,y+1) if factors(p)==(p,)]
    d=prod(p**(k+1) for p in P)
    N=sum(p*(d//p**(k+1))*pow(d//p**(k+1),-1,p**(k+1)) for p in P)%d
    while N<=y+2: N+=d
    for j in range(k+1):
        check(verify(N,j)>=sum(F(1,p-1) for p in P)-1,'CRT drop')
check(25 in rough(29,2) and 25 not in rough(30,2) and 25 not in rough(31,2),'seam')
check(10 not in rough(14,2),'missing prime 2')
print('PASS 2988 adjacent comparisons, 10 CRT bounds, strict seam and missing-prime controls')

# Check the same old translates at every age, including both boundaries.
from math import gcd
for k,y,L,D,z in [(0,3,13,1,23),(1,2,9,1,17),(2,2,9,0,13)]:
    pset=[p for p in range(2,z+1) if factors(p)==(p,)]
    mod=prod(p**(k+1) for p in pset)
    M=sum(p*(mod//p**(k+1))*pow(mod//p**(k+1),-1,p**(k+1)) for p in pset)%mod+mod
    start=M-L-1
    d=prod(range(1,y+1))**(k+1)
    old=[p for p in pset if p>D+L+1]
    check(old and L>=d, 'empty test')
    for t in range(start,M):
        for p in old:
            m=M-p
            check(D<t-m<p and m%p**(k+1)==0 and gcd(m,prod(range(1,t-m+1)))==1,'survivor')
        check(sum(F(1,t-(M-p)) for p in old)>sum(F(1,p) for p in old),'mass')
        if t>start and (M-t)%d==0:
            for p in pset:
                if p<=y:
                    check((t-p)%p**(k+1)==0 and gcd(t-p,prod(range(1,p)))==1,'loss')
    check(all((M-p)%p==0 for p in old),'right boundary')
print("PASS shared windows, repeated expiry and excluded right boundary")
