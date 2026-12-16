from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
N=30050
spf=list(range(N))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for a in range(p*p,N,p):
            if spf[a]==a: spf[a]=p
@lru_cache(None)
def rough(n):
    return {d for d in range(1,n) if n-d==1 or spf[n-d]>d}
def factors(n):
    while n>1:
        p=spf[n]
        yield p
        while n%p==0:n//=p
checks=0
for y in (5,7,11,13):
    M=prod(p for p in range(2,y+1) if spf[p]==p)
    base=rough(M)
    assert base.intersection(range(1,y+1))=={1}
    for h in range(1,y+1):
        pos=rough(M+h)
        tail={a for a in base if a>y}
        kept={a for a in tail if a+h in pos}
        for a in tail-kept:
            assert any(a<p<=a+h and (M+p-a)%p==0 for p in factors(M-a))
        pos_loss=sum((F(1,a) for a in tail-kept),F(0))
        pos_budget=sum((F(1,y) for j in range(1,h+1) for p in factors(M+j) if p>y),F(0))
        assert pos_loss<=pos_budget
        assert sum((F(1,a)-F(1,a+h) for a in kept),F(0))<=F(h,y)
        neg=rough(M-h)
        nt={d+h for d in neg if d>y}
        for a in nt-base:
            assert any(a-h<p<=a and (M-a)%p==0 and (M-(a-p))%p==0
                       for p in factors(M-a))
        neg_gain=sum((F(1,a-h) for a in nt-base),F(0))
        neg_budget=sum((F(1,y) for j in range(0,h) for p in factors(M-j) if p>y),F(0))
        assert neg_gain<=neg_budget
        for a in range(2*h+1,y+1): assert ((a-h) in neg)==(spf[a]==a)
        checks+=1
print(f'Exact rational replay passed {checks} signed-shift pairs')
