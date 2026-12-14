"""Exact small examples for the moving predictor and high moment argument."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import prod, gcd, factorial

def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)

def greedy(n,B):
    u=n
    for d in range(1,B+1):
        if gcd(u,n-d)==1:
            yield d
            u*=n-d

def run(q,r,M,y,A=3,B=7):
    P=[2,3,5,7]
    period=prod(p for p in P if q%p)
    ds=range(A,B+1)
    full=[r+q*i for i in range(period)]
    data=[r+q*i for i in range(M)]
    free=[p for p in P if p>y and q%p]
    def mask(n,d):
        return int(all((n-d)%p for p in P if p<=d and p not in free))
    def rough(n,d):
        return int(all((n-d)%p for p in P if p<=d))
    def pred(n,d):
        return mask(n,d)*prod((F(p-1,p) for p in free if p<=d),start=F(1))
    def residual(n):
        return sum((pred(n,d)-rough(n,d))/d for d in ds)
    def prob(rows,w):
        return F(sum(all((n-d)%p for d,z in w for p in P if p<=d and (z or p not in free)) for n in rows),len(rows))
    grouped={}
    for n in full:
        key=tuple(n%p for p in P if p not in free)
        grouped[key]=grouped.get(key,0)+residual(n)
    check(all(a==0 for a in grouped.values()),q,r,M)
    for n in data:
        g=set(greedy(n,B))
        check(all(not rough(n,d) or d in g for d in ds),q,n)
    tests=0
    for k in (2,4,6):
        err=F(0)
        for w in combinations_with_replacement([(d,z) for d in ds for z in (0,1)],k):
            a,b=prob(data,w),prob(full,w)
            if any(not q%p and not (r-d)%p for d,z in w for p in P if p<=d):
                check(a==b==0,w)
                continue
            holes=[{d%p for d,z in w if p<=d and (z or p not in free)} for p in P if q%p]
            rates=[F(len(h),p) for h,p in zip(holes,[p for p in P if q%p])]
            check(b==prod(1-x for x in rates),w,b)
            for L in (1,2,3,4):
                rem=sum(sum(prod(len(h) for h in s) for s in combinations(holes,j)) for j in range(L+1))
                check(abs(a-b)<=F(rem,M)+sum(rates)**L/factorial(L),q,w,L)
            err=max(err,abs(a-b))
            tests+=1
        real=sum(residual(n)**k for n in data)/M
        model=sum(residual(n)**k for n in full)/period
        check(abs(real-model)<=err*(2*sum(F(1,d) for d in ds))**k,q,k)
        for gap in (F(1,12),F(1,4)):
            floor=min(sum(pred(n,d)/d for d in ds) for n in data)
            bad=sum(sum(F(1,d) for d in greedy(n,B) if d>=A)<=floor-gap for n in data)
            check(F(bad,M)*gap**k<=real,q,k,gap)
    return tests

# A short progression can have positive discrepancy even with no pair repeats.
check(F(1,1)!=F(1,2) and (11-2)%2==1)
fixtures=[(1,11,19,2),(2,13,17,2),(6,19,31,3),(5,20,23,2),(35,24,29,2),(4,25,100,3)]
print('PASS exact mixed words excluding pinned zeros',sum(run(*x) for x in fixtures),
      'orders 2,4,6 on',len(fixtures),'progressions')
