"""Exact independent controls for cumulative expiry, transport and CRT."""
from fractions import Fraction as F
from math import gcd, isqrt

def check(condition):
    if not condition:
        raise ValueError('failed deep block control')

def least(x):
    for i in range(2, isqrt(x)+1):
        if x%i == 0:
            return i
    return x

def scan(n, anchor):
    owners = [n] if anchor else []
    for m in range(n-1, 0, -1):
        if all(gcd(m, b)==1 for b in owners):
            owners.append(m)
    return set(owners) - {n}

def weight(n, W):
    return sum((F(1,n-m) for m in W), F())

def run():
    N = 450
    rows = [(m+least(m), least(m)) for m in range(2,N)]
    checks = 0
    for n in range(2,N+1):
        R = {m for m in range(1,n) if all(m%q for q in range(2,n-m+1))}
        W = [t-p for t,p in rows if t-p<n<t]
        check(len(W)==len(set(W)) and set(W)==R-{1})
        total = weight(n,R)
        check(weight(n,W)+F(1,n-1)==total)
        for b in [True,False]:
            check(R <= scan(n,b))
        for D in range(1, min(n,21)):
            tail = {m for m in R if D<n-m}
            for h in range(D+1):
                check(all(m<n-h and (m==1 or least(m)>n-h-m) for m in tail))
                check(weight(n,tail)<=weight(n-h,tail))
                checks += 1
    # The boundary m=n-D cannot be transported to endpoint n-D.
    check(least(5)>9-5 and 9-5==4 and 5==9-4)
    for Y in (7,13,31,53):
        primes = [q for q in range(2,Y+1) if least(q)==q]
        A,M = 0,1
        for p in primes:
            e = 1+p%4
            d = p**(e+1)
            A += M*((p+p**e-A)*pow(M,-1,d)%d)
            M *= d
        for j in range(1,4):
            t = A+j*M
            for p in primes:
                e = 1+p%4
                m = t-p
                check(m%p**e==0 and m%p**(e+1)!=0)
                check(all(m%q for q in range(2,p)))
            for h in range(1,6):
                W = [t-p for p in primes if p>5]
                check(weight(t-h,W) >= sum((F(1,p) for p in primes if p>5), F()))
    for k,n in [(1,6),(2,30030)]:
        caps = {}
        for m in range(2,n):
            q = least(m)
            if 1 < n-m < q:
                caps[m+q] = caps.get(m+q, F()) + F(1,n-m)
        check(all(k*w <= 1 for w in caps.values()))
        # Including offset 1 defeats the cap at k=2.
        if k==2:
            check(k*F(1,1)>1 and least(n-1)>1)
    print(N-1,'endpoints,',checks,'tail transports, 12 CRT centers')

if __name__ == '__main__':
    run()
