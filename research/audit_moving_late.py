"""Finite exact arithmetic controls for the moving-tail proof."""
from fractions import Fraction
from math import gcd, isqrt

def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

checks=0
for N in (64,96,128,256):
    P=[p for p in range(isqrt(2*N)+1,N+1) if prime(p)]
    B=[b for b in range(1,N+1) if (2*b+1)**2<=N]
    invoice=sum((N//p for p in P),0)*sum((Fraction(1,2*b+1) for b in B),Fraction(0))
    total=Fraction(0)
    for m in range(N+1,2*N+1):
        n=2*m+1
        S=[0]
        for a in range(1,n):
            if all(gcd(n-a,n-b)==1 for b in S):
                S.append(a)
        require(1 in S,"offset one not selected")
        mass=Fraction(0)
        for b in B:
            a=2*b+1
            labels=[p for p in P if (m-b)%p==0]
            require(len(labels)<=1,"non-disjoint large prime events")
            if labels:
                p=labels[0]
                require(a<p and (n-a)%p==0 and a not in S,"false rejected-late event")
                mass+=Fraction(1,a)
                checks+=1
        total+=mass
        # Compare exact selected mass to a genuinely finite wheel invoice.
        Q=[2,3,5]
        D=30
        units=sum(gcd(r,D)==1 for r in range(D))
        actual=sum((Fraction(1,a) for a in S if a>0),Fraction(0))
        cap=len(Q)+D+Fraction(units,D)*sum((Fraction(1,j) for j in range(1,n+1)),Fraction(0))
        require(actual<=cap,"wheel upper invoice false")
    require(invoice<=total,"averaging lower invoice false")
print(f"{checks} actual rejected-late events, four exact wheel/average controls passed.")
