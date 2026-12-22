#!/usr/bin/env python3
"""Independent exact checks for the center-two rough-prefix replay barrier."""
from math import prod,gcd
from fractions import Fraction

def require(ok,msg):
    if not ok: raise RuntimeError(msg)

def primes(h):
    out=[]
    for p in range(2,h+1):
        if all(p%q for q in out if q*q<=p): out.append(p)
    return out

def rough(n,H,ps):
    return [a for a in range(1,H+1) if all((n-a)%p for p in ps if p<=a)]

def mass(xs):
    return sum((Fraction(1,a) for a in xs),Fraction())

def scan(n,H,anchor):
    sel=[0] if anchor else []
    for a in range(1,H+1):
        if a==1 or all(gcd(n-a,n-b)==1 for b in sel): sel.append(a)
    return set(sel)

checks=0
for H in range(5,251):
    ps=primes(H)
    Q=prod(p for p in ps if p<=H-2)
    n=prod(ps)*(H+1)+2
    require(rough(n,H,ps)==[1,3],("base",H))
    for k in (0,1,17,1000):
        require(rough(n+Q*k,H,ps)==[1,3],("replay",H,k))
        checks+=1
    for p in ps:
        if p>H-2: continue
        D=Q//p
        # Same construction but multiply only other primes instead of every
        # positive nonmultiple. Both satisfy the exact divisibility interface.
        M=D*prod(q for q in ps if q!=p)
        for N in (0,17,10**6):
            A=n+M*p*(N+1)
            l=2 if p==3 and (A+M-3)%3==0 else 1
            x=A+M*l
            require(x>=N and (x-n)%D==0 and mass(rough(x,H,ps))>Fraction(4,3),("escape",H,p,N))
            checks+=1
    if H%17==0:
        for k in (0,1):
            x=n+Q*k
            R=set(rough(x,H,ps))
            require(all(R<=scan(x,H,seed) for seed in (False,True)),("rough accepted",H))
            checks+=2
require(rough(2312,11,primes(11))==[1,3],"negative control base")
require(rough(2342,11,primes(11))==[1,3,9],"omitted seven")
print(f"{checks} exact replay/escape/greedy checks")

