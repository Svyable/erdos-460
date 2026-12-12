from math import isqrt, prod
from fractions import Fraction as Q
from functools import lru_cache

def require(cond, data):
    if not cond:
        raise RuntimeError(data)

@lru_cache(None)
def least(m):
    if m == 1:
        return 10**30
    for p in range(2,isqrt(m)+1):
        if m%p==0:
            return p
    return m

def D(n): return isqrt(n-1)

@lru_cache(None)
def weights(n):
    out=[Q(0)]
    for d in range(1,D(n)+1):
        out.append(out[-1]+(Q(1,d) if least(n-d)>d else 0))
    return out

def tail(n,A): return weights(n)[-1]-weights(n)[A-1]
def low(n,A): return weights(n)[A-1]

def expiries(n,A):
    return [p for p in range(A+1,D(n)+1) if least(n-p)==p]

def budget(n,A,H):
    return H*Q(1,A+1)+Q(1,A)

def height(n,A):
    H=0
    while n >= (A+1)**(H+1):
        H+=1
    return H

one=blocks=heightchecks=forward=0
for n in range(2,701):
    for A in range(1,D(n)+1):
        ps=expiries(n+1,A)
        e=sum((Q(1,p) for p in ps),Q(0))
        H=height(n+1,A)
        require(all(p> A and n+1==0+(n+1)//p*p and least(p)==p for p in ps),("prime",n,A,ps))
        require(len(ps)==len(set(ps)) and (n+1)%prod(ps)==0,("product",n,A,ps))
        require((A+1)**len(ps)<=n+1 and len(ps)<=H,("height",n,A,ps,H))
        require(e<=H*Q(1,A+1),("bill",n,A,e,H))
        heightchecks+=4
        u,v=tail(n,A),tail(n+1,A)
        require(v<=u+Q(1,A) and u<=v+e+Q(1,A),("step",n,A,u,v,e))
        require(abs(v-u)<=budget(n+1,A,H),("stepHeight",n,A,u,v,H))
        one+=2
        for h in (0,1,3,8,17):
            m=n+h
            H=height(m,A)
            delta=h*budget(m,A,H)
            require(abs(tail(m,A)-u)<=delta,("block",n,A,h,H))
            require(abs(weights(m)[-1]-(low(m,A)+u))<=delta,("sync",n,A,h,H))
            require(tail(m,A)<=u+h*Q(1,A),("forward",n,A,h))
            blocks+=2
            forward+=1

# Actual primorial bursts: low ages can be highly unstable, but tail bound holds.
for ps in ([2,3,5],[2,3,5,7],[2,3,5,7,11],[2,3,5,7,11,13]):
    n=prod(ps)
    for A in (1,2,ps[-1],min(D(n-1),ps[-1]+1)):
        if A>D(n-1): continue
        H=height(n,A)
        require(abs(tail(n,A)-tail(n-1,A))<=budget(n,A,H),("burst",n,A))
        require(all(p>A for p in expiries(n,A)),("boundary",n,A))
        one+=2

# Nontrivial complete blocks: compare exact min to exact synchronized average.
mins=0
for n in range(25,500,7):
    A=max(1,D(n)//2)
    M=7
    I=list(range(n,n+M))
    H=height(I[-1],A)
    delta=(M-1)*budget(I[-1],A,H)
    mu=sum((tail(m,A) for m in I),Q(0))/len(I)
    k=min(low(m,A) for m in I)+mu
    require(abs(min(weights(m)[-1] for m in I)-k)<=delta,("min",n,A))
    mins+=1
require(expiries(30,1)==[2,3,5] and expiries(30,3)==[5],"prime cutoff")
require(5 not in expiries(15,1),"strict or least-prime falsifier")
require(D(25)==4 and D(26)==5,"square boundary")
require(weights(29)[-1]==Q(7,4) and weights(30)[-1]==1,"genuine burst")
print(f"PASS: {heightchecks} height, {one} step, {blocks} block/sync, {forward} forward, {mins} exact min/mean checks")
