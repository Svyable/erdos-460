"""Exact finite arithmetic controls for the arbitrary-owner construction."""
from collections import defaultdict
from fractions import Fraction
from math import gcd,isqrt,prod

def require(p,msg):
    if not p: raise RuntimeError(msg)
def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def crt_step(x,M,r,p):
    return x+M*(((r-x)*pow(M,-1,p))%p),M*p
marks=0
for b in range(2,11):
    W=prod(p for p in range(2,b+1) if prime(p))
    classes=defaultdict(list)
    for q in range(b+1,b+201):
        if prime(q): classes[q%W].append(q)
    c,Q=max(classes.items(),key=lambda v:len(v[1]))
    Q=Q[:6]
    X=b+2*max(Q)+1
    x,M=0,1
    for p in range(2,X+1):
        if prime(p):
            d=(2 if (2*c)%p==1 else 1) if p<=b else 0
            x,M=crt_step(x,M,(b+d)%p,p)
    n=x+(X+1)**2*M
    S=[]
    target={b+2*q:q for q in Q}
    for a in range(X+1):
        blockers=[v for v in S if gcd(n-a,n-v)>1]
        if not blockers:S.append(a)
        if a in target:
            q=target[a]
            require(blockers==[b],f"incorrect sole owner {b},{a},{blockers}")
            require((n-b)%q==0 and (n-a)%q==0,"missing designated prime")
            require(a*a<=n,"cutoff failed")
            require(all((n-a)%p for p in range(2,isqrt(a)+1) if prime(p)),"not self-rough")
            marks+=1
    require(b in S,"prescribed owner rejected")
print(f"Exact CRT plus genuine greedy scan: {marks} target marks; all nine prescribed owners passed.")
