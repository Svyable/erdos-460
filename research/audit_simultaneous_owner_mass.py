"""Exact CRT controls for simultaneous actual sole-owner packets.
No floating arithmetic, no unchecked assertions, no random search.
"""
from math import gcd, prod, isqrt
from fractions import Fraction

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def primes(n):
    ok=bytearray(b"\1")*(n+1)
    ok[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if ok[p]:
            ok[p*p:n+1:p]=b"\0"*(((n-p*p)//p)+1)
    return [p for p in range(2,n+1) if ok[p]]

def greedy(n,D):
    S=[0]
    for a in range(1,D+1):
        if all(gcd(n-a,n-b)==1 for b in S):
            S.append(a)
    return S

def crt(rs,H):
    x=0
    M=1
    for p,r in rs:
        x += M*((r-x)*pow(M,-1,p)%p)
        M*=p
    if x<=H:
        x+=((H-x)//M+1)*M
    require(H<x<=H+M,"CRT height")
    return x,M

def extend(n,D,b,T,N):
    M=prod(p for p in primes(D) if (n-b)%p)
    require(M>0 and M<=10000,"bounded control multiplier")
    qs=[q for q in primes(max(D,T,M+b)*3+100) if q>max(D,T,M+b)][:N]
    require(len(qs)==N,"prime supply")
    A=[b+M*q for q in qs]
    X=max(D,max(A))
    require(X<=200000,"bounded control cutoff")
    n1,W=crt(((p,n%p if p<=D else b%p) for p in primes(X)),(X+1)**2)
    require(n1> X*X,"square cutoff")
    require(all(n1%p==n%p for p in primes(D)),"congruence replay")
    require(greedy(n1,D)==greedy(n,D),"actual prefix replay")
    return n1,X,list(zip(A,qs)),M

def verify(n,D,b,marks):
    S=greedy(n,D)
    require(b in S,"selected owner")
    for a,q in marks:
        require(a not in S and a*a<n and q>b and (n-b)%q==0 and (n-a)%q==0,"actual rejection")
        require(all((n-a)%p for p in primes(isqrt(a))),"self-roughness")
        require([c for c in S if c<a and gcd(n-a,n-c)>1]==[b],"sole owner")
    return sum((Fraction(1,a) for a,q in marks),Fraction(0))

# The second extension deliberately preserves the first owner's packet.
count=0
for n0 in range(5,31):
    D=2
    if greedy(n0,D)!=[0,1,2]: continue
    for order in ([1,2],[2,1]):
        n,D,pack1,M1=extend(n0,2,order[0],0,1)
        try:
            n,D,pack2,M2=extend(n,D,order[1],D,1)
        except RuntimeError:
            continue
        require(verify(n,D,order[0],pack1)>0,"preserved first mass")
        require(verify(n,D,order[1],pack2)>0,"new second mass")
        require(greedy(n,2)==[0,1,2],"initial two owners preserved")
        count+=1
require(count>0,"test coverage")
print(f"{count} exact simultaneous two-owner CRT controls")
