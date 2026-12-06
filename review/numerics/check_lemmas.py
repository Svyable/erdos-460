#!/usr/bin/env python3
"""Independent finite checks of individual lemmas in PR #3 (ProofBot review).
Pure Python; separate from greedy_exact.c."""
import math, sys
from math import factorial, gcd
NMAX=10**6
spf=list(range(NMAX+1))
for i in range(2,int(NMAX**.5)+1):
    if spf[i]==i:
        for j in range(i*i,NMAX+1,i):
            if spf[j]==j: spf[j]=i
def primes_of(m):
    s=set()
    while m>1:
        p=spf[m]; s.add(p)
        while m%p==0: m//=p
    return s
def greedy(n,b):
    """returns list of (d, m, proper) selected, b=True includes offset 0."""
    used=primes_of(n) if b else set(); out=[]
    for d in range(1,n):
        m=n-d; f=primes_of(m)
        if used & f: continue
        used|=f; out.append((d,m, m>=2 and spf[m]<=d))
    return out
def isprime(p): return p>=2 and spf[p]==p
ok=True
# (a) factorial forcing, ElementaryProper sec 2 and ProperLimitingLaw sec 4
for y in (3,4,5):
    M=factorial(y+3)
    for s,b in ((0,False),(2,True)):
        for k in range(1, max(2,(60000-2)//M+1)):
            n=k*M+s
            sel={d:pr for d,m,pr in greedy(n,b)}
            for p in range(3,y+1):
                if isprime(p):
                    d=p+s
                    if not sel.get(d,False): ok=False; print("FORCING FAIL",y,n,p)
print("(a) factorial forcing on progressions n=kM+s: ", "PASS" if ok else "FAIL")
# (b) small-prime suppression (ZeroLiminf step 1): n=-c mod Q_y, c=0 zero-conv, c=1 no-zero
ok=True; cnt=0
for y in (3,5,7,11,13):
    Q=math.prod(p for p in range(2,y+1) if isprime(p))
    for c,b in ((0,True),(1,False)):
        n=Q-c
        while n<=60000:
            if n>y:
                cnt+=1
                for d,m,pr in greedy(n,b):
                    if pr and (spf[m]<=y or d<=y or gcd(d+c,Q)!=1): ok=False; print("SUPP FAIL",y,c,n,d)
            n+=Q
print(f"(b) suppression, {cnt} inputs:", "PASS" if ok else "FAIL")
# (c) prime-reservation partition (PrimeReservationAndLocalObstruction.md)
ok=True
def reserved(b,n,p):
    if b and n%p==0: return True
    r=n%p
    return r>0 and (n-r)>=1 and all((n-r)%q for q in range(2,r+1))
for n in range(2,2501):
    for b in (False,True):
        blocks=[primes_of(m) for d,m,pr in greedy(n,b) if pr]
        union=set().union(*blocks) if blocks else set()
        nonres={p for p in range(2,n) if isprime(p) and not reserved(b,n,p)}
        if union!=nonres or sum(len(x) for x in blocks)!=len(union): ok=False; print("RESERVE FAIL",n,b); break
print("(c) proper blocks partition nonreserved primes, n<=2500:", "PASS" if ok else "FAIL")
# (d) sum_{m<=N} k(P^-(m)) <= 20N and D_j bound
def lev(p):
    k=0
    while 2**(2**(k+1))<=p: k+=1
    return k
levcache={}
S=0; D=[0]*6; worst=0; worstD=0
checkpoints={10**e for e in range(1,7)}|{65536,65535,65537,256,255}
for m in range(2,NMAX+1):
    p=spf[m]; k=levcache.get(p)
    if k is None: k=levcache[p]=lev(p)
    S+=k
    for j in range(1,k+1): D[j]+=1
    N=m
    if N in checkpoints or N%50000==0:
        K=lev(N)
        worst=max(worst,S/N)
        if K>=2:
            B=K//2
            for j in range(1,K+1):
                bnd=4*N*(1/(2**j-1)+1/B)
                worstD=max(worstD,D[j]/bnd)
print(f"(d) max_N sum k(P^-(m))/N over checkpoints N<=1e6: {worst:.4f} (claim <=20); max D_j/bound: {worstD:.4f} (claim <=1)")
# (e) prime harmonic level sums (ProperLimitingLaw sec 1): <=2
lv=[0.0]*4
for p in range(2,NMAX+1):
    if spf[p]==p:
        k=lev(p)
        if k<4: lv[k]+=1/p
print("(e) level sums sum_{k(p)=k} 1/p, k=0..3:",[round(x,4) for x in lv],"(claim each <=2; k=4 not computed)")
# (f) far part pointwise <=2 (ElementaryProper far bound) on greedy, n<=3000
worst=0
for n in range(2,3001):
    for b in (False,True):
        far=sum(1/d for d,m,pr in greedy(n,b) if pr and d>=4**lev(spf[m])*spf[m])
        worst=max(worst,far)
print(f"(f) max far weight (d>=4^k p) over n<=3000: {worst:.4f} (claim <=2)")
