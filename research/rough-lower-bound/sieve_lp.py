#!/usr/bin/env python3
"""Lens 2: the adversary's covering problem and its LP dual for one band.
Sifting primes p<=z, interval of h consecutive integers, residues arbitrary (one class per prime).
TRUE  = min over all residue choices of the number of survivors = min_n #{m in [n,n+h): (m,P)=1}
        (equals 0 exactly when h < j(P), Jacobsthal's function).
LP    = best Type-I certificate: weights lambda_d (d | P) with sum_{d|g} lambda_d <= [g=1] for all g | P
        (so the lower-bound sieve inequality holds pointwise), value
        sum_d lambda_d*h/d + worst-case remainder, remainder of d ranging over [floor(h/d)-h/d, ceil(h/d)-h/d].
        Every residue choice gives survivors >= LP, so LP <= TRUE.
FRAC  = fractional covering LP (x_{p,r} >= 0, sum_r x_{p,r} = 1, cover_m = sum_p x_{p,m mod p}):
        min sum_m max(0, 1 - cover_m). Reported to show its integrality gap."""
import itertools, math
import numpy as np
from scipy.optimize import linprog
def primes(z): return [p for p in range(2,z+1) if all(p%q for q in range(2,int(p**0.5)+1))]
def true_min(z,h):
    P=math.prod(primes(z)); ok=np.ones(P+h,dtype=np.int32)
    for p in primes(z): ok[::p]=0
    c=np.concatenate([[0],np.cumsum(ok)]); w=c[h:h+P]-c[0:P]
    return int(w.min())
def lp(z,h):
    ps=primes(z); k=len(ps); subs=list(itertools.product([0,1],repeat=k))
    d=[math.prod(p for p,b in zip(ps,s) if b) for s in subs]; nD=len(d)
    # vars: lambda (nD, free), t (nD, free). maximize sum lam*h/d + sum t
    c=np.concatenate([-np.array([h/x for x in d]),-np.ones(nD)])
    A=[];b=[]
    for gi,g in enumerate(subs):
        row=np.zeros(2*nD)
        for di,s in enumerate(subs):
            if all(si<=gi_ for si,gi_ in zip(s,g)): row[di]=1
        A.append(row); b.append(1.0 if gi==0 else 0.0)
    for di,x in enumerate(d):
        for r in (math.floor(h/x)-h/x, math.ceil(h/x)-h/x):
            row=np.zeros(2*nD); row[nD+di]=1; row[di]=-r; A.append(row); b.append(0.0)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*(2*nD),method="highs")
    return -res.fun
def frac(z,h):
    ps=primes(z); nv=sum(ps); m=h
    # vars x_{p,r} then s_m ; minimize sum s_m ; s_m >= 1 - sum_p x_{p, m mod p}, s>=0
    c=np.concatenate([np.zeros(nv),np.ones(m)]); A=[];b=[];Aeq=[];beq=[]
    off={};o=0
    for p in ps: off[p]=o; o+=p
    for p in ps:
        row=np.zeros(nv+m); row[off[p]:off[p]+p]=1; Aeq.append(row); beq.append(1)
    for i in range(m):
        row=np.zeros(nv+m); row[nv+i]=-1
        for p in ps: row[off[p]+(i%p)]=-1
        A.append(row); b.append(-1)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=[(0,None)]*(nv+m),method="highs")
    return res.fun
print("z  h   h/z  TRUE   LP(Type-I dual)  FRAC   h*V(z)")
for z in (7,11,13,17):
    V=math.prod(1-1/p for p in primes(z)); jac=None; lpth=None
    for h in list(range(2,4*z,max(1,z//4)))+[z*z//2,z*z,2*z*z,4*z*z,8*z*z]:
        t=true_min(z,h); l=lp(z,h); f=frac(z,h) if h<=4*z else float('nan')
        print("%2d %4d %5.2f %4d %10.3f %10.3f %8.2f"%(z,h,h/z,t,l,f,h*V))
    # thresholds
    h=1
    while true_min(z,h)==0: h+=1
    jac=h
    h=1
    while lp(z,h)<=1e-9: h+=1
    print("z=%d: smallest h with TRUE>0 (Jacobsthal j(P)) = %d ; smallest h with LP>0 = %d ; ratio h_LP/z^2 = %.2f"%(z,jac,h,h/z**2))
