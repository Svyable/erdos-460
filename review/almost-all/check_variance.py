#!/usr/bin/env python3
"""Exact (float) profinite variance of R_D = sum_{d<=D} I_d/d, I_d = 1[X-d has no prime <= d],
X Haar on Zhat, via the closed-form one- and two-point densities, and check of the
inner-sum bound |sum_{a<d2<=D} V(d2)(C_a(d2-a)-1)/d2| <= 1/(a+1) used in ALMOST-ALL.md."""
import sys, math
D=int(sys.argv[1]) if len(sys.argv)>1 else 3000
isp=[True]*(D+1); isp[0]=isp[1]=False
for i in range(2,int(D**.5)+1):
    if isp[i]:
        for j in range(i*i,D+1,i): isp[j]=False
P=[p for p in range(2,D+1) if isp[p]]
V=[1.0]*(D+1)
for d in range(2,D+1): V[d]=V[d-1]*((1-1/d) if isp[d] else 1)
def C(a,h):
    c=1.0
    for p in P:
        if p>a: break
        c*= ((1-1/p) if h%p==0 else (1-2/p))/(1-1/p)**2
    return c
mean=sum(V[d]/d for d in range(1,D+1))
diag=sum(V[d]*(1-V[d])/d/d for d in range(1,D+1))
off=0.0; worst=0.0
A=min(D,int(sys.argv[2]) if len(sys.argv)>2 else 400)
for a in range(1,A+1):
    inner=sum(V[d2]*(C(a,d2-a)-1)/d2 for d2 in range(a+1,D+1))
    worst=max(worst,abs(inner)*(a+1))
    off+=V[a]/a*inner
print(f"D={D}: E R_D={mean:.4f} diag={diag:.4f} offdiag(a<={A})={2*off:.4f} Var~{diag+2*off:.4f}")
print(f"max_a<= {A} of |inner|*(a+1) = {worst:.4f} (claim <= 1);  proven bound Var <= pi^2/6+1 = {math.pi**2/6+1:.4f}")
