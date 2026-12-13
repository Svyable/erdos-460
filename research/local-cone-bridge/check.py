"""Exact finite checks of the local bridge and its global obstruction."""
from itertools import product
from math import prod, isqrt

def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def rough(n,a,ps): return all((n-a)%p for p in ps if p<=a)
def count(n,L,U,ps): return sum(rough(n,a,ps) for a in range(L,U+1))
def defect(vals,k): return sum((v-k)*(v-k-1) for v in vals)
def require(b,msg):
    if not b: raise RuntimeError(msg)

checks=0
for N in range(1,7):
    for C in product(range(-1,4),repeat=N):
        if any(C[i+1]>C[i]+1 for i in range(N-1)): continue
        for k in range(4):
            E=defect(C,k)
            for r in range(N):
                if 3*E < r*(r+1)*(r+2):
                    require(all(C[z]>k-r for z in range(N-r)), (C,k,r,E))
                checks+=1
require(checks==76180,checks)
plateau=fibers=0
for U in range(2,14):
    ps=primes(U); P=prod(ps)
    if P<=U: P*=2
    for L in range(2,U+1):
        for r in range(L-1):
            require(P+r>U and count(P+r,L,U,ps)==0,("plateau",U,L,r))
            plateau+=1
        for M in range(1,L):
            if P%M: continue
            for r in range(M):
                require(count(P+r,L,U,ps)==0 and (P+r)%M==r,("fiber",U,L,M,r))
                fibers+=1
require((plateau,fibers)==(364,963),(plateau,fibers))
cases=pair_tests=positive_shells=certs=0
cert_lowers=[]
for D in range(3,101):
    ps=primes(D); L=D//2+1; U=D; a0=D*D+1; a1=(D+1)**2; H=U-L+1
    vals=[count(n,L,U,ps) for n in range(a0,a1+H+2)]
    core=vals[:a1-a0+1]; actual=min(core); positive_shells+=actual>0
    N=len(core); rows=[[rough(n,a,ps) for n in range(a0,a1+1)] for a in range(L,U+1)]
    S=sum(map(sum,rows)); J=sum(sum(x and y for x,y in zip(rows[i],rows[j])) for j in range(H) for i in range(j)); T=S+2*J
    require((S,T)==(sum(core),sum(c*c for c in core)),("moments",D))
    pair_tests+=H*(H-1)//2
    found=0
    for k in range(1,H+1):
        for m in range(1,k+1):
            r=k-m+1
            E=defect(vals[:N+r],k)
            if 3*E<r*(r+1)*(r+2):
                require(m<=actual,("bad certificate",D,k,m,E,actual))
                found=max(found,m)
            cases+=1
    if found:
        certs+=1
        cert_lowers.append((D,L,U,actual,found))
require((positive_shells,certs,cases,pair_tests)==(79,2,44198,41650),(positive_shells,certs,cases,pair_tests))
require(cert_lowers==[(16,9,16,1,1),(19,10,19,1,1)],cert_lowers)
print("local cone cases",checks,"plateau positions",plateau,"fiber zeros",fibers)
print("square shells 98; actually positive",positive_shells,"certified",certs,"trials",cases,"pair identities",pair_tests)
print("certified shells",cert_lowers)
ps=primes(19)
vals=[count(n,10,19,ps) for n in range(362,403)]
S=sum(vals); T=sum(v*v for v in vals); J=(T-S)//2
require((S,J,defect(vals,2))==(90,60,6),(S,J,defect(vals,2)))
require(3*defect(vals,2)<2*3*4 and min(vals[:39])>=1,vals)
print("square19 exact fixture: S=90 J=60 E2=6; 3E2=18<24")
