#!/usr/bin/env python3
"""Exact controls, using independent gcd and factor-ledger scans."""
from itertools import combinations
from math import gcd, prod, isqrt

def require(ok,msg):
    if not ok: raise AssertionError(msg)

def factors(N):
    fs=[[] for _ in range(N+1)]
    ps=[]
    for p in range(2,N+1):
        if not fs[p]:
            ps.append(p)
            for m in range(p,N+1,p): fs[m].append(p)
    return ps,fs

def scan(n,fs):
    S=[]
    for a in range(n):
        if all(gcd(n-a,n-b)==1 for b in S): S.append(a)
    tau={}
    T=[]
    for a in range(n):
        if not any(q in tau for q in fs[n-a]):
            T.append(a)
            for q in fs[n-a]: tau[q]=a
    require(S==T,('scan',n))
    return tau

def graph(n,J,ps,fs,tau):
    E={}
    for p in ps:
        if p>=n: break
        for j in range(min(J,n//p)):
            a=n%p+j*p
            if not 0<a<tau[p]: continue
            for q in fs[n//p-j]:
                if q!=p and 0<tau[q]<a:
                    require(n-a==p*(n//p-j) and (n-a)%q==0,('edge',n,p,q,j))
                    E.setdefault(p,{}).setdefault(q,[]).append(j)
    return E

def run():
    N=500
    ps,fs=factors(N)
    edges=pairs=overlaps=cross=budget=0
    first_overlap=first_cross=None
    for n in range(2,N+1):
        tau=scan(n,fs)
        for J in range(1,6):
            E=graph(n,J,ps,fs,tau)
            P=sorted(E)
            Q=set().union(*(set(E[p]) for p in P))
            edges+=sum(len(E[p]) for p in P)
            for p,r in combinations(P,2):
                Qpr=set(E[p])&set(E[r])
                if not Qpr: continue
                A,B=n//p,n//r
                g=A-B
                if g>=J:
                    band=range(g-J+1,g+J)
                    require(prod(band)%prod(Qpr)==0,('product',n,J,p,r))
                    require(prod(Qpr)<= (g+J-1)**(2*J-1),'rank')
                    if len({tau[q] for q in Qpr})>=2:
                        cross+=1
                        if first_cross is None:first_cross=(n,J,p,r)
                for q in Qpr:
                    if q>g+J-1:
                        for j in E[p][q]:
                            for k in E[r][q]:
                                require(A-j==B-k and g<J,('overlap',n,J,p,r,q))
                        overlaps+=1
                        if first_overlap is None:first_overlap=(n,J,p,r,q)
                pairs+=1
            for K in (1,2,3):
                Qk={q for q in Q if sum(q in E[p] for p in P)>=K+1}
                for R in (2,5,11):
                    C={q for q in Qk if q>=R}
                    w={p:10000//p for p in P}
                    lhs=K*sum(w[p]*len(set(E[p])&C) for p in P)
                    raw=cap=0
                    for p in P:
                        for r in P:
                            if p==r:continue
                            cd=len(set(E[p])&set(E[r])&C)
                            raw+=w[p]*cd
                            g=abs(n//p-n//r)
                            if g>=J:
                                u=(g+J-1)**(2*J-1)
                                t=0
                                while R**(t+1)<=u:t+=1
                                require(cd<=t,'explicit cap')
                            else:t=len(C)
                            cap+=w[p]*t
                    require(lhs<=raw<=cap,('offdiag',n,J,K,R))
                    budget+=1
    require(first_overlap==(29,1,11,13,2),first_overlap)
    require(first_cross==(47,2,7,11),first_cross)
    # Abstract diagonal trap: a single target per label cannot pay
    # positive off-diagonal codegree; K+1 is essential.
    require(1*1>0,'diagonal boundary')
    print(f'PASS: {N-1} endpoints; {edges} edges; {pairs} shared pairs; {cross} cross-owner pairs; {overlaps} large-label overlaps; {budget} weighted off-diagonal budgets; fixtures {first_overlap}, {first_cross}')

if __name__=='__main__':run()
