#!/usr/bin/env python3
"""Exact finite wheel and adaptive packing replay, including genuine histories."""
from collections import defaultdict
from itertools import combinations
from math import gcd, prod
from random import Random
import argparse

from check_far_period_energy import actual, bits, factor_table, graph
from check_higher_period_energy import fibres, period, maximal_pack, moments


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def phi(M):
    return sum(gcd(r,M)==1 for r in range(M))


def width(R,T,h,q,B):
    d=max(0,B-bits(R*q))
    return T*2**(d-d//h)


def cap(n,D,M,P,T,ph):
    return D*bits(n)*(2*T+2*M)*ph//(M*P)


def check_pool(m,c,T,M):
    ks=[k for k in range(m) if abs(k-c)<T and gcd(m-k,M)==1]
    a=max(0,m-(c+T))
    mapped=[((m-k)//M-a//M,(m-k)%M) for k in ks]
    require(len(set(mapped))==len(ks),"residue grid injectivity")
    require(all(0<=i<2*T//M+2 and 0<=r<M and gcd(r,M)==1 for i,r in mapped),
            ("arbitrary translated grid",m,c,T,M))
    ph=phi(M)
    require(M*len(ks)<=(2*T+2*M)*ph, "scaled wheel bound")


def check_budget(n,D,M,R,T,h,L,keys):
    U=2**L
    ph=phi(M)
    require(len(set(keys))==len(keys),"duplicate key")
    qs={q for q,B in keys}
    byq=defaultdict(list)
    for q,B in keys:
        s=bits(R*q)
        require(0<q<=U and s<=B<=L,"key scale")
        Ti=width(R,T,h,q,B)
        C=cap(n,D,M,2**B,Ti,ph)
        require(M*2**B*C<=2*D*bits(n)*ph*(Ti+M),"local integer cap")
        require(M*U*C<=2*D*bits(n)*ph*(T+M)*2**(L-s-(B-s)//h),
                "lifted adaptive cap")
        byq[q].append((B,C))
    for q,cs in byq.items():
        s=bits(R*q)
        require(sum(2**(L-s-(B-s)//h) for B,C in cs)<=2*h*2**(L-s),
                "grouped geometric sum")
        require(R*q*M*sum(C for B,C in cs)<=8*h*D*bits(n)*ph*(T+M),
                "single-label cap")
    global_bound=16*h*D*bits(n)*ph*(T+M)*sum(U//q for q in qs)
    total=sum(C for cs in byq.values() for B,C in cs)
    require(U*R*M*total<=global_bound,"global cap")
    return global_bound,total


def peel(rows,g,ks,Ts,w,caps,K):
    remaining=set(rows)
    removed=set()
    initial_bad={key for key,rs in g.items() if sum(w[r] for r in rs)<=K*caps[key]}
    rounds=cascades=packs=0
    while True:
        bad=None
        for key,rs in sorted(g.items()):
            live=[r for r in rs if r in remaining]
            if live and sum(w[r] for r in live)<=K*caps[key]:
                bad=(key,live)
                break
        if bad is None:
            break
        key,live=bad
        require(key not in removed,"key charged twice")
        removed.add(key)
        remaining.difference_update(live)
        rounds+=1
        cascades+=int(key not in initial_bad)
    loss=sum(w[r] for r in rows if r not in remaining)
    require(loss<=K*sum(caps.values()),"global peel loss")
    for key,rs in g.items():
        live=[r for r in rs if r in remaining]
        if live:
            pack=maximal_pack(live,ks[key],Ts[key],w)
            require(len(pack)>=K+1,"terminal adaptive pack")
            require(all(abs(ks[key][r]-ks[key][s])>=Ts[key]
                        for r,s in combinations(pack,2)), "mutually far pack")
            packs+=1
    for r in remaining:
        require({key[0] for key,rs in g.items() if r in rs}==rows[r],
                "complete original legal edges")
    return loss,rounds,cascades,packs,len(remaining)


def check_history(n,rows,tau,primes,Z,R,J,T,h,M):
    g=fibres(rows,tau)
    keys=list(g)
    D=64*n
    L=bits(n)+1
    U=2**L
    ph=phi(M)
    w={r:D*bits(r[0])//r[0] for r in rows}
    ks={key:{r:period(n,tau,key[0],r) for r in rs} for key,rs in g.items()}
    Ts={key:width(R,T,h,*key) for key in keys}
    caps={key:cap(n,D,M,2**key[1],Ts[key],ph) for key in keys}
    global_bound,total=check_budget(n,D,M,R,T,h,L,keys)
    require(total==sum(caps.values()),"cap inventory")
    arbitrary=hits=distinct=0
    exact={}
    for key,rs in g.items():
        q,B=key
        Ti=Ts[key]
        require(q>Z>=J and all(bits(r[0])==B and R*q<r[0] for r in rs),
                "actual legal scale and slot width")
        m=(n-tau[q])//q
        by_period=defaultdict(list)
        for r in rs:
            k=ks[key][r]
            a=n%r[0]+r[1]*r[0]
            require(0<k<m and n-a==(m-k)*q and gcd(m-k,M)==1,"actual rough quotient")
            by_period[k].append(r)
        for k,rr in by_period.items():
            require(len({r[0] for r in rr})==len(rr),"fixed-hit distinct primary")
            require(2**B*sum(w[r] for r in rr)<=D*bits(n-tau[q]-k*q),
                    "fixed-hit actual divisor budget")
            hits+=1
        centers=set(ks[key].values())|{0,m,m+Ti,m+Ti+1}
        for c in centers:
            near=[r for r in rs if abs(ks[key][r]-c)<Ti]
            require(M*2**B*sum(w[r] for r in near)<=D*bits(n)*(2*Ti+2*M)*ph,
                    "arbitrary center mass")
            arbitrary+=1
        exact[key]=max(sum(w[s] for s in rs if abs(ks[key][s]-ks[key][r])<Ti)
                       for r in rs)
        require(exact[key]<=caps[key],"derived near cap")
        distinct+=int(Ti>T)
    er=ec=ep=el=ar=ac=ap=al=0
    for K in (0,1,2,3):
        loss,r,c,p,l=peel(rows,g,ks,Ts,w,caps,K)
        require(U*R*M*loss<=K*global_bound,"integrated exact scaled bound")
        ar+=r;ac+=c;ap+=p;al+=int(K>0 and l>0)
        loss,r,c,p,l=peel(rows,g,ks,Ts,w,exact,K)
        er+=r;ec+=c;ep+=p;el+=int(K>0 and l>0)
    return len(keys),arbitrary,hits,distinct,ar,ac,ap,al,er,ec,ep,el


def main(limit):
    require(limit>=126,"include actual fixture")
    rng=Random(460)
    wheel_checks=0
    for _ in range(20000):
        m=rng.randrange(0,350);c=rng.randrange(0,500);T=rng.randrange(0,160)
        M=rng.choice([1,2,3,4,6,12,30,35,60,210])
        check_pool(m,c,T,M)
        wheel_checks+=1
    # Sparse geometric inventories, arbitrary widths and exact common scale.
    for _ in range(6000):
        n=rng.randrange(2,10000);L=bits(n)+1;D=rng.randrange(0,10000)
        M=rng.choice([1,2,6,30,210]);R=rng.randrange(1,16)
        T=rng.randrange(0,1000);h=rng.randrange(1,30)
        qs=set(rng.randrange(1,n+1) for _ in range(rng.randrange(20)))
        keys=[(q,B) for q in qs for B in range(bits(R*q),L+1) if rng.randrange(3)==0]
        check_budget(n,D,M,R,T,h,L,keys)
    f=factor_table(limit)
    primes=[p for p in range(2,limit+1) if f[p]=={p}]
    totals=[0]*12
    cases=0
    for n in range(2,limit+1):
        _,tau=actual(n,f)
        for Z,R,J in [(2,1,2),(3,1,3),(5,1,4),(5,2,4),(7,2,6)]:
            rows=graph(n,tau,f,primes,Z,R,J)
            fullwheel=prod(p for p in primes if p<=Z)
            for T,h,M in [(1,1,1),(1,2,fullwheel),(2,2,fullwheel),(3,4,fullwheel)]:
                v=check_history(n,rows,tau,primes,Z,R,J,T,h,M)
                totals=[a+b for a,b in zip(totals,v)]
                cases+=1
    _,tau=actual(126,f)
    rs=[(17,2),(19,1),(23,0)]
    g=graph(126,tau,f,primes,1,1,4)
    require(all(g[r]=={5} for r in rs),"actual 126 legal labels")
    ks={r:period(126,tau,5,r) for r in rs}
    w={r:1 for r in rs}
    require(width(1,2,2,5,4)==4 and moments(rs,ks,2,w,3)[3]==6
            and moments(rs,ks,4,w,3)[3]==0,"kernel fixture strict change")
    require(64*9*cap(64,64,1,2,1,1)>16*64*6*2*(64//2),
            "duplicate key falsifier")
    require(totals[3]>0 and totals[6]>0 and totals[10]>0,"nonvacuous controls")
    print(f"PASS: {wheel_checks} shifted-wheel grids; 6000 sparse geometric budgets")
    print(f"PASS: {limit-1} full endpoints; {cases} actual graph/configuration cases")
    print(f"PASS: {totals[0]} fibers; {totals[1]} shifted centers; {totals[2]} fixed-period groups; {totals[3]} strictly enlarged widths")
    print(f"PASS: explicit-cap peeling: {totals[4]} rounds, {totals[5]} cascades, {totals[6]} terminal packs (including K=0), {totals[7]} nonempty K>0 cases")
    print(f"PASS: exact-near-cap peeling: {totals[8]} rounds, {totals[9]} cascades, {totals[10]} terminal packs, {totals[11]} nonempty K>0 cases")
    print("PASS: actual n126 and duplicate-key controls; no asymptotic inference")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--limit",type=int,default=500)
    main(ap.parse_args().limit)
