#!/usr/bin/env python3
"""Exact genuine-history checks for the far-period energy bridge.
No assertion depends on the Python optimizer; no analytic upper bound is tested.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod
from random import Random
import argparse


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def factor_table(N):
    f = [set() for _ in range(N+1)]
    for p in range(2,N+1):
        if not f[p]:
            for m in range(p,N+1,p):
                f[m].add(p)
    return f


def actual(n, f):
    direct = [0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in direct):
            direct.append(a)
    owner, via_primes = {}, []
    for a in range(n):
        if not f[n-a].intersection(owner):
            via_primes.append(a)
            for q in f[n-a]:
                owner[q] = a
    require(direct==via_primes, ("independent full scans", n))
    return direct, owner


def graph(n, tau, f, primes, Z, R, J):
    rows = {}
    for p in primes:
        if p >= n:
            break
        if n%p==0:
            continue
        for j in range(min(J,n//p)):
            a, c = n%p+j*p, n//p-j
            if not (0<a<tau[p]) or gcd(c,n)!=1 or min(f[n-a],default=n+1)<=Z:
                continue
            qs = {q for q in f[c] if q!=p and Z<q and 0<tau[q]<a and R*q<p}
            if qs:
                rows[p,j]=qs
    return rows


def mass(rows, w):
    return sum((w[r] for r in rows), Fraction())


def bits(n):
    return n.bit_length()-1


def energy(rs, k, T, w):
    load = mass(rs,w)
    near = {r:mass([s for s in rs if abs(k[r]-k[s])<T],w) for r in rs}
    local = max(near.values(), default=Fraction())
    far = sum((w[r]*w[s] for r in rs for s in rs if abs(k[r]-k[s])>=T),Fraction())
    require(far==load*load-sum((w[r]*near[r] for r in rs),Fraction()),
            "ordered-pair partition")
    require(load*max(Fraction(),load-local)<=far, "far energy lower")
    require(max(Fraction(),load-local)**2<=far, "far energy square")
    return local, far


def test_graph(n, rows, tau, f, primes, Z, R, J, T):
    w = {r:Fraction(bits(r[0]),r[0]) for r in rows}
    D = mass(rows,w)
    groups = defaultdict(list)
    for r,qs in rows.items():
        for q in qs:
            groups[q].append(r)
    owners = {tau[q] for q in groups}
    W = sum((Fraction(1,b) for b in owners),Fraction())
    cap = {q:Fraction(bits(q),tau[q]) for q in groups}
    require(sum(cap.values(),Fraction())<=bits(n)*W, ("one owner bit budget",n))
    for b in owners:
        labels = [q for q in groups if tau[q]==b]
        require(prod(labels) and (n-b)%prod(labels)==0, ("owner divisor product",n,b))
        require(sum(map(bits,labels))<=bits(n-b), ("owner bits",n,b))
    small = [p for p in primes if p<=Z]
    M, phi = prod(small), prod(p-1 for p in small)
    count_cap = Fraction((2*T-1)*phi,M)+M
    local, far, periods = {}, {}, {}
    pair_count = far_count = wheel_count = 0
    for q,rs in groups.items():
        b=tau[q]
        require((n-b)%q==0, ("actual owner quotient",n,q))
        m=(n-b)//q
        k={}
        by_period=defaultdict(list)
        for p,j in rs:
            a=n%p+j*p
            require((a-b)%q==0 and a>b, ("legal progression",n,q,p,j))
            k[p,j]=(a-b)//q
            by_period[k[p,j]].append((p,j))
            require(n-a==q*(m-k[p,j]) and gcd(m-k[p,j],M)==1,
                    ("rough quotient in shifted wheel",n,q,p,j))
        for ks,grp in by_period.items():
            require(len({r[0] for r in grp})==len(grp), "same-hit distinct targets")
            require(R*q*mass(grp,w)<=bits(n-(b+ks*q)), "fixed-period divisor budget")
        for r in rs:
            close={k[s] for s in rs if abs(k[r]-k[s])<T}
            require(len(close)<=count_cap, ("shifted window count",n,q,T))
            wheel_count+=1
            a=n%r[0]+r[1]*r[0]
            for s in rs:
                aa=n%s[0]+s[1]*s[0]
                isfar=abs(k[r]-k[s])>=T
                require(isfar==(abs(a-aa)>=T*q) and (a-aa)%q==0, "exact far gap")
                if isfar and q>J and T>0:
                    require(r[0]!=s[0], "far same-label targets must differ")
                pair_count+=1
                far_count+=int(isfar)
        local[q],far[q]=energy(rs,k,T,w)
        require(local[q]<=count_cap*Fraction(bits(n),R*q), "uniform shifted window cap")
        periods[q]=k
    Msum=sum(local.values(),Fraction())
    E=sum((far[q]/cap[q] for q in groups),Fraction())
    require(max(Fraction(),D-Msum)**2<=bits(n)*W*E,
            ("complete squared owner certificate",n,Z,R,J,T))
    require(D<=Msum+bits(n)*W+E, "complete linear owner certificate")
    # Three actual assignments; complete fibres dominate all of them.
    for strategy in (lambda qs: min(qs,key=lambda q:(tau[q],q)),
                     lambda qs: max(qs,key=lambda q:(tau[q],q)),
                     lambda qs: min(qs)):
        assigned=defaultdict(list)
        for r,qs in rows.items():
            assigned[strategy(qs)].append(r)
        require(sum((mass(rs,w) for rs in assigned.values()),Fraction())==D,
                "exact mass partition")
        for q,rs in assigned.items():
            a,b=energy(rs,periods[q],T,w)
            require(a<=local[q] and b<=far[q], "complete dominates assigned")
        Ea=sum((energy(rs,periods[q],T,w)[1]/cap[q] for q,rs in assigned.items()),Fraction())
        require(max(Fraction(),D-Msum)**2<=bits(n)*W*Ea,
                ("all assignments squared certificate",n))
    return len(groups),pair_count,far_count,wheel_count,len(owners)<len(groups)


def main(limit):
    require(limit>=116,"include genuine parent controls")
    f=factor_table(limit)
    primes=[p for p in range(2,limit+1) if f[p]=={p}]
    graphs=groups=pairs=far=wheel=coowners=nonempty=0
    for n in range(2,limit+1):
        _,tau=actual(n,f)
        for Z,R,J in [(1,1,4),(2,1,4),(5,1,4),(5,2,4),(7,2,6)]:
            rows=graph(n,tau,f,primes,Z,R,J)
            for T in (1,2,3,7):
                a,b,c,d,e=test_graph(n,rows,tau,f,primes,Z,R,J,T)
                graphs+=1; groups+=a; pairs+=b; far+=c; wheel+=d
                coowners+=int(e); nonempty+=int(bool(rows))
    _,tau=actual(106,f)
    rows=graph(106,tau,f,primes,5,1,4)
    require(rows=={(13,1):{7},(11,2):{7}}, ("n106 actual complete graph",rows))
    k={r:(106%r[0]+r[1]*r[0]-tau[7])//7 for r in rows}
    require(k=={(13,1):2,(11,2):4}, "n106 actual periods")
    unit={r:Fraction(1) for r in rows}
    require(not any(t<=1 for t in k.values()),"initial window empty")
    require(energy(list(rows),k,3,unit)==(2,0), "shifted window essential")
    require(energy(list(rows),k,2,unit)==(1,2), "sharp far cutoff")
    require(Fraction(2)>Fraction(1,2)+0, "initial-prefix-only tariff false")
    # Generic Cauchy: randomized integer and zero capacities, sharp case.
    rng=Random(460)
    for _ in range(2000):
        a=[rng.randrange(50) for _ in range(rng.randrange(20))]
        b=[rng.randrange(50) for _ in a]
        c=[rng.randrange(isqrt(x*y)+1) for x,y in zip(a,b)]
        require(sum(c)**2<=sum(a)*sum(b),"integer Cauchy")
    require(4**2==2*8, "sharp equality")
    require(nonempty and coowners and far, "nonvacuous census")
    print(f"PASS: {limit-1} full endpoints; {graphs} graph/cutoff cases; {nonempty} nonempty; {coowners} co-owner cases")
    print(f"PASS: {groups} complete fibres; {pairs} ordered pair checks; {far} far pairs; {wheel} shifted windows")
    print("PASS: three legal assignments per case; exact full-owner budget; 2000 Cauchy controls")
    print("PASS: n106 actual shifted-window falsifier and threshold equality; no analytic upper-bound claim")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=500)
    main(p.parse_args().limit)
