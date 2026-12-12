#!/usr/bin/env python3
"""Exact rational replay for higher separated moments and prime/block cores.
The parent supplies two independent full greedy scanners. This checker uses
an independent sorted-period dynamic program and explicit small tuple sums.
"""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod
from random import Random
import argparse

from check_far_period_energy import actual, bits, factor_table, graph

ZERO = Fraction()


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def mass(rows, w):
    return sum((w[r] for r in rows), ZERO)


def fibres(rows, tau):
    out = defaultdict(list)
    for r, qs in rows.items():
        for q in qs:
            require(tau[q] > 0, ("positive actual owner", q))
            out[q, bits(r[0])].append(r)
    return out


def period(n, tau, q, r):
    p, j = r
    a = n % p + j*p
    b = tau[q]
    require(0 < b < a < n and (a-b) % q == 0, ("legal period",n,q,r))
    return (a-b)//q


def window_mass(rs, ks, T, w):
    return max((mass([s for s in rs if abs(ks[r]-ks[s])<T],w)
                for r in rs), default=ZERO)


def moments(rs, ks, T, w, maxorder):
    """Increasing-period tuples by prefix DP, times k! for ordered tuples."""
    by_period = defaultdict(Fraction)
    for r in rs:
        by_period[ks[r]] += w[r]
    ps = sorted(by_period)
    prev = [bisect_right(ps,p-T,0,i) for i,p in enumerate(ps)]
    dp = [Fraction(1)]*(len(ps)+1)
    result = [Fraction(1)]
    for order in range(1,maxorder+1):
        new = [ZERO]
        for i,p in enumerate(ps):
            new.append(new[-1]+by_period[p]*dp[prev[i]])
        dp = new
        result.append(dp[-1]*factorial(order))
    return result


def explicit_moment(rs, ks, T, w, order):
    return factorial(order)*sum(
        (prod(w[r] for r in xs)
         for xs in combinations(rs,order)
         if all(abs(ks[r]-ks[s])>=T for r,s in combinations(xs,2))),
        ZERO)


def maximal_pack(rs, ks, T, w):
    out = []
    for r in sorted(rs,key=lambda r:(ks[r],r)):
        if w[r]>0 and (not out or ks[r]-ks[out[-1]]>=T):
            out.append(r)
    return out


def check_fibre(n, tau, q, rs, ks, T, J, w, M, order):
    L=mass(rs,w)
    F=moments(rs,ks,T,w,order)
    pack=maximal_pack(rs,ks,T,w)
    require(len({ks[r]//T for r in pack})==len(pack), "period bin injection")
    require(all(abs(ks[r]-ks[s])>=T for r,s in combinations(pack,2)), "pack gaps")
    if pack:
        require(tau[q]+(len(pack)-1)*T*q<=max(n%r[0]+r[1]*r[0] for r in rs),
                "actual owner-span bound")
    if q>J:
        require(len({r[0] for r in pack})==len(pack),"distinct primary targets")
    checks=0
    for k in range(1,order+1):
        require(max(ZERO,L-(k-1)*M)**k<=F[k],("tuple lower",n,q,k))
        require((F[k]>0)==(len(pack)>=k),("tuple positivity",n,q,k))
        if len(rs)<=10:
            require(F[k]==explicit_moment(rs,ks,T,w,k),("independent tuple sum",n,q,k))
            checks+=1
    return F,checks


def peel(rows, tau, w, original, ks, T, K, window):
    remaining=set(rows)
    removed_keys=set()
    rounds=cascades=0
    initial_bad={key for key,rs in original.items() if mass(rs,w)<=K*window[key]}
    while True:
        eligible=[]
        for key,rs in original.items():
            group=[r for r in rs if r in remaining]
            if group and mass(group,w)<=K*window[key]:
                eligible.append((key,group))
        if not eligible:
            break
        key,group=min(eligible)
        require(key not in removed_keys,"key charged twice")
        removed_keys.add(key)
        remaining.difference_update(group)
        rounds+=1
        cascades+=int(key not in initial_bad)
    require(mass(rows,w)<=mass(remaining,w)+K*sum(window.values(),ZERO),
            "global packed-core loss")
    require(all(not set(original[key]).intersection(remaining) for key in removed_keys),
            "full neighborhood removed")
    for key,rs in original.items():
        group=[r for r in rs if r in remaining]
        if group:
            require(len(maximal_pack(group,ks[key],T,w))>=K+1,"terminal packing")
    # Compare every surviving row with its original full key neighborhood.
    retained=fibres({r:rows[r] for r in remaining},tau)
    for r in remaining:
        require({key for key,rs in retained.items() if r in rs} ==
                {key for key,rs in original.items() if r in rs},
                "complete original key neighborhoods survive")
    return rounds,cascades,len(remaining)


def check_graph(n, rows, tau, J, Z, R, T, primes):
    w={r:Fraction(bits(r[0]),r[0]) for r in rows}
    g=fibres(rows,tau)
    ks={key:{r:period(n,tau,key[0],r) for r in rs} for key,rs in g.items()}
    owner={tau[q] for q,_ in g}
    labels={q for q,_ in g}
    W=sum((Fraction(1,b) for b in owner),ZERO)
    B=bits(n)*W
    u={q:Fraction(bits(q),tau[q]) for q in labels}
    require(sum(u.values(),ZERO)<=B,"distinct-label owner divisor budget")
    cap={}
    for q,j in g:
        d=j-bits(q)
        require(d>=0, "strict target scale")
        cap[q,j]=u[q]/((d+1)*(d+2))
    require(all(sum((c for (p,_),c in cap.items() if p==q),ZERO)<=u[q]
                for q in labels),"telescoping split")
    require(sum(cap.values(),ZERO)<=B,"one global split resource")
    window={key:window_mass(rs,ks[key],T,w) for key,rs in g.items()}
    M=sum(window.values(),ZERO)
    D=mass(rows,w)
    wheel=prod(p for p in primes if p<=Z)
    phi=prod(p-1 for p in primes if p<=Z)
    wheel_count=Fraction((2*T-1)*phi,wheel)+wheel
    check=far=large=0
    E={}
    for key,rs in g.items():
        q,j=key
        P=2**j
        by_period=defaultdict(list)
        m=(n-tau[q])//q
        for r in rs:
            k=ks[key][r]
            a=n%r[0]+r[1]*r[0]
            require(n-a==q*(m-k) and gcd(m-k,wheel)==1,"rough period quotient")
            by_period[k].append(r)
        for k,grp in by_period.items():
            require(P*mass(grp,w)<=bits(n-tau[q]-k*q),"one-period block bit budget")
        require(window[key]<=wheel_count*Fraction(bits(n),P),"shifted block wheel cap")
        E[key],c=check_fibre(n,tau,q,rs,ks[key],T,J,w,window[key],4)
        check+=c
        far+=int(E[key][2]>0)
        large+=int(E[key][3]>0)
    for q in labels:
        require(sum((v for (p,_),v in window.items() if p==q),ZERO)<=
                4*wheel_count*Fraction(bits(n),R*q),
                "geometric sum of independent block windows")
    for k in range(1,5):
        bill=sum((E[key][k]/cap[key]**(k-1) for key in g),ZERO)
        require(max(ZERO,D-(k-1)*M)**k<=B**(k-1)*bill,
                ("full prime/block moment",n,J,Z,R,T,k))
    # Test three legal assignments separately; all are dominated by full fibers.
    for choose in (lambda qs:min(qs),lambda qs:min(qs,key=lambda q:(tau[q],q)),
                   lambda qs:max(qs,key=lambda q:(tau[q],q))):
        assigned=defaultdict(list)
        for r,qs in rows.items():
            assigned[choose(qs),bits(r[0])].append(r)
        require(sum((mass(rs,w) for rs in assigned.values()),ZERO)==D,"partition")
        em={key:moments(rs,ks[key],T,w,4) for key,rs in assigned.items()}
        for k in range(1,5):
            require(all(em[key][k]<=E[key][k] for key in em),"subfiber monotonicity")
            bill=sum((em[key][k]/cap[key]**(k-1) for key in em),ZERO)
            require(max(ZERO,D-(k-1)*M)**k<=B**(k-1)*bill,"assigned moment")
    rounds=cascades=retained=0
    for K in (1,2,3):
        r,c,l=peel(rows,tau,w,g,ks,T,K,window)
        rounds+=r;cascades+=c;retained+=l
    return len(g),check,far,large,rounds,cascades,retained,int(len(g)>len(labels))


def main(limit):
    require(limit>=126,"include actual 25,106,126 controls")
    f=factor_table(limit)
    primes=[p for p in range(2,limit+1) if f[p]=={p}]
    totals=[0]*8
    cases=0
    for n in range(2,limit+1):
        _,tau=actual(n,f)
        for Z,R,J in [(1,1,4),(2,1,4),(5,1,4),(5,2,4),(7,2,6)]:
            rows=graph(n,tau,f,primes,Z,R,J)
            for T in (1,2,3,7):
                stats=check_graph(n,rows,tau,J,Z,R,T,primes)
                totals=[a+b for a,b in zip(totals,stats)]
                cases+=1
    _,tau=actual(25,f)
    g=fibres(graph(25,tau,f,primes,1,1,4),tau)
    require(tau[2]==1 and g[2,2]==[(7,1)] and g[2,3]==[(11,0)],
            "actual split owner fixture")
    require(2*Fraction(bits(2),tau[2])>Fraction(bits(2),tau[2]),"duplicated resource")
    for n, q, rows, periods, expected in [
            (106,7,[(13,1),(11,2)],[2,4],(2,0)),
            (126,5,[(17,2),(19,1),(23,0)],[8,6,2],(6,0))]:
        _,tau=actual(n,f)
        g=graph(n,tau,f,primes,5 if n==106 else 1,1,4)
        require(all(g[r]=={q} for r in rows), "complete actual labels")
        ks={r:period(n,tau,q,r) for r in rows}
        require(list(ks.values())==periods, "actual fixture periods")
        w={r:Fraction(1) for r in rows}
        if n==106:
            got=(moments(rows,ks,2,w,3)[2],moments(rows,ks,2,w,3)[3])
        else:
            got=(moments(rows,ks,2,w,3)[3],moments(rows,ks,3,w,3)[3])
        require(got==expected,("sharp tuple fixture",n,got))
    rng=Random(460)
    for _ in range(2000):
        a=[rng.randint(1,50) for _ in range(rng.randrange(20))]
        x=[rng.randrange(100) for _ in a]
        for k in (1,2,3,4,7,12):
            e=[(v**k+b**(k-1)-1)//b**(k-1) for b,v in zip(a,x)]
            require(sum(x)**k<=sum(a)**(k-1)*sum(e),"weighted integer Holder")
    require(totals[2]>0 and totals[3]>0 and totals[5]>0 and totals[7]>0,
            ("nonvacuous controls",totals))
    print(f"PASS: {limit-1} full endpoints; {cases} graph/cutoff cases")
    print(f"PASS: {totals[0]} prime/block fibers; {totals[1]} independent exact moment checks")
    print(f"PASS: {totals[2]} positive pair fibers; {totals[3]} positive triple fibers; {totals[7]} multiblock-label cases")
    print(f"PASS: {totals[4]} peel rounds; {totals[5]} cascades; {totals[6]} retained row occurrences")
    print("PASS: three legal assignments, 12000 Holder controls, actual n25/n106/n126, no asymptotic claim")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=500)
    main(p.parse_args().limit)
