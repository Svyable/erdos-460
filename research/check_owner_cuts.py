"""Exact finite controls for actual owner cuts and chronological debt."""
from itertools import combinations
from math import lcm


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


LIMIT = 900
fac = [set() for _ in range(LIMIT + 1)]
for p in range(2, LIMIT + 1):
    if not fac[p]:
        for v in range(p, LIMIT + 1, p):
            fac[v].add(p)
primes = [p for p in range(2, LIMIT + 1) if p in fac[p]]
# Distinct prime factors suffice: acquire a prime at the first selected mark carrying it.
debt_checks = rough_families = multi_families = progression_checks = 0
cut_checks = forced_nonzero = shared_owner_cases = 0
for n in range(2, LIMIT + 1):
    tau = {}
    for d in range(n):
        F = fac[n-d]
        if not F.intersection(tau):
            tau.update((q,d) for q in F)
    for p,b in tau.items():
        if not b:
            continue
        c = (n-b)//p
        require(n-b == p*c, 'actual acquisition')
        K = (b-1)//p
        for k in range(1,K+1):
            d=b-k*p
            Q=[q for q in fac[c+k] if q!=p and tau.get(q,n)<d]
            require(Q, 'earlier-slot debt empty')
            for q in Q:
                require(c%q!=0 and (d-tau[q])%q==0 and q<=d-tau[q], 'chronology or synchrony')
                debt_checks+=1
        for H in range(1,min(K,9)+1):
            ks=[k for k in range(1,H+1) if all(q>H and n%q for q in fac[c+k])]
            choices=[]
            for k in ks:
                d=b-k*p
                Q=[q for q in fac[c+k] if q!=p and 0<tau.get(q,n)<d]
                require(Q, 'positive debt empty')
                choices.append(min(Q))
            require(len(choices)==len(set(choices)), 'repeated rough debt')
            if choices:
                rough_families+=1
                multi_families+=len(choices)>1
    # Use real eligible rows, not a freely assigned owner graph. Small thresholds
    # here exercise the finite transport; they do not model the asymptotic sieve.
    rows=[]
    for p in primes:
        if p>n:
            break
        for j in range(min(n//p,6)):
            d=n%p+j*p
            if not 0<d<tau.get(p,n):
                continue
            c=n//p-j
            labels=[q for q in fac[c] if q!=p and 1<q<p and 0<tau.get(q,n)<d]
            if labels:
                for q in labels:
                    require((d-tau[q])%q==0, 'actual owner progression')
                    progression_checks+=1
                owners=tuple(sorted({tau[q] for q in labels}))
                rows.append((p,j,owners))
    if not rows:
        continue
    rows.sort(key=lambda r:(-len(r[2]),r[0],r[1]))
    rows=rows[:8]
    Uall=sorted({b for _,_,O in rows for b in O})
    if len(Uall)>9:
        continue
    L=lcm(*(p for p,_,_ in rows))
    w=[L//p*p.bit_length() for p,_,_ in rows]
    caps={b:L//b for b in Uall}
    for assignment in ([O[0] for _,_,O in rows],[O[-1] for _,_,O in rows]):
        loads={b:sum(v for v,a in zip(w,assignment) if a==b) for b in Uall}
        shared_owner_cases+=len(set(assignment))<len(assignment)
        for k in range(len(Uall)+1):
            for cut in combinations(Uall,k):
                U=set(cut)
                forced=sum(v for v,(_,_,O) in zip(w,rows) if set(O)<=U)
                cutload=sum(v for v,a in zip(w,assignment) if a in U)
                excess=sum(max(0,loads[b]-caps[b]) for b in U)
                require(cutload==sum(loads[b] for b in U), 'cut partition')
                require(forced<=cutload and max(0,forced-sum(caps[b] for b in U))<=excess, 'cut lower bound')
                forced_nonzero+=forced>0
                cut_checks+=1
require(debt_checks>0 and rough_families>0 and multi_families>0 and progression_checks>0 and forced_nonzero>0 and shared_owner_cases>0,'nonvacuity')
# One weight-two row, legal owners {1,2}, unit capacities: fractional cut
# deficiency zero, indivisible optimum one. No arithmetic realization claimed.
require(max(0,2-(1+1))==0 and min(max(0,2-1),max(0,2-1))==1,'fractional gap')
print('PASS',debt_checks,'debt incidences;',rough_families,'rough families;',multi_families,'multi-slot families;',progression_checks,'actual progressions;',cut_checks,'weighted cuts;',shared_owner_cases,'shared assignments')
