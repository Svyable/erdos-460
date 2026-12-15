from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd

@lru_cache(None)
def factors(n):
    qs=[]; p=2
    while p*p<=n:
        if n%p==0:
            qs.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: qs.append(n)
    return tuple(qs)

def require(ok, label):
    if not ok: raise AssertionError(label)

def check(n):
    tau={q:0 for q in factors(n)}; B=[0]
    for d in range(1,n):
        fs=factors(n-d)
        accept=not any(q in tau for q in fs)
        require(accept==all(gcd(n-d,n-b)==1 for b in B),(n,d,'greedy'))
        if accept:
            B.append(d); tau.update((q,d) for q in fs)
    W=sum((Q(1,b) for b in B if b),Q(0)); X=n.bit_length()
    counts=defaultdict(int)
    for J in (1,2,4,8):
        P=2
        all_mass=defaultdict(lambda: Q(0)); blocks=0
        while 2*J*P<n:
            H=2*J*P; u=P.bit_length()-1; K=X//u
            hits=defaultdict(lambda:defaultdict(set))
            for p in range(P+1,2*P+1):
                if factors(p)!=(p,): continue
                for j in range(J):
                    d=n%p+j*p
                    if d==0 or tau.get(p,n)<=d: continue
                    for q in factors((n-d)//p):
                        b=tau.get(q,n)
                        if 0<b<d and q!=p: hits[q][d].add(p)
            for q,rows in hits.items():
                b=tau[q]
                require(all((d-b)%q==0 and b<d<H for d in rows),(n,q,b,'chronology'))
                require(len(rows)<=(H-b)//q,(n,q,b,'row cardinality'))
                require(all(len(ps)<=K for ps in rows.values()),(n,q,'product budget'))
                mass=sum((Q(u,J*p) for ps in rows.values() for p in ps),Q(0))
                require(mass<=Q(2*X,q),(n,q,'normalized incidence'))
                all_mass[q]+=mass
                counts['q_block_caps']+=1
                counts['actual_incidences']+=sum(map(len,rows.values()))
            blocks+=1; P*=2
        for Z in (1,2,4,8):
            ell=Z.bit_length()-1 if Z>1 else 1
            for F in (1,2,4,8):
                by_owner=defaultdict(lambda:Q(0)); qmass=Q(0); demand=Q(0)
                for q,mass in all_mass.items():
                    b=tau[q]
                    if q<=Z or F*b>q: continue
                    by_owner[b]+=Q(1,q); qmass+=Q(1,q); demand+=mass
                    counts['far_labels']+=1
                for b,mass in by_owner.items():
                    require(F*mass<=Q(X,ell*b),(n,b,'owner log budget'))
                require(F*qmass<=Q(X,ell)*W,(n,F,Z,'global q budget'))
                require(demand<=2*X*blocks*qmass,(n,F,Z,'global incidence'))
                require(F*demand<=Q(2*X*X*blocks,ell)*W,(n,F,Z,'global tariff'))
                counts['weighted_tariffs']+=1
    return counts

total=defaultdict(int)
for n in range(2,401):
    for k,v in check(n).items(): total[k]+=v
require(total['actual_incidences']>0 and total['far_labels']>0,'nonvacuity')
print('PASS',dict(sorted(total.items())))
