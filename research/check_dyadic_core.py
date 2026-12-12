"""Independent exact greedy replay of full-neighborhood dyadic peeling."""
from collections import defaultdict
from fractions import Fraction
from math import gcd,isqrt

def require(x,msg):
    if not x: raise RuntimeError(msg)
def bits(x): return x.bit_length()-1
def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
def graph(n,ps,R,J,Z):
    S=[0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in S): S.append(a)
    owner={q:b for b in S for q in ps if q<=n-b and (n-b)%q==0}
    E={}
    for p in ps:
        if p>n: break
        for j in range(min(J,n//p)):
            a=n%p+j*p
            if not 0<a<owner.get(p,n): continue
            c=n//p-j
            labels={(q,bits(p)) for q in ps if q>Z and R*q<p and c%q==0 and 0<owner.get(q,n)<a}
            if labels: E[p,j]=labels
    return E
def peel(E,K):
    rem=set(E); assigned={}; rounds=0
    while True:
        by=defaultdict(set)
        for r in rem:
            for k in E[r]: by[k].add(r)
        low=[k for k in by if len(by[k])<=K]
        if not low: break
        k=min(low); batch=by[k]
        require(not any(old==k for old in assigned.values()),'key charged twice')
        assigned.update((r,k) for r in batch)
        rem-=batch; rounds+=1
    require(rem.isdisjoint(assigned) and rem|set(assigned)==set(E),'partition')
    require(all(assigned[r] in E[r] for r in assigned),'legal original edges')
    require(all(sum(k in E[s] for s in rem)>K for r in rem for k in E[r]),'all surviving edges heavy')
    return rem,assigned,rounds

def main():
    ps=primes(450); cases=rows=deleted=heavy=cascades=0; strict=None
    for n in range(2,451):
        for R,J,Z in [(1,2,2),(1,4,4),(2,3,3),(3,3,3)]:
            E=graph(n,ps,R,J,Z)
            for K in (1,2,3):
                rem,ass,rounds=peel(E,K)
                group=defaultdict(list)
                for r,k in ass.items(): group[k].append(r)
                require(all(len(v)<=K for v in group.values()),'bucket cap')
                require(all(k[1]==bits(r[0]) for r,k in ass.items()),'bit key')
                cost=sum((Fraction(bits(p),p) for p,j in ass),Fraction())
                require(R*cost<=32*K*bits(n),'dyadic cost')
                for pred in (lambda r:True,lambda r:r[0]%3==1,lambda r:r[1]==0):
                    mass=lambda rs:sum((Fraction(bits(p),p) for p,j in rs if pred((p,j))),Fraction())
                    require(mass(E)==mass(rem)+mass(ass),'same selector partition')
                if len(rem): heavy+=1
                if rounds>1: cascades+=1
                glob=defaultdict(int)
                for q,m in ass.values(): glob[q]+=1
                if strict is None and any(v>K for v in glob.values()): strict=(n,R,J,Z,K)
                cases+=1; rows+=len(E); deleted+=len(ass)
    require(strict is not None and heavy and cascades,'nonvacuity')
    # Abstract cascade: removing a degree-one key exposes a second key.
    E={(5,0):{(2,2),(3,2)},(7,0):{(3,2)}}
    require(not peel(E,1)[0],'cascade')
    print('PASS',cases,rows,deleted,heavy,cascades,'strict per-bucket vs global cap',strict)
if __name__=='__main__': main()
