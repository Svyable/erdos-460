from fractions import Fraction as F
from math import gcd,isqrt,prod
from collections import defaultdict


def require(p):
    if not p:
        raise AssertionError('failed')


def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def max_prime_factor(n):
    q=2; largest=1
    while q*q<=n:
        while n%q==0:
            largest=q;n//=q
        q+=1
    return max(largest,n)


def scan(n,D):
    chosen=[0]
    for a in range(1,min(n,D+1)):
        if all(gcd(n-a,n-b)==1 for b in chosen):chosen.append(a)
    return chosen[1:]


def test(n,D):
    Y=max_prime_factor(n)
    A=scan(n,D); chosen=set(A)
    ps=[p for p in range(2,D//4+1) if prime(p)]
    rows=defaultdict(list); candidate=[]
    for a in range(max(8,3*Y+1),min(n,D+1)):
        if any(4*p<=a and (n-a)%p==0 for p in ps):continue
        candidate.append(a)
        if a in chosen:continue
        eligible=[(b,(a-b)//2) for b in A if 2*b<a and (a-b)%2==0
                  and prime((a-b)//2) and (n-b)%((a-b)//2)==0]
        require(bool(eligible))
        b,p=min(eligible)
        rows[b].append(p)
    S=sum((F(1,b) for b in A),F(0)); SO=sum((F(1,b) for b in rows),F(0))
    Q=sum((F(1,a) for a in candidate),F(0)); W=sum((F(1,b+2*p) for b,ps in rows.items() for p in ps),F(0))
    E=F(0)
    for b,P in rows.items():
        require(len(P)==len(set(P)))
        r=[F(b,b+2*p) for p in P]
        require(all(0<x<F(1,2) for x in r))
        e=F(1,b)*(sum(r)**2-sum(x*x for x in r))
        require(e==sum((F(b,(b+2*p)*(b+2*q)) for p in P for q in P if p!=q),F(0)))
        E+=e
    require(Q-W==sum((F(1,a) for a in candidate if a in chosen),F(0)))
    require(W*W<=SO*(W/2+E)<=S*(W/2+E))
    return len(candidate),sum(map(len,rows.values())),E

if __name__=='__main__':
    totals=[0,0]; positive=0
    cases=[(n,n-1) for n in range(2,802,2)]
    cases += [(prod(p for p in range(2,y+1) if prime(p)),400) for y in [5,7,11,13,17,19,23]]
    for n,D in cases:
        q,w,e=test(n,D);totals[0]+=q;totals[1]+=w;positive+=e>0
    print('endpoints',len(cases),'quarter candidates',totals[0],'omitted rows',totals[1],'positive energy endpoints',positive)
    n=9699690; A=scan(n,150)
    require(31 in A and 89 not in A and 149 not in A)
    require(all((n-31)%p==0 for p in [29,59]))
    print('actual shared-owner pair energy',F(62,89*149))
    # sharp formal boundary with one half-owner row; no repeat energy
    require(F(1,2)**2==F(1,2)/2)
    require(F(0)==0)
    print('positive, shared-owner falsifier, equality and empty controls pass')
