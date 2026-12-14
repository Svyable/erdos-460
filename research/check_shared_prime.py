"""Independent exact tests, including nonmaximal competitors and reduced cuts."""
from fractions import Fraction as F
from math import gcd, prod
from functools import cache
from random import Random

def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)

@cache
def factors(m):
    out = set()
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.add(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.add(m)
    return frozenset(out)

def scan(n):
    used = n
    g = set()
    for d in range(1,n):
        if gcd(n-d,used) == 1:
            g.add(d)
            used *= n-d
    return g

def packs(n,ds,used,T):
    if not ds:
        yield T
        return
    a = ds[0]
    yield from packs(n,ds[1:],used,T)
    if gcd(used,n-a) == 1:
        yield from packs(n,ds[1:],used*(n-a),T | {a})

def w(rows):
    return sum((F(1,i) for i in rows), F())

def support(n,B):
    return set().union(*(factors(n-b) for b in B))

def A(n,B):
    return prod(n-b for b in B)

def verify(n,G,T,B,primes,U,D):
    added, lost = T-G, G-T
    dst = {d for d in added if d<=U}
    src = {b for b in B if b<=U}
    h = gcd(A(n,B),A(n,added))
    H = gcd(A(n,src),A(n,dst))
    labels = support(n,B) & support(n,added)
    small = support(n,src) & support(n,dst)
    check(prod(labels) <= h <= n**len(B), n,T,B)
    check(prod(small) <= H <= n**len(src), n,T,B)
    check(B<=lost and (n%2==0 or 1 in T or 1 in B),n,B)
    check(all(any(b<d and gcd(n-b,n-d)>1 for b in B) for d in added),n,B)
    check(all(h%p==0 for p in labels) and all(H%p==0 for p in small),n,T,B)
    if n<=22:
        check(factors(h)==labels and factors(H)==small,n,T,B)
    premium = {p for p in primes if n%2 and 1 not in T and (n-1)%p==0 and 1+p in T}
    def floor(p):
        return 1+p if p in premium else 1+2*p
    check(all(1+p in added for p in premium),n,T)
    seen = set()
    for i in added:
        candidates = {p for p in labels if (n-i)%p==0 and floor(p)<=i}
        check(candidates and seen.isdisjoint(candidates),n,T,i)
        seen |= candidates
    W = w(added)
    check(W==w(T)-w(G)+w(lost), n,T)
    check(W<=w(floor(p) for p in labels),n,T)
    ref = w(1+p for p in primes if p<=D)
    card = sum(p<=D for p in primes)
    miss = w(1+p for p in primes if p<=D and p not in premium)
    check(W+F(2,5)*miss<=ref+F(sum(p>D for p in labels),1+D),n,T)
    extra=w(a for a in G if 3<=a<=D+1)
    check(W+F(2,15)*min(1,extra)<=ref+F(sum(p>D for p in labels),1+D),n,T)
    if miss<=F(1,3):
        check(extra <= 3*miss,n,T)
    if n>2 and n%2:
        check(2 in G,n)
    credits = sum((F(p+1,floor(p)) for p in small if p<=U), F())
    check(W+F(card,1+D)<=ref+credits/(1+D)
          + F(sum(p>U for p in small)+len(support(n,B)),1+U),n,T,B)
    check(w(added-dst)<=F(len(support(n,B)),1+U),n,T,B)

def main():
    rng=Random(460)
    trials=cuts=multi=0
    for n in [*range(2,23),30,42,105,211,316,948,2311]:
        G=scan(n)
        primes={p for p in range(2,n) if factors(p)=={p}}
        def samples():
            for _ in range(36):
                ds=list(range(1,n))
                rng.shuffle(ds)
                T=set()
                mark=n
                for a in ds:
                    if gcd(mark,n-a)==1:
                        mark*=n-a
                        T.add(a)
                yield T
        for T in (packs(n,list(range(1,n)),n,set()) if n<=22 else samples()):
            trials+=1
            B=set()
            for i in T-G:
                B.add(min(b for b in G if b<i and gcd(n-b,n-i)>1))
            if n%2==1 and 1 not in T:
                B.add(1)
            for C in {frozenset(B),frozenset(G-T)}:
                cuts+=1
                multi+=int(len(C)>1)
                verify(n,G,T,C,primes,rng.randint(1,n),rng.randint(1,n))
    # A naive double-step bound with no first-owner exception fails.
    check(scan(5)=={1,2,4} and F(1,3)>F(1,5),5)
    # Positive example from the research note. One blocker, seven removals.
    n=30031
    G=scan(n)
    U={3,4,6,8,12,14}
    L={b for b in G if any(gcd(n-b,n-d)>1 for d in U)}
    check(L=={1,20022,22524,25742,27302,27722,28830},n,L)
    check(all(gcd(n-d,n)==1 and gcd(n-1,n-d)==d-1 and
              all(gcd(n-d,n-e)==1 for e in U if e!=d) for d in U),n)
    check(w(U)==F(173,168) and w(L-{1})<F(1,4000),n)
    gain=w((G-L)|U)-w(G)
    check(F(29521329,10**9)<gain<F(29521330,10**9),n,gain)
    print(f'PASS n={n} one blocker, seven removals, exact gain={gain}')
    # Directly check the lower construction and the full displacement cost.
    lifts=0
    for P in (3,5,7,11,13):
        R=P+1
        ps=[p for p in range(2,R+1) if factors(p)=={p}]
        M=prod(ps)
        for t in range(1,(18 if P<=7 else 3)):
            n=1+t*M
            U={1+p for p in ps if p<=P}
            check(all({q for q in factors(n-d) if q<=R}=={d-1} for d in U),P,t)
            check(all(gcd(n-d,n)==1 and all(gcd(n-d,n-e)==1 for e in U if e!=d)
                      for d in U),P,t)
            if n<4000:
                G=scan(n)
                removed={b for b in G-{1} if any(gcd(n-b,n-d)>1 for d in U)}
                T=G-{1}-removed | U
                check(w(T)-w(G)==w(U)-1-w(removed),P,t)
                check(w(removed)<=w(q for d in U for q in factors(n-d) if q>R),P,t)
            lifts+=1
    print(f'PASS packings={trials} cuts={cuts} multi={multi} lifts={lifts}')

if __name__=='__main__':
    main()
